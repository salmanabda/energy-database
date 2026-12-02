"""News agent (news_agent_v1): energy news by technology, for the website's News page.

Runs on GitHub Actions every 3 hours (.github/workflows/news.yml in the website repository), so it needs no PC.
Standard library only. Reads the RSS / Atom feeds in feeds.csv (trade magazines and Google News searches),
sorts each article into technology sections by keywords, groups the same story told by several outlets,
ranks the stories and writes news.json:

  {"generated": ISO time, "sections": [{key, label, color}], "items": [{id, title, url, source, published,
   image, sections, israel, outlets, score}], "feeds": [{name, ok, items, error}]}

Score (the "most rated" order of a section):
  score = recency x (source weight + 0.6 x (other outlets with the same story) + 0.5 if about Israel + 0.1 if image)
  recency = 0.5 ^ (age in hours / 36)
Only the title, the outlet, the date, the link and the outlet's own feed picture are kept (the picture is shown from
the outlet's server, not copied). Articles older than KEEP_DAYS are dropped; earlier results are merged so that
stories stay when a feed rotates them out.

python news_agent.py OUT.json [--previous URL_OR_PATH] [--feeds feeds.csv]
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import html
import json
import math
import re
import sys
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path

VERSION = "news_agent_v1"
KEEP_DAYS = 30
PER_SECTION = 60
UA = "Mozilla/5.0 (compatible; GridscopeNewsAgent/1.0; +https://github.com)"

# key, label, colour (same colours as the map layers), include pattern, exclude pattern
SECTIONS = [
    ("pv_bess", "Solar + storage", "#2f9e44",
     r"solar[- ]plus[- ]storage|pv[- ]plus[- ]storage|hybrid solar|co-located storage|solar and (battery|storage)|"
     r"(solar|photovoltaic|\bpv\b).{0,80}(battery|storage|bess)|(battery|storage|bess).{0,80}(solar|photovoltaic|\bpv\b)", None),
    ("pv", "Solar PV", "#f2b600",
     r"\bsolar\b|photovoltaic|\bpv\b|agrivoltaic|perovskite|topcon|heterojunction|solar module|solar panel|rooftop solar",
     r"solar thermal|concentrated solar|\bcsp\b|solar wind|solar storm|solar system \(astronomy\)"),
    ("bess", "Battery storage", "#9c36b5",
     r"battery storage|energy storage|\bbess\b|lithium[- ]ion|\blfp\b|sodium[- ]ion|flow battery|grid[- ]scale batter|"
     r"storage project|megapack|long[- ]duration storage", r"pumped (hydro|storage)"),
    ("wind", "Wind", "#1971c2", r"wind farm|wind turbine|offshore wind|onshore wind|wind power|wind energy|wind project", None),
    ("gas", "Gas power", "#6c757d",
     r"gas[- ]fired|natural gas power|gas power plant|\bccgt\b|combined[- ]cycle|gas turbine|peaker|\blng\b.{0,40}power|"
     r"gas plant", None),
    ("hydro", "Hydro & pumped storage", "#22b8cf", r"hydropower|hydroelectric|pumped (hydro|storage)|\bdam\b.{0,40}power", None),
    ("nuclear", "Nuclear", "#d6336c", r"nuclear|\bsmr\b|small modular reactor|reactor", r"nuclear option"),
    ("hydrogen", "Hydrogen & fuel cells", "#0ca678", r"hydrogen|electroly[sz]er|fuel cell", None),
    ("csp", "Solar thermal (CSP)", "#e8590c", r"concentrated solar|\bcsp\b|solar thermal|molten salt|solar tower", None),
]
ISRAEL = re.compile(r"\bisrael|negev|eilat|tel aviv|\bhaifa|electricity authority|\biec\b|enlight|energix|doral|"
                    r"nofar|shikun|ellomay|\bopc energy", re.I)
COMPILED = [(k, l, c, re.compile(inc, re.I), re.compile(exc, re.I) if exc else None) for k, l, c, inc, exc in SECTIONS]
NS = {"media": "http://search.yahoo.com/mrss/", "content": "http://purl.org/rss/1.0/modules/content/",
      "atom": "http://www.w3.org/2005/Atom"}


def fetch(url, timeout=30) -> bytes:
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "application/rss+xml, application/xml, */*"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read(8_000_000)


def _text(el, path):
    x = el.find(path, NS)
    return (x.text or "").strip() if x is not None and x.text else ""


def _date(s):
    if not s:
        return None
    try:
        d = parsedate_to_datetime(s)
    except (TypeError, ValueError):
        try:
            d = datetime.fromisoformat(s.replace("Z", "+00:00"))
        except ValueError:
            return None
    return (d if d.tzinfo else d.replace(tzinfo=timezone.utc)).astimezone(timezone.utc)


def _image(item):
    for path in ("media:content", "media:thumbnail"):
        for m in item.findall(path, NS):
            url = m.get("url")
            if url and (m.get("medium") in (None, "image") or re.search(r"\.(jpe?g|png|webp)", url, re.I)):
                return url
    enc = item.find("enclosure")
    if enc is not None and (enc.get("type") or "").startswith("image") and enc.get("url"):
        return enc.get("url")
    body = _text(item, "content:encoded") or _text(item, "description")
    m = re.search(r'<img[^>]+src="(https?://[^"]+)"', body or "")
    return m.group(1) if m else None


def _clean_title(t):
    return re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", t or ""))).strip()


def parse_feed(raw: bytes, feed: dict) -> list[dict]:
    root = ET.fromstring(raw)
    out = []
    items = root.findall(".//item") or root.findall(".//atom:entry", NS)
    for it in items:
        title = _clean_title(_text(it, "title") or _text(it, "atom:title"))
        link = _text(it, "link")
        if not link:
            a = it.find("atom:link", NS)
            link = a.get("href") if a is not None else ""
        if not title or not link.startswith("http"):
            continue
        src = feed["name"]
        s = it.find("source")
        if s is not None and s.text:                       # Google News: the real outlet
            src = s.text.strip()
            if title.endswith(" - " + src):
                title = title[: -len(src) - 3].strip()
        published = _date(_text(it, "pubDate") or _text(it, "atom:published") or _text(it, "atom:updated"))
        cats = " ".join((c.text or "") for c in it.findall("category"))
        desc = _clean_title(_text(it, "description"))[:400]
        out.append({"title": title, "url": link, "source": src, "published": published, "image": _image(it),
                    "weight": float(feed.get("weight") or 1.0), "hint": feed.get("section") or "",
                    "_text": f"{title} {cats} {desc}"})
    return out


def classify(item) -> list[str]:
    text = item["_text"]
    title = item["title"]
    secs = []
    for key, _l, _c, inc, exc in COMPILED:
        if inc.search(text) and not (exc and exc.search(text)):
            secs.append(key)
    if "pv_bess" in secs:          # solar + storage stories are listed there, not also under PV / storage
        secs = [s for s in secs if s not in ("pv", "bess")] if re.search(
            r"solar|photovoltaic|\bpv\b", title, re.I) and re.search(r"storage|batter|bess", title, re.I) else \
            [s for s in secs if s != "pv_bess"]
    hint = item.get("hint")
    if hint and hint not in secs and not secs:
        secs = [hint]              # a section feed (e.g. a wind magazine) with no keyword hit still belongs there
    return secs


def _tokens(title):
    words = re.findall(r"[a-z0-9]+", title.lower())
    stop = {"the", "a", "an", "of", "to", "in", "for", "and", "on", "with", "at", "by", "from", "as", "is", "its",
            "new", "mw", "gw", "says", "after", "over", "into", "be", "will", "has", "are"}
    return {w for w in words if w not in stop and len(w) > 2}


def cluster(items):
    """Same story from several outlets: Jaccard similarity of title words >= 0.5 (within 3 days)."""
    reps = []
    for it in sorted(items, key=lambda x: x["weight"], reverse=True):
        tk = _tokens(it["title"])
        for r in reps:
            if r["_tk"] and tk and len(tk & r["_tk"]) / len(tk | r["_tk"]) >= 0.5 and \
                    abs((it["published"] - r["published"]).total_seconds()) < 3 * 86400:
                r["outlets"].add(it["source"])
                if not r.get("image") and it.get("image"):
                    r["image"] = it["image"]
                break
        else:
            it["_tk"], it["outlets"] = tk, {it["source"]}
            reps.append(it)
    return reps


def score(it, now):
    age_h = max((now - it["published"]).total_seconds() / 3600, 0)
    return round(0.5 ** (age_h / 36) * (it["weight"] + 0.6 * (len(it["outlets"]) - 1) + (0.5 if it["israel"] else 0)
                                       + (0.1 if it.get("image") else 0)), 4)


def load_feeds(path):
    with open(path, encoding="utf-8-sig", newline="") as f:
        return [r for r in csv.DictReader(f) if r.get("url") and not (r.get("name") or "").startswith("#")]


def load_previous(src):
    if not src:
        return []
    try:
        raw = fetch(src) if src.startswith("http") else Path(src).read_bytes()
        return json.loads(raw).get("items", [])
    except Exception:
        return []


def run(feeds, previous=None, now=None, fetcher=fetch) -> dict:
    now = now or datetime.now(timezone.utc)
    cutoff = now - timedelta(days=KEEP_DAYS)
    items, status = [], []
    for f in feeds:
        url = f["url"]
        if "{q}" in url:
            url = url.replace("{q}", urllib.parse.quote_plus(f.get("query") or ""))
        try:
            got = parse_feed(fetcher(url), f)
            items += got
            status.append({"name": f["name"], "ok": True, "items": len(got)})
        except Exception as exc:
            status.append({"name": f["name"], "ok": False, "items": 0, "error": str(exc)[:160]})
    for p in previous or []:           # keep earlier stories (feeds only list their latest articles)
        d = _date(p.get("published"))
        if d and d >= cutoff:
            items.append({"title": p["title"], "url": p["url"], "source": p["source"], "published": d,
                          "image": p.get("image"), "weight": p.get("weight", 1.0), "hint": "",
                          "_text": p["title"], "_sections": p.get("sections")})
    seen, fresh = set(), []
    for it in items:
        if not it["published"] or it["published"] < cutoff or it["published"] > now + timedelta(hours=2):
            continue
        key = re.sub(r"[?#].*$", "", it["url"]).rstrip("/")
        if key in seen:
            continue
        seen.add(key)
        it["sections"] = it.pop("_sections", None) or classify(it)
        if it["sections"]:
            fresh.append(it)
    reps = cluster(fresh)
    out = []
    for it in reps:
        it["israel"] = bool(ISRAEL.search(it["_text"]))
        it["score"] = score(it, now)
        out.append({"id": hashlib.sha1(it["url"].encode()).hexdigest()[:12], "title": it["title"], "url": it["url"],
                    "source": it["source"], "published": it["published"].isoformat(timespec="minutes"),
                    "image": it.get("image"), "sections": it["sections"], "israel": it["israel"],
                    "outlets": sorted(it["outlets"]), "weight": it["weight"], "score": it["score"]})
    keep = []
    for key, *_ in SECTIONS:           # at most PER_SECTION stories per section (best scores)
        sec = sorted((o for o in out if key in o["sections"]), key=lambda o: -o["score"])[:PER_SECTION]
        keep += [o for o in sec if o not in keep]
    keep.sort(key=lambda o: o["published"], reverse=True)
    return {"version": VERSION, "generated": now.isoformat(timespec="minutes"),
            "sections": [{"key": k, "label": l, "color": c} for k, l, c, *_ in SECTIONS],
            "items": keep, "feeds": status}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--previous")
    ap.add_argument("--feeds", default=str(Path(__file__).with_name("feeds.csv")))
    a = ap.parse_args(argv)
    res = run(load_feeds(a.feeds), load_previous(a.previous))
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    Path(a.out).write_text(json.dumps(res, ensure_ascii=False, indent=0), encoding="utf-8")
    ok = sum(1 for f in res["feeds"] if f["ok"])
    print(f"{len(res['items'])} stories; feeds ok {ok}/{len(res['feeds'])}")
    for f in res["feeds"]:
        if not f["ok"]:
            print(f"  feed failed: {f['name']}: {f.get('error')}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
