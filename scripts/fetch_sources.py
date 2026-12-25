#!/usr/bin/env python3
"""Download the official text of the statute (8 Del. C. ch. 1) and compare it with sources/manifest.json.

The text is not in this repository: 8 Del. C. § 397 forbids publishing it without authority. The manifest has one entry per section, with the official link and
the sha256 of our plain-text copy. So a new page design does not count as a change, but any new word does.

    python3 scripts/fetch_sources.py                      # download into sources/raw/ and compare
    python3 scripts/fetch_sources.py --offline            # compare the pages already downloaded
    python3 scripts/fetch_sources.py --accept 2026-10-01  # after reviewing the rules: make the new text the reference

The date for --accept is the "enacted as of" date on the cover of the official PDF. Exits with 1 if the text differs from the manifest.
"""
import argparse, concurrent.futures as cf, datetime as dt, hashlib, json, pathlib, re, sys, urllib.request
from html.parser import HTMLParser

ROOT = pathlib.Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "sources/manifest.json"
RAW = ROOT / "sources/raw/us-de"


def page_file(url):
    """.../sc04/index.html -> sources/raw/us-de/sc04.html"""
    return RAW / (url.split("/")[-2] + ".html")


def download(url):
    req = urllib.request.Request(url, headers={"User-Agent": "statute-archiver/0.1"})
    with urllib.request.urlopen(req, timeout=40) as r:
        return r.read()


def sha256(text):
    return hashlib.sha256(text.encode()).hexdigest()


class P(HTMLParser):
    """SectionHead divs open a section; <p> are its paragraphs; loose text after them is history."""
    def __init__(s):
        super().__init__(convert_charrefs=True); s.secs=[]; s.cur=None; s.mode=None; s.buf=[]
    def flush(s):
        t = re.sub(r"\s+", " ", "".join(s.buf)).strip(); s.buf=[]; return t
    def handle_starttag(s, tag, a):
        a = dict(a); cls = a.get("class") or ""
        if tag == "footer": s.stop()
        elif tag == "div" and "SectionHead" in cls:
            s.close_hist(); s.cur = {"id": a.get("id"), "head": "", "paragraphs": [], "history": ""}
            s.secs.append(s.cur); s.mode = "head"; s.buf = []
        elif tag == "p" and s.cur is not None:
            s.close_hist(); s.mode = "p"; s.ind = cls; s.buf = []
    def close_hist(s):
        if s.cur is not None and s.mode == "hist":
            s.cur["history"] = (s.cur["history"] + " " + s.flush()).strip()
    def handle_endtag(s, tag):
        if s.cur is None: return
        if tag == "div" and s.mode == "head": s.cur["head"] = s.flush(); s.mode = "hist"
        elif tag == "p" and s.mode == "p":
            t = s.flush()
            if t: s.cur["paragraphs"].append({"class": s.ind, "text": t})
            s.mode = "hist"
        elif tag == "body": s.close_hist(); s.mode = None
    def stop(s): s.close_hist(); s.mode = None; s.cur = None
    def handle_data(s, d):
        if s.mode: s.buf.append(d)


def sections(page):
    """The number and plain text of each section on a page."""
    p = P()
    p.feed(page.decode("utf-8"))
    p.close()
    for s in p.secs:
        m = re.match(r"§+\s*([0-9]+[A-Za-z]?)\.?\s*(.*)", s["head"])
        assert m, s["head"]
        body = "\n".join(q["text"] for q in s["paragraphs"])
        yield m[1], f"§ {m[1]}. {m[2]}\n\n{body}\n\nHistory: {s['history']}\n"


def save(path, text, reference):
    """Write a section. If the statute changed, keep the reviewed version beside it, to compare."""
    if path.exists() and path.read_text() != text and sha256(path.read_text()) == reference:
        path.rename(path.with_suffix(".old.txt"))
    path.write_text(text)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--offline", action="store_true", help="use the pages already downloaded")
    ap.add_argument("--accept", metavar="YYYY-MM-DD", type=dt.date.fromisoformat, help="update the manifest; the date is on the cover of the official PDF")
    a = ap.parse_args()

    entries = {e["section"]: e for e in json.loads(MANIFEST.read_text())}
    urls = sorted({e["url"].split("#")[0] for e in entries.values()})
    (RAW / "sections").mkdir(parents=True, exist_ok=True)
    if not a.offline:
        with cf.ThreadPoolExecutor(4) as ex:
            for url, page in zip(urls, ex.map(download, urls)):
                page_file(url).write_bytes(page)

    common = next(iter(entries.values()))  # jurisdiction, title, dates
    found, changed = [], []
    for url in urls:
        for sec, text in sections(page_file(url).read_bytes()):
            path = RAW / "sections" / f"{sec}.txt"
            reference = entries.get(sec, {}).get("sha256")
            save(path, text, reference)
            if sha256(text) != reference:
                changed.append(sec)
            found.append({**common, "section": sec, "url": f"{url}#{sec}", "local_path": str(path.relative_to(ROOT)), "sha256": sha256(text)})
    gone = sorted(set(entries) - {e["section"] for e in found})

    print(f"{len(found)} sections, {len(changed)} changed, {len(gone)} gone")
    if a.accept:
        date = {"enacted_as_of": str(a.accept)} | ({} if a.offline else {"retrieved": str(dt.date.today())})
        MANIFEST.write_text(json.dumps([e | date for e in found], indent=1) + "\n")
        return 0
    if changed or gone:
        print("WARNING: the official text is not the one the rules were written from. Review the rules of these sections, then use --accept:\n  "
              + ", ".join("§" + s for s in changed + gone), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
