"""Check that each catalogue source resolves to the work its recorded title names (network).

For every source with a `title`, a DOI URL is resolved through the Crossref REST API and an arXiv
URL through the arXiv export API; the registered title must match the recorded one after
normalization. Other URLs cannot be resolved to a title mechanically and are reported as
unchecked. Entries whose sources lack titles are reported too.

This is a maintenance check, not part of CI: it needs network access and depends on external
services. It sends a generic User-Agent and no personal data.

    python -m scripts.check_sources              # every entry
    python -m scripts.check_sources --id ID ...  # selected entries
"""

import argparse
import json
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from difflib import SequenceMatcher
from xml.etree import ElementTree

from scripts.catalogue_io import ROOT, load_catalogue

USER_AGENT = "solved-catalogue-source-check/1.0"
ATOM = "{http://www.w3.org/2005/Atom}"
DOI = re.compile(r"^https://(?:dx\.)?doi\.org/(10\.\d{4,9}/\S+)$", re.I)
ARXIV = re.compile(r"^https://arxiv\.org/(?:abs|pdf)/([^\s?#]+?)(?:v\d+)?(?:\.pdf)?$", re.I)


def normalize(title):
    """Lowercase ASCII words of a title, without markup, accents or punctuation."""
    text = unicodedata.normalize("NFKD", title)
    text = "".join(c for c in text if not unicodedata.combining(c))
    text = re.sub(r"<[^>]+>|\$|\\[a-zA-Z]+", " ", text)
    return " ".join(re.findall(r"[a-z0-9]+", text.lower()))


def titles_match(recorded, registered):
    a, b = normalize(recorded), normalize(registered)
    if not a or not b:
        return False
    if a == b or (len(a) >= 20 and a in b) or (len(b) >= 20 and b in a):
        return True
    return SequenceMatcher(None, a, b).ratio() >= 0.9


def fetch(url, accept):
    request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": accept})
    with urllib.request.urlopen(request, timeout=30) as response:
        return response.read()


def registered_titles(url):
    """The titles a resolver registers for the URL, or None when it cannot be resolved here."""
    if m := DOI.match(url):
        doi = urllib.parse.unquote(m.group(1))
        body = fetch(
            f"https://api.crossref.org/works/{urllib.parse.quote(doi)}", "application/json"
        )
        message = json.loads(body)["message"]
        return message.get("title", []) + message.get("subtitle", [])
    if m := ARXIV.match(url):
        query = urllib.parse.urlencode({"id_list": m.group(1)})
        feed = ElementTree.fromstring(fetch(f"https://export.arxiv.org/api/query?{query}", "*/*"))
        return [" ".join(e.findtext(f"{ATOM}title", "").split()) for e in feed.iter(f"{ATOM}entry")]
    return None


def check(entries, delay):
    problems, unchecked, untitled, checked = [], [], [], 0
    for entry in entries:
        for source in entry["sources"]:
            url, title = source["url"], source.get("title")
            if not title:
                untitled.append((entry["id"], url))
                continue
            try:
                titles = registered_titles(url)
            except (urllib.error.URLError, TimeoutError, ValueError, KeyError) as error:
                problems.append((entry["id"], url, f"unresolvable: {error}"))
                continue
            finally:
                time.sleep(delay)
            if titles is None:
                unchecked.append((entry["id"], url))
            elif not any(titles_match(title, t) for t in titles if t):
                problems.append((entry["id"], url, f"recorded {title!r}; registered {titles!r}"))
            else:
                checked += 1
    return problems, unchecked, untitled, checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--id", nargs="*", help="catalogue ids to check (default: all)")
    parser.add_argument("--delay", type=float, default=0.5, help="seconds between requests")
    args = parser.parse_args()
    entries = load_catalogue(ROOT)["entries"]
    if args.id:
        unknown = set(args.id) - {e["id"] for e in entries}
        if unknown:
            parser.error(f"unknown ids: {sorted(unknown)}")
        entries = [e for e in entries if e["id"] in args.id]
    problems, unchecked, untitled, checked = check(entries, args.delay)
    for slug, url in untitled:
        print(f"UNTITLED   {slug}: {url}")
    for slug, url in unchecked:
        print(f"UNCHECKED  {slug}: {url}")
    for slug, url, detail in problems:
        print(f"MISMATCH   {slug}: {url}\n           {detail}")
    print(
        f"{checked} matched, {len(problems)} problems, {len(unchecked)} not resolvable "
        f"mechanically, {len(untitled)} without a recorded title."
    )
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()
