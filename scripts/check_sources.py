"""Check that each catalogue source resolves to the work its recorded title names (network).

Every source records a `title`. A DOI URL is resolved through the Crossref REST API and, for DOIs
that Crossref does not hold (DataCite registers e.g. LIPIcs and Zenodo DOIs), the DataCite REST
API; a DOI that neither registers is looked up in the doi.org handle service to tell a
nonexistent DOI from one without title metadata. arXiv URLs are resolved in batches through the
arXiv export API, with the interval between requests that arXiv asks API clients to keep. The
registered title must match the recorded one after normalization.

Outcomes: MATCH; MISMATCH (registered title differs); MISSING (the DOI does not exist);
UNRESOLVED (the service could not be reached after retries); UNCHECKED (no title can be obtained
mechanically for this URL). The exit status is nonzero for MISMATCH, MISSING and UNRESOLVED.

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

USER_AGENT = "solved-catalogue-source-check/1.1"
ATOM = "{http://www.w3.org/2005/Atom}"
DOI = re.compile(r"^https://(?:dx\.)?doi\.org/(10\.\d{4,9}/\S+)$", re.I)
ARXIV = re.compile(r"^https://arxiv\.org/(?:abs|pdf)/([^\s?#]+?)(?:v\d+)?(?:\.pdf)?$", re.I)
ARXIV_BATCH = 50  # ids per export-API request
ARXIV_INTERVAL = 3.0  # seconds between arXiv API requests (arXiv API terms of use)
RETRIES = 4
RETRYABLE = {429, 500, 502, 503, 504}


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


class NotFound(Exception):
    """The service answered that the requested record does not exist (HTTP 404)."""


class Unreachable(Exception):
    """The service could not be reached, or kept refusing, after all retries."""


def http_fetch(url, accept, sleep=time.sleep):
    """GET url; retry rate limits and server errors with exponential backoff (honouring
    Retry-After); raise NotFound on 404 and Unreachable when the retries are exhausted."""
    request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": accept})
    wait = 2.0
    for attempt in range(RETRIES + 1):
        try:
            with urllib.request.urlopen(request, timeout=30) as response:
                return response.read()
        except urllib.error.HTTPError as error:
            if error.code == 404:
                raise NotFound(url) from None
            if error.code not in RETRYABLE or attempt == RETRIES:
                raise Unreachable(f"HTTP {error.code}") from None
            retry_after = error.headers.get("Retry-After") if error.headers else None
            delay = float(retry_after) if retry_after and retry_after.isdigit() else wait
        except (urllib.error.URLError, TimeoutError) as error:
            if attempt == RETRIES:
                raise Unreachable(str(error)) from None
            delay = wait
        sleep(delay)
        wait *= 2
    raise AssertionError("unreachable")


class Resolver:
    """Registered titles for source URLs. `fetch(url, accept)` returns the response body, or
    raises NotFound / Unreachable; it is injectable so the logic can be tested offline."""

    def __init__(self, fetch=http_fetch, sleep=time.sleep):
        self.fetch = fetch
        self.sleep = sleep
        self.arxiv = {}

    def doi_titles(self, doi):
        """('titles', [...]) | ('missing', None) | ('no-metadata', None)."""
        quoted = urllib.parse.quote(doi)
        try:
            message = json.loads(
                self.fetch(f"https://api.crossref.org/works/{quoted}", "application/json")
            )
            message = message["message"]
            return "titles", message.get("title", []) + message.get("subtitle", [])
        except NotFound:
            pass
        try:
            record = json.loads(
                self.fetch(f"https://api.datacite.org/dois/{quoted}", "application/json")
            )
            return "titles", [t["title"] for t in record["data"]["attributes"].get("titles", [])]
        except NotFound:
            pass
        try:
            handle = json.loads(
                self.fetch(f"https://doi.org/api/handles/{quoted}", "application/json")
            )
        except NotFound:
            return "missing", None
        return ("no-metadata", None) if handle.get("responseCode") == 1 else ("missing", None)

    def load_arxiv(self, ids):
        """Fetch the titles of all arXiv ids, ARXIV_BATCH per request, ARXIV_INTERVAL apart."""
        pending = sorted(set(ids) - set(self.arxiv))
        for start in range(0, len(pending), ARXIV_BATCH):
            if start:
                self.sleep(ARXIV_INTERVAL)
            batch = pending[start : start + ARXIV_BATCH]
            query = urllib.parse.urlencode({"id_list": ",".join(batch), "max_results": len(batch)})
            feed = ElementTree.fromstring(
                self.fetch(f"https://export.arxiv.org/api/query?{query}", "*/*")
            )
            for entry in feed.iter(f"{ATOM}entry"):
                link = entry.findtext(f"{ATOM}id", "")
                if m := re.search(r"arxiv\.org/abs/(.+?)(?:v\d+)?$", link):
                    self.arxiv[m.group(1)] = " ".join(entry.findtext(f"{ATOM}title", "").split())


def check(entries, resolver, delay):
    """Classify every source. Returns {outcome: [(entry id, url, detail)]}."""
    sources = [(e["id"], s["url"], s["title"]) for e in entries for s in e["sources"]]
    arxiv_ids = [m.group(1) for _, url, _ in sources if (m := ARXIV.match(url))]
    results = {k: [] for k in ("MATCH", "MISMATCH", "MISSING", "UNRESOLVED", "UNCHECKED")}
    try:
        resolver.load_arxiv(arxiv_ids)
    except Unreachable as error:
        for slug, url, _ in sources:
            if ARXIV.match(url):
                results["UNRESOLVED"].append((slug, url, f"arXiv API: {error}"))
        arxiv_failed = True
    else:
        arxiv_failed = False
    for slug, url, title in sources:
        if m := ARXIV.match(url):
            if arxiv_failed:
                continue
            registered = resolver.arxiv.get(m.group(1))
            if registered is None:
                results["MISSING"].append((slug, url, "arXiv returned no record for this id"))
            elif titles_match(title, registered):
                results["MATCH"].append((slug, url, ""))
            else:
                results["MISMATCH"].append(
                    (slug, url, f"recorded {title!r}; registered {registered!r}")
                )
            continue
        if not (m := DOI.match(url)):
            results["UNCHECKED"].append((slug, url, "not a DOI or arXiv URL"))
            continue
        try:
            kind, titles = resolver.doi_titles(urllib.parse.unquote(m.group(1)))
        except Unreachable as error:
            results["UNRESOLVED"].append((slug, url, str(error)))
            continue
        finally:
            resolver.sleep(delay)
        if kind == "missing":
            results["MISSING"].append((slug, url, "no such DOI (Crossref, DataCite and doi.org)"))
        elif kind == "no-metadata":
            results["UNCHECKED"].append((slug, url, "DOI exists but no registry gives a title"))
        elif any(titles_match(title, t) for t in titles if t):
            results["MATCH"].append((slug, url, ""))
        else:
            results["MISMATCH"].append((slug, url, f"recorded {title!r}; registered {titles!r}"))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--id", nargs="*", help="catalogue ids to check (default: all)")
    parser.add_argument("--delay", type=float, default=0.5, help="seconds between DOI lookups")
    args = parser.parse_args()
    entries = load_catalogue(ROOT)["entries"]
    if args.id:
        unknown = set(args.id) - {e["id"] for e in entries}
        if unknown:
            parser.error(f"unknown ids: {sorted(unknown)}")
        entries = [e for e in entries if e["id"] in args.id]
    results = check(entries, Resolver(), args.delay)
    for outcome in ("UNCHECKED", "UNRESOLVED", "MISSING", "MISMATCH"):
        for slug, url, detail in results[outcome]:
            print(f"{outcome:<10} {slug}: {url}\n           {detail}")
    print(", ".join(f"{len(v)} {k.lower()}" for k, v in results.items()))
    sys.exit(1 if results["MISMATCH"] or results["MISSING"] or results["UNRESOLVED"] else 0)


if __name__ == "__main__":
    main()
