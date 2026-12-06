"""Validate research metadata, references and generated navigation."""

import argparse
import json
import re
from collections import Counter
from datetime import date
from pathlib import Path
from urllib.parse import unquote, urlsplit

from scripts.catalogue_io import ROOT, dump_catalogue, load_catalogue, unique_object
from scripts.lean_decls import declarations, forbidden_constructs
from scripts.lean_registry import (
    AUDIT,
    REGISTRY,
    cited_theorems,
    render_audit,
    render_registry,
    unreachable_modules,
)

__all__ = ["ROOT", "REGISTRIES", "unique_object", "validate", "validate_mathlib_registry"]

STATUSES = {"open", "proof-draft", "finite-verification", "reviewed-proof", "withdrawn"}
REVIEW_STATES = {"independent-review-pending", "independently-reviewed"}
FORMAL_STATES = {"none", "supporting-lemmas", "complete"}
# Whether an entry presents new mathematics, re-derives established results, or both. The
# manuscript says which claims are which (CONTRIBUTING.md, item 3).
NOVELTY = {"new", "known", "mixed"}
ENTRY_KEYS = {
    "required": {
        "id",
        "title",
        "subject",
        "status",
        "review",
        "statement",
        "proof",
        "tests",
        "implementation",
        "formalization",
        "sources",
        "dependencies",
        "novelty",
    },
    # source_digest: SHA-256 of the private manuscript an entry was imported from (provenance;
    # see docs/verification.md). The input itself stays outside the repository.
    "optional": {"review_links", "source_digest"},
}
FORMAL_KEYS = {
    "required": {"status", "files", "scope"},
    "optional": {"theorems", "statement_correspondence"},
}
SOURCE_KEYS = {"required": {"url", "recorded", "title"}, "optional": set()}
LEAN_BEGIN = "<!-- BEGIN GENERATED LEAN STATUS -->"
LEAN_END = "<!-- END GENERATED LEAN STATUS -->"
# Theorem registries: the Lean 4.8 core project lean/ (maintained by hand) and the Mathlib
# project formal/ (generated from this catalogue by scripts.lean_registry).
REGISTRIES = ("docs/formalization.json", REGISTRY)


def local_file(root, name):
    if not isinstance(name, str) or not name or Path(name).is_absolute():
        raise ValueError(f"invalid relative file: {name!r}")
    path = (root / name).resolve()
    if not path.is_relative_to(root.resolve()) or not path.is_file():
        raise ValueError(f"missing or exterior file: {name}")
    return path


def check_keys(where, obj, keys):
    if not isinstance(obj, dict):
        raise ValueError(f"{where}: expected an object")
    missing = keys["required"] - obj.keys()
    unknown = obj.keys() - keys["required"] - keys["optional"]
    if missing or unknown:
        raise ValueError(f"{where}: missing keys {sorted(missing)}, unknown keys {sorted(unknown)}")


def nonempty_text(where, value):
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{where} must be nonempty text")


def mentioned(name, text):
    """True when a theorem's short name appears as a whole identifier in the text."""
    short = re.escape(name.rpartition(".")[2])
    return re.search(rf"(?<![\w']){short}(?![\w'])", text) is not None


def validate_formalization(slug, item, root, legacy_registry):
    formal = item["formalization"]
    check_keys(f"{slug}.formalization", formal, FORMAL_KEYS)
    nonempty_text(f"{slug}: formalization scope", formal["scope"])
    if formal["status"] not in FORMAL_STATES:
        raise ValueError(f"{slug}: invalid formalization state")
    files = formal["files"]
    if not isinstance(files, list) or bool(files) != (formal["status"] != "none"):
        raise ValueError(f"{slug}: inconsistent formalization files")
    if len(set(files)) != len(files):
        raise ValueError(f"{slug}: duplicate formalization file")
    for name in files:
        if not name.endswith(".lean") or not name.startswith(("lean/", "formal/")):
            raise ValueError(f"{slug}: formalization files must be Lean modules: {name}")
        local_file(root, name)
    correspondence = formal.get("statement_correspondence")
    if formal["status"] == "complete" and not correspondence:
        raise ValueError(f"{slug}: complete formalization needs a statement correspondence")
    if correspondence is not None and correspondence != f"results/{slug}/FORMALIZATION.md":
        raise ValueError(f"{slug}: statement correspondence path must match id")
    named = formal.get("theorems", [])
    if not isinstance(named, list) or any(not isinstance(n, str) or not n for n in named):
        raise ValueError(f"{slug}: theorems must be a list of declaration names")
    if len(set(named)) != len(named):
        raise ValueError(f"{slug}: duplicate theorem name")
    if formal["status"] == "complete" and not named:
        raise ValueError(f"{slug}: complete formalization needs named theorem declarations")
    if formal["status"] == "none" and named:
        raise ValueError(f"{slug}: theorems need formalization files")
    if len({name.split("/", 1)[0] for name in files}) > 1:
        raise ValueError(f"{slug}: cite modules of one Lean project per entry")
    declared = {name: declarations(local_file(root, name).read_text()) for name in files}
    for theorem in named:
        owners = [name for name in files if theorem in declared[name]]
        if len(owners) != 1:
            raise ValueError(f"{slug}: {theorem} must be declared in exactly one cited file")
        if owners[0].startswith("lean/") and theorem not in legacy_registry.get(owners[0], ()):
            raise ValueError(f"{slug}: {theorem} is missing from {REGISTRIES[0]}")
    text = local_file(root, item["proof"]).read_text()
    if correspondence:
        text += local_file(root, correspondence).read_text()
    unnamed = [theorem for theorem in named if not mentioned(theorem, text)]
    if unnamed:
        raise ValueError(f"{slug}: correspondence or manuscript must name {', '.join(unnamed)}")


def validate(data, root):
    if (
        not isinstance(data, dict)
        or data.get("schema_version") != 1
        or set(data)
        != {
            "schema_version",
            "entries",
        }
    ):
        raise ValueError("expected catalogue schema version 1 with only an entry list")
    entries = data["entries"]
    if not isinstance(entries, list) or not entries:
        raise ValueError("expected nonempty entry list")
    legacy_registry = {
        module["file"]: set(module["theorems"])
        for module in json.loads(local_file(root, REGISTRIES[0]).read_text())["modules"]
    }
    by_id = {}
    for item in entries:
        slug = item.get("id", "") if isinstance(item, dict) else ""
        if not re.fullmatch(r"[a-z][a-z0-9]*(?:-[a-z0-9]+)*", slug) or slug in by_id:
            raise ValueError(f"invalid or duplicate id: {slug!r}")
        check_keys(slug, item, ENTRY_KEYS)
        by_id[slug] = item
        for key in ("title", "subject", "statement"):
            nonempty_text(f"{slug}: {key}", item[key])
        if item["status"] not in STATUSES:
            raise ValueError(f"{slug}: invalid status")
        if item["review"] not in REVIEW_STATES:
            raise ValueError(f"{slug}: invalid review state")
        reviewed = item["review"] == "independently-reviewed"
        if reviewed and not item.get("review_links"):
            raise ValueError(f"{slug}: independent review needs a public record")
        if item["status"] == "reviewed-proof" and not reviewed:
            raise ValueError(f"{slug}: reviewed proof needs independent review")
        if "source_digest" in item and not re.fullmatch(
            r"[0-9a-f]{64}", str(item["source_digest"])
        ):
            raise ValueError(f"{slug}: source_digest must be a lowercase SHA-256 hex digest")
        if item["novelty"] not in NOVELTY:
            raise ValueError(f"{slug}: novelty must be one of {sorted(NOVELTY)}")
        if item["proof"] != f"results/{slug}/PROOF.md":
            raise ValueError(f"{slug}: proof path must match id")
        local_file(root, item["proof"])
        for key in ("tests", "implementation", "dependencies", "sources"):
            if not isinstance(item[key], list):
                raise ValueError(f"{slug}: {key} must be a list")
            if len(set(map(json.dumps, item[key]))) != len(item[key]):
                raise ValueError(f"{slug}: duplicate item in {key}")
        for test in item["tests"]:
            if not isinstance(test, str) or not re.fullmatch(r"test_[a-z0-9_]+\.py", test):
                raise ValueError(f"{slug}: invalid test file {test!r}")
            local_file(root, f"tests/{test}")
        for name in item["implementation"]:
            local_file(root, name)
        if item["status"] == "finite-verification" and not item["tests"]:
            raise ValueError(f"{slug}: finite verification needs executable checks")
        validate_formalization(slug, item, root, legacy_registry)
        if not item["sources"]:
            raise ValueError(f"{slug}: primary references are required")
        for source in item["sources"]:
            check_keys(f"{slug}: source", source, SOURCE_KEYS)
            parts = urlsplit(source["url"] if isinstance(source["url"], str) else "")
            if parts.scheme != "https" or not parts.netloc:
                raise ValueError(f"{slug}: invalid source URL")
            try:
                date.fromisoformat(source["recorded"])
            except (TypeError, ValueError):
                raise ValueError(f"{slug}: source recorded date must be YYYY-MM-DD") from None
            nonempty_text(f"{slug}: source title", source["title"])
    active, finished = set(), set()

    def visit(slug):
        if slug not in by_id:
            raise ValueError(f"missing dependency: {slug}")
        if slug in active:
            raise ValueError(f"cyclic dependency: {slug}")
        if slug in finished:
            return
        active.add(slug)
        for dependency in by_id[slug]["dependencies"]:
            visit(dependency)
        active.remove(slug)
        finished.add(slug)

    for slug in by_id:
        visit(slug)
    actual = {p.relative_to(root).as_posix() for p in (root / "results").glob("*/PROOF.md")}
    if actual != {item["proof"] for item in entries}:
        raise ValueError("every manuscript must have exactly one catalogue entry")
    cited_theorems(entries, root)
    validate_mathlib_registry(root, entries)
    return entries


def lean_sources(root):
    """Every Lean source of both projects that the builds compile."""
    patterns = ("formal/Formal.lean", "formal/Formal/**/*.lean", "formal/FormalTests/*.lean")
    patterns += ("formal/FormalTests.lean", "lean/*.lean")
    return sorted({path for pattern in patterns for path in root.glob(pattern)})


def validate_mathlib_registry(root, entries=None):
    """The generated registry and axiom audit match the catalogue, and no source can bypass them.

    The audit itself runs when the Lean project builds: each `#assert_standard_axioms` fails unless
    the theorem depends on no axiom beyond propext, Classical.choice and Quot.sound.
    """
    if entries is None:
        entries = load_catalogue(root)["entries"]
    for path in lean_sources(root):
        found = forbidden_constructs(path.read_text())
        if found:
            raise ValueError(f"{path.relative_to(root)}: forbidden {', '.join(found)}")
    if local_file(root, REGISTRY).read_text() != render_registry(entries, root):
        raise ValueError(f"{REGISTRY} is stale; run python -m scripts.lean_registry")
    if local_file(root, AUDIT).read_text() != render_audit(entries, root):
        raise ValueError(f"{AUDIT} is stale; run python -m scripts.lean_registry")
    missing = unreachable_modules(root)
    if missing:
        raise ValueError(
            f"formal/Formal.lean does not import (even indirectly): {', '.join(missing)}"
        )


def check_links(root):
    # Repository prose uses inline links. External references are recorded, not fetched in CI.
    for path in root.rglob("*.md"):
        if any(part.startswith(".") for part in path.relative_to(root).parts):
            continue
        # Code is not prose: drop fenced blocks, then inline code spans (any backtick run length).
        text = re.sub(r"```.*?```", "", path.read_text(), flags=re.S)
        text = re.sub(r"(`+)(?!`).*?(?<!`)\1(?!`)", "", text, flags=re.S)
        for target in re.findall(r"\]\(([^\s)]+)\)", text):
            parts = urlsplit(target.strip("<>"))
            if parts.scheme or not parts.path:
                continue
            referenced = (path.parent / unquote(parts.path)).resolve()
            if not referenced.is_relative_to(root.resolve()) or not referenced.is_file():
                raise ValueError(f"{path.relative_to(root)}: broken local link {target}")


def contents(entries):
    rows = [
        "# Contents",
        "",
        "Generated from [catalogue.json](catalogue.json). Status describes the main statement; formalization may cover only supporting lemmas.",
        "",
    ]
    for subject in sorted({entry["subject"] for entry in entries}):
        rows.extend([f"## {subject}", "", "| Result | Status | Formalization |", "|---|---|---|"])
        for entry in entries:
            if entry["subject"] == subject:
                rows.append(
                    f"| [{entry['title']}]({entry['proof']}) | {entry['status']} | {entry['formalization']['status']} |"
                )
        rows.append("")
    return "\n".join(rows)


def count_phrase(counts, names):
    """`counts` rendered in the order of `names`, omitting zero counts."""
    return ", ".join(
        f"{counts.get(key, 0)} {name}" for key, name in names.items() if counts.get(key, 0)
    )


def catalogue_summary(entries):
    """One generated sentence of catalogue counts, so the README cannot drift from the records."""

    status = count_phrase(
        Counter(e["status"] for e in entries),
        {
            "proof-draft": "proof drafts",
            "finite-verification": "finite verification records",
            "reviewed-proof": "reviewed proofs",
            "open": "open problems",
            "withdrawn": "withdrawn entries",
        },
    )
    formal = count_phrase(
        Counter(e["formalization"]["status"] for e in entries),
        {
            "complete": "complete",
            "supporting-lemmas": "supporting lemmas only",
            "none": "not formalized",
        },
    )
    novelty = count_phrase(
        Counter(e["novelty"] for e in entries),
        {
            "new": "new",
            "mixed": "mixed",
            "known": "known results",
        },
    )
    reviewed = sum(e["review"] == "independently-reviewed" for e in entries)
    return (
        f"**Catalogue:** {len(entries)} entries ({status}). Lean: {formal}. Novelty: {novelty}. "
        f"Independently reviewed: {reviewed} of {len(entries)}."
    )


def readme_status(text, entries):
    """Keep the public verification labels synchronized with their scoped records."""
    if text.count(LEAN_BEGIN) != 1 or text.count(LEAN_END) != 1:
        raise ValueError("README needs exactly one generated Lean-status section")
    start, end = text.index(LEAN_BEGIN), text.index(LEAN_END)
    if start >= end:
        raise ValueError("README Lean-status markers are reversed")
    labels = {
        "complete": "✅ Complete",
        "supporting-lemmas": "🟡 Supporting lemmas",
        "none": "⬜ Not formalized",
    }
    order = {status: i for i, status in enumerate(labels)}
    rows = [
        LEAN_BEGIN,
        "",
        catalogue_summary(entries),
        "",
        "✅ Complete formalization of the entry's stated main claim · 🟡 Checked supporting lemmas · ⬜ No Lean formalization.",
        "",
        "| Result | Lean verification |",
        "|---|---|",
    ]
    for entry in sorted(entries, key=lambda e: order[e["formalization"]["status"]]):
        formal = entry["formalization"]
        label = labels[formal["status"]]
        if formal["status"] == "complete":
            label = f"[{label}]({formal['statement_correspondence']})"
        rows.append(f"| [{entry['title']}]({entry['proof']}) | {label} |")
    rows.extend(["", LEAN_END])
    return text[:start] + "\n".join(rows) + text[end + len(LEAN_END) :]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-index", action="store_true")
    args = parser.parse_args()
    data = load_catalogue(ROOT)
    if (ROOT / "catalogue.json").read_text() != dump_catalogue(data):
        raise ValueError("catalogue.json is not in canonical form (two-space JSON, UTF-8)")
    entries = validate(data, ROOT)
    generated = contents(entries)
    path = ROOT / "CONTENTS.md"
    if args.write_index:
        path.write_text(generated)
    elif not path.is_file() or path.read_text() != generated:
        raise ValueError("CONTENTS.md is stale; run with --write-index")
    readme = ROOT / "README.md"
    old_readme = readme.read_text()
    new_readme = readme_status(old_readme, entries)
    if args.write_index:
        readme.write_text(new_readme)
    elif old_readme != new_readme:
        raise ValueError("README Lean status is stale; run with --write-index")
    check_links(ROOT)
    print(f"Validated {len(entries)} entries, dependency graph and local Markdown links.")


if __name__ == "__main__":
    main()
