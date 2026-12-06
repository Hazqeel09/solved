"""Repository root and strict loading of catalogue.json, shared by the repository scripts."""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def unique_object(pairs):
    """A JSON object hook that rejects duplicate keys instead of keeping the last one."""
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def load_catalogue(root=ROOT):
    return json.loads((root / "catalogue.json").read_text(), object_pairs_hook=unique_object)


def dump_catalogue(data):
    """The canonical text of catalogue.json: two-space indentation, UTF-8, trailing newline."""
    return json.dumps(data, indent=2, ensure_ascii=False) + "\n"
