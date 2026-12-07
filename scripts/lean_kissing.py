"""Write the generated Lean addition-theorem identities for the Delsarte bound, or check them (--check).

Output: formal/Formal/Geometry/Kissing/KissingHarmonics.lean (from solved/lean_kissing.py).
Lean re-checks every identity; the generator is not trusted.
"""

import argparse
import sys

from scripts.catalogue_io import ROOT
from solved.lean_kissing import render

TARGET = ROOT / "formal" / "Formal" / "Geometry" / "Kissing" / "KissingHarmonics.lean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if the file is out of date")
    args = parser.parse_args()
    text = render()
    name = TARGET.relative_to(ROOT)
    if args.check:
        if not TARGET.exists() or TARGET.read_text() != text:
            sys.exit(f"out of date: {name}; run python -m scripts.lean_kissing")
        print("Generated Lean Kissing data is up to date.")
        return
    TARGET.write_text(text)
    print(f"Wrote {name}.")


if __name__ == "__main__":
    main()
