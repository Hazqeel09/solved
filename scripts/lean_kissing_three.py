"""Write the generated Lean rational certificates for the kissing number 12 in dimension 3, or check them.

Output: formal/Formal/Geometry/Kissing/KissingTwelveNumeric.lean (from solved/kissing_three.py).
Lean re-checks every certificate; the generator is not trusted.
"""

import argparse
import sys

from scripts.catalogue_io import ROOT
from solved.kissing_three import render_numeric, verify_all

TARGET = ROOT / "formal" / "Formal" / "Geometry" / "Kissing" / "KissingTwelveNumeric.lean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if the file is out of date")
    args = parser.parse_args()
    verify_all()
    text = render_numeric()
    name = TARGET.relative_to(ROOT)
    if args.check:
        if not TARGET.exists() or TARGET.read_text() != text:
            sys.exit(f"out of date: {name}; run python -m scripts.lean_kissing_three")
        print("Generated Lean KissingTwelve numeric data is up to date.")
        return
    TARGET.write_text(text)
    print(f"Wrote {name}.")


if __name__ == "__main__":
    main()
