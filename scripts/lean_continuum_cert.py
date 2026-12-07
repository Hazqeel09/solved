"""Write the generated Lean data of the continuum certificates, or check it is current (--check).

Output: formal/Formal/Stats/ELONDReuse/ContinuumData.lean (from solved/lean_continuum_cert.py).
Lean re-checks every inequality; the generator is not trusted.
"""

import argparse
import sys

from scripts.catalogue_io import ROOT
from solved.lean_continuum_cert import render

TARGET = ROOT / "formal" / "Formal" / "Stats" / "ELONDReuse" / "ContinuumData.lean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if the file is out of date")
    args = parser.parse_args()
    text = render()
    name = TARGET.relative_to(ROOT)
    if args.check:
        if not TARGET.exists() or TARGET.read_text() != text:
            sys.exit(f"out of date: {name}; run python -m scripts.lean_continuum_cert")
        print("Generated continuum certificate data is up to date.")
        return
    TARGET.write_text(text)
    print(f"Wrote {name}.")


if __name__ == "__main__":
    main()
