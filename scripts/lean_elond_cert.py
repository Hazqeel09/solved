"""Write the generated Lean data of the Result 3 certificates, or check it is current (--check).

Output: formal/Formal/Stats/ELONDReuse/Result3Data.lean (value tables and policy trees for
K = 5, ..., 8 at N = 2^8, from solved/lean_elond_cert.py). Lean re-checks every inequality; the
generator is not trusted. The theorem registry is generated separately by `python -m scripts.lean_registry`.
"""

import argparse
import sys

from scripts.catalogue_io import ROOT
from solved.lean_elond_cert import render

TARGET = ROOT / "formal" / "Formal" / "Stats" / "ELONDReuse" / "Result3Data.lean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if the file is out of date")
    args = parser.parse_args()
    text = render()
    name = TARGET.relative_to(ROOT)
    if args.check:
        if not TARGET.exists() or TARGET.read_text() != text:
            sys.exit(f"out of date: {name}; run python -m scripts.lean_elond_cert")
        print("Generated Lean certificate data is up to date.")
        return
    TARGET.parent.mkdir(parents=True, exist_ok=True)
    TARGET.write_text(text)
    print(f"Wrote {name}.")


if __name__ == "__main__":
    main()
