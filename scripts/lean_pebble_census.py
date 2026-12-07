"""Write the generated Lean data of the series-parallel census (Result 5), or check it is current (--check).

Output: formal/Formal/Stats/TransformerPebbling/CensusData.lean (one record per isomorphism class of
two-terminal series-parallel DAG with at most nine edges, with exact witnesses for the recompute and
one-shot numbers), CensusGlueData.lean (composition witnesses for the completeness and realizability proofs)
and the chained check modules CensusCheck*.lean, CensusRowsU*.lean, CensusDersU*.lean and the assemblies
CensusChecks.lean, CensusRows.lean, CensusDers.lean, all from solved/lean_pebble_census.py. Lean re-checks every witness; the generator is not trusted. The theorem registry is generated separately by `python -m scripts.lean_registry`.
"""

import argparse
import sys

from scripts.catalogue_io import ROOT
from solved.lean_pebble_census import render_all

DIR = ROOT / "formal" / "Formal" / "Stats" / "TransformerPebbling"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if the file is out of date")
    args = parser.parse_args()
    targets = [(DIR / name, text) for name, text in render_all().items()]
    stale = [tg for tg, text in targets if not tg.exists() or tg.read_text() != text]
    if args.check:
        if stale:
            names = ", ".join(str(tg.relative_to(ROOT)) for tg in stale)
            sys.exit(f"out of date: {names}; run python -m scripts.lean_pebble_census")
        print("Generated Lean census data is up to date.")
        return
    for tg, text in targets:
        tg.parent.mkdir(parents=True, exist_ok=True)
        tg.write_text(text)
    print(f"Wrote {len(targets)} files in {DIR.relative_to(ROOT)}.")


if __name__ == "__main__":
    main()
