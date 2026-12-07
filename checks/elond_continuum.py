"""Certificate for the continuum worst case of plain e-LOND on a reused panel.

Prints JSON (exact rationals as 'num/den' strings). For three settings, certified bounds
`lower <= W_K <= upper` on the worst-case FDR of plain e-LOND over every adaptive analyst and
valid e-variable on an atomless panel: the floor-cap grid value (lower) and the ceil-cap grid value
(upper), see `solved/elond_continuum.py` and PROOF.md. The decisive horizons K = 5, 6 are computed
with N = 1024 atoms, the table K = 1..10 with N = 256. Irrational levels are bracketed by rationals
(`gamma_lo <= gamma <= gamma_hi`). `--full` prints the table K = 1..10 at N = 1024 (about 3 min).
"""

import json
import sys
from fractions import Fraction

from solved.elond_continuum import (
    arah_gamma_hi,
    arah_gamma_lo,
    harmonic_gamma,
    worst_case_bounds,
)

SETTINGS = {
    "alpha_1/20_gamma_0.382793_over_t^1.5": (Fraction(1, 20), arah_gamma_lo, arah_gamma_hi),
    "alpha_1/10_gamma_1/(t(t+1))": (Fraction(1, 10), harmonic_gamma, harmonic_gamma),
    "alpha_1/20_gamma_1/(t(t+1))": (Fraction(1, 20), harmonic_gamma, harmonic_gamma),
}


def _row(n_atoms, k, alpha, g_lo, g_hi):
    lo, hi = worst_case_bounds(n_atoms, k, alpha, g_lo, g_hi)
    return {
        "lower": str(lo),
        "upper": str(hi),
        "lower_over_alpha": round(float(lo / alpha), 4),
        "upper_over_alpha": round(float(hi / alpha), 4),
        "certified_below_alpha": hi < alpha,
        "certified_above_alpha": lo > alpha,
    }


def certificate(full=False):
    out = {}
    for name, (alpha, g_lo, g_hi) in SETTINGS.items():
        entry = {"alpha": str(alpha)}
        entry["decisive_n1024"] = {str(k): _row(1024, k, alpha, g_lo, g_hi) for k in (5, 6)}
        n_table = 1024 if full else 256
        table = {str(k): _row(n_table, k, alpha, g_lo, g_hi) for k in range(1, 11)}
        entry[f"table_n{n_table}"] = table
        entry["certified_K_star_n1024"] = {
            "below_alpha_for_K<=5": entry["decisive_n1024"]["5"]["certified_below_alpha"],
            "above_alpha_for_K>=6": entry["decisive_n1024"]["6"]["certified_above_alpha"],
        }
        out[name] = entry
    return out


def main():
    print(json.dumps(certificate("--full" in sys.argv), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
