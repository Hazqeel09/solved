"""Certificate for e-LOND on a reused panel (see results/elond-adaptive-reuse/PROOF.md).

Prints JSON with exact rational values (as 'num/den' strings): the worst-case FDR of plain
e-LOND over every analyst and valid e-variable for one reused panel, the explicit optimal
analyst replayed outcome by outcome, the same worst case under the transcript-discount weights,
the exact total transcript weight, and the explicit analyst against "retire the panel at its
first commit" with fresh panels.
"""

import json
from fractions import Fraction

from solved.elond_reuse import (
    budgeted_level,
    capped_weight,
    extract_attack,
    fresh_panel_attack_fdr,
    fresh_panel_bruteforce_fdr,
    harmonic_gamma,
    replay_attack,
    tree_weight_sum,
    universal_tree_weight,
    worst_case_fdr,
)

ALPHA = Fraction(1, 10)


def _f(x):
    return str(x)


def _unit(t, r):
    return Fraction(1)


def _uniform(t, r):
    return Fraction(1, 2 ** (t - 1))


def certificate():
    n, horizon = 8, 7
    value, nodes = extract_attack(n, horizon, ALPHA)
    replay = replay_attack(n, horizon, ALPHA, nodes)
    plain_table = {str(k): _f(worst_case_fdr(n, k, ALPHA)) for k in range(1, 9)}
    half = Fraction(1, 2)
    discount = {}
    for name, weight in (
        ("plain", _unit),
        ("uniform_2^-(t-1)", _uniform),
        ("universal_code", universal_tree_weight),
    ):
        discount[name] = {
            "worst_case_fdr": _f(worst_case_fdr(6, 6, half, harmonic_gamma, weight)),
            "bound_alpha_times_tree_weight": _f(half * tree_weight_sum(harmonic_gamma, 6, weight)),
        }
    discount["alpha_times_sum_gamma"] = _f(half * sum(harmonic_gamma(t) for t in range(1, 7)))
    retire = {
        "alpha_times_sum_gamma": _f(ALPHA * sum(harmonic_gamma(t) for t in range(1, 10))),
        "one_panel_commit_cap_1": _f(worst_case_fdr(8, 9, ALPHA, max_commits=1)),
        "one_panel_commit_cap_2": _f(worst_case_fdr(8, 9, ALPHA, max_commits=2)),
        "one_panel_no_cap": _f(worst_case_fdr(8, 9, ALPHA)),
    }
    weights = {
        str(k): {
            "universal": _f(tree_weight_sum(harmonic_gamma, k, universal_tree_weight)),
            "cap_2": _f(tree_weight_sum(harmonic_gamma, k, capped_weight(2))),
            "sum_gamma": _f(sum(harmonic_gamma(t) for t in range(1, k + 1))),
        }
        for k in (6, 12, 24)
    }
    budget = budgeted_level(ALPHA, lambda j: Fraction(1, j * (j + 1)), harmonic_gamma)
    fresh = {}
    for n_f, k_f in ((10, 12), (10, 24), (14, 24)):
        plain = fresh_panel_attack_fdr(n_f, k_f, ALPHA)
        capped = fresh_panel_attack_fdr(n_f, k_f, ALPHA, budget)
        entry = {
            "plain_exceeds_alpha": plain > ALPHA,
            "plain_over_alpha": float(plain / ALPHA),
            "panel_budget_exceeds_alpha": capped > ALPHA,
            "panel_budget_over_alpha": float(capped / ALPHA),
        }
        if k_f == 12:
            entry["plain_retire_on_commit_fdr"] = _f(plain)
        fresh[f"n{n_f}_K{k_f}"] = entry
    small = (3, 4, Fraction(3, 4))
    fresh["bruteforce_agreement_n3_K4_alpha3/4"] = {
        "closed_form": _f(fresh_panel_attack_fdr(*small)),
        "enumeration_over_all_outcomes": _f(fresh_panel_bruteforce_fdr(*small)),
    }
    return {
        "alpha": _f(ALPHA),
        "gamma": "1/(t(t+1))",
        "single_panel_attack_n8_K7": {
            "dp_worst_case_fdr": _f(value),
            "replayed_fdr": _f(replay["fdr"]),
            "nodes": replay["nodes"],
            "null_nodes": replay["null_nodes"],
            "null_nodes_valid": replay["null_nodes_valid"],
            "exceeds_alpha": replay["fdr"] > ALPHA,
        },
        "single_panel_worst_case_n8_by_K": plain_table,
        "discount_alpha1/2_n6_K6": discount,
        "one_panel_n8_K9": retire,
        "tree_weight_sums": weights,
        "fresh_panels": fresh,
    }


def main():
    print(json.dumps(certificate(), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
