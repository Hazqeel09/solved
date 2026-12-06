"""Certificate for exact mixed-precision bit allocation (multiple-choice knapsack).

Prints JSON: exact values for the counterexamples (divisibility chain, non-convex layer,
non-contiguous bit sets, unbounded greedy ratio) and counts from a seeded random comparison with
the enumeration oracle (bounds, gap certificate, breakpoint exactness, DPs, sandwich).
"""

import json
import random
from fractions import Fraction as F

from solved.bit_allocation import (
    base_cost,
    brute_force,
    certify,
    chain_dp,
    chain_units,
    core_solve,
    dual_bound,
    greedy_prefix,
    greedy_skip,
    greedy_states,
    sandwich_dp,
)


def _s(x):
    return None if x is None else str(x)


def counterexamples():
    chain = [
        [(1, F(100)), (2, F(70)), (3, F(41)), (4, F(40))],
        [(2, F(100)), (4, F(50)), (6, F(25))],
    ]
    nonconvex = [[(2, F(100)), (3, F(90)), (4, F(60))]]
    noncontig = [[(2, F(11)), (3, F(1)), (4, F(0))], [(2, F(36)), (4, F(20)), (8, F(0))]]
    ratio = {}
    for m in (10, 100, 1000):
        inst = [[(1, F(2)), (2, F(1))], [(m, F(m)), (2 * m, F(1))]]
        ratio[str(m)] = {
            "opt": _s(brute_force(inst, 2 * m + 1)),
            "greedy_skip": _s(greedy_skip(inst, 2 * m + 1)),
        }
    return {
        "chain": {
            "budget": 6,
            "units": chain_units(chain),
            "opt": _s(brute_force(chain, 6)),
            "chain_dp": _s(chain_dp(chain, 6)),
            "greedy_prefix": _s(greedy_prefix(chain, 6)),
            "greedy_skip": _s(greedy_skip(chain, 6)),
            "dual_bound": _s(dual_bound(chain, 6)),
        },
        "nonconvex": {
            "budget": 3,
            "opt": _s(brute_force(nonconvex, 3)),
            "greedy_prefix": _s(greedy_prefix(nonconvex, 3)),
            "dual_bound": _s(dual_bound(nonconvex, 3)),
        },
        "noncontiguous": {
            "budget": 6,
            "opt": _s(brute_force(noncontig, 6)),
            "greedy_skip": _s(greedy_skip(noncontig, 6)),
            "dual_bound": _s(dual_bound(noncontig, 6)),
        },
        "unbounded_ratio": ratio,
    }


def random_instance(rng):
    inst = []
    for _ in range(rng.randint(1, 4)):
        k = rng.randint(0, 3)
        costs = sorted(rng.sample(range(1, 30), k + 1))
        d = sorted((F(rng.randint(0, 60), rng.choice([1, 2])) for _ in range(k + 1)), reverse=True)
        inst.append(list(zip(costs, d, strict=True)))
    return inst


def random_comparison(seed=1, trials=1500):
    rng = random.Random(seed)
    stats = dict.fromkeys(
        [
            "feasible",
            "infeasible",
            "certificate_sound",
            "certificate_exact",
            "prefix_optimal",
            "skip_optimal",
            "breakpoint_optimal",
            "sandwich_ok",
            "chain_instances",
            "chain_dp_ok",
            "core_solve_exact",
        ],
        0,
    )
    for _ in range(trials):
        inst = random_instance(rng)
        c0 = base_cost(inst)
        top = sum(max(c for c, _ in layer) for layer in inst)
        for b in (c0 - 1, c0, rng.randint(c0, top), top):
            opt = brute_force(inst, b)
            cert = certify(inst, b)
            if opt is None:
                assert cert is None
                stats["infeasible"] += 1
                continue
            stats["feasible"] += 1
            assert cert.lower <= opt <= cert.upper
            stats["certificate_sound"] += 1
            stats["certificate_exact"] += cert.exact
            stats["prefix_optimal"] += greedy_prefix(inst, b) == opt
            stats["skip_optimal"] += greedy_skip(inst, b) == opt
            if any(s.cost == b for s in greedy_states(inst)):
                assert greedy_prefix(inst, b) == opt
                stats["breakpoint_optimal"] += 1
            sol = core_solve(inst, b)
            assert sol.status == "optimal" and sol.upper == opt
            stats["core_solve_exact"] += 1
            lo, up = sandwich_dp(inst, b, 3)
            assert lo <= opt and (up is None or up >= opt)
            stats["sandwich_ok"] += 1
            if chain_units(inst) is not None:
                assert chain_dp(inst, b) == opt
                stats["chain_dp_ok"] += 1
        stats["chain_instances"] += chain_units(inst) is not None
    return {"seed": seed, "trials": trials, **stats}


def certificate():
    return {"counterexamples": counterexamples(), "random": random_comparison()}


def main():
    print(json.dumps(certificate(), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
