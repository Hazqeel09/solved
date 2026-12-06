"""Certificate for certified approximate leave-one-out (ALO) on fixed multinomial instances.

For each instance the full fit is computed in 40-digit mpmath arithmetic and rounded to float64
(an inexact fit), `solved.certified_alo.certify` produces interval-arithmetic bounds, and every
bound is compared with the exact leave-one-out refit computed independently by Newton's method in
40-digit arithmetic. Prints JSON: counts, the number of violations (must be 0) and the ratio of
bound to true error for the ALO-1 logits.
"""

import json
import statistics

from mpmath import mp, mpf

from solved.certified_alo import certify, exact_loo_logits, fit_map

INSTANCES = [
    {
        "name": "k2-zero-sum",
        "n": 8,
        "p": 3,
        "k": 2,
        "lam": "0.5",
        "intercept": "zero_sum",
        "seed": 3,
    },
    {"name": "k3-penalised", "n": 9, "p": 3, "k": 3, "lam": "1", "intercept": "none", "seed": 5},
    {
        "name": "k4-zero-sum",
        "n": 10,
        "p": 2,
        "k": 4,
        "lam": "2",
        "intercept": "zero_sum",
        "seed": 7,
    },
    {"name": "k3-wide", "n": 5, "p": 7, "k": 3, "lam": "1", "intercept": "zero_sum", "seed": 11},
]
DPS = 40


def make_data(spec):
    """Deterministic data from a linear congruential generator (no library randomness)."""
    state = spec["seed"]

    def draw():
        nonlocal state
        state = (state * 1103515245 + 12345) % 2**31
        return state

    x = [[mpf(draw() % 21 - 10) / 6 for _ in range(spec["p"])] for _ in range(spec["n"])]
    if spec["intercept"] == "none":
        for row in x:
            row[-1] = mpf(1)
    y = [draw() % spec["k"] for _ in range(spec["n"])]
    for c in range(spec["k"]):
        y[c] = c
    return x, y


def run_instance(spec):
    x, y = make_data(spec)
    k, lam, intercept = spec["k"], spec["lam"], spec["intercept"]
    with mp.workdps(DPS):
        phi, ok = fit_map(x, y, k, lam, intercept, tol=mpf(10) ** -30)
        assert ok
        phi_hat = [float(v) for v in phi]
        results = certify(x, y, k, lam, phi_hat, intercept, dps=DPS)
        violations = 0
        ratios = []
        certified = 0
        for r in results:
            if not r["certified"]:
                continue
            certified += 1
            z, loss, ok_loo = exact_loo_logits(
                x, y, k, lam, intercept, r["i"], phi0=phi, tol=mpf(10) ** -30
            )
            assert ok_loo
            err1 = mp.sqrt(sum((z[c] - mpf(r["alo_logits"][c])) ** 2 for c in range(k)))
            err2 = mp.sqrt(sum((z[c] - mpf(r["alo2_logits"][c])) ** 2 for c in range(k)))
            loss1 = abs(loss - mpf(r["alo_loss"]))
            loss2 = abs(loss - mpf(r["alo2_loss"]))
            good = (
                err1 <= r["logit_bound"]
                and err2 <= r["logit_bound2"]
                and loss1 <= r["loss_bound"]
                and loss2 <= r["loss_bound2"]
            )
            violations += 0 if good else 1
            ratios.append(float(r["logit_bound"] / err1))
    return {
        "name": spec["name"],
        "samples": spec["n"],
        "certified": certified,
        "violations": violations,
        "logit_bound_over_error_min": f"{min(ratios):.3e}",
        "logit_bound_over_error_median": f"{statistics.median(ratios):.3e}",
        "logit_bound_over_error_max": f"{max(ratios):.3e}",
        "max_logit_bound": f"{max(r['logit_bound'] for r in results if r['certified']):.3e}",
    }


def main():
    print(json.dumps([run_instance(spec) for spec in INSTANCES], indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
