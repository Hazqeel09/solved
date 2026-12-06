"""Edge-case and exact-oracle tests for online e-LOND FDR control.

Oracle: exact enumeration of the whole finite probability space for the e-LOND FDR.
All arithmetic uses `fractions.Fraction`.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.online_elond import (
    elond_fdp_exact,
    elond_fdr_certificate_exact,
    elond_pathwise_bound_exact,
    elond_trajectory_exact,
)

F = Fraction


def _random_space(rng: random.Random, t_len: int, n_omega: int, nulls: set[int]):
    """Random finite space; null e-values rescaled to have mean at most 1 (exactly)."""
    weights = [rng.randint(1, 6) for _ in range(n_omega)]
    tot = sum(weights)
    probs = [F(w, tot) for w in weights]
    e_mat = []
    for t in range(t_len):
        row = [F(rng.randint(0, 40), rng.randint(1, 4)) for _ in range(n_omega)]
        if t in nulls:
            mean = sum(p * e for p, e in zip(probs, row))
            if mean > 1:
                row = [e / mean for e in row]
        e_mat.append(row)
    cuts = sorted(rng.sample(range(1, 20), t_len - 1)) if t_len > 1 else []
    parts = [b - a for a, b in zip([0, *cuts], [*cuts, 20])]
    gammas = [F(x, 20) for x in parts]  # sums to exactly 1
    return probs, e_mat, gammas


class OnlineELondTests(unittest.TestCase):
    def test_elond_arbitrary_dependence_fdr_and_bonferroni_dominance(self) -> None:
        # Horizon T=3: t=0 non-null (always E=20), t=1,2 dependent nulls (E[E_t]=1)
        probs = [F(1, 4)] * 4
        gammas = [F(1, 2), F(1, 4), F(1, 4)]
        alpha = F(1, 2)
        e_mat = [
            [20, 20, 20, 20],  # t=0 non-null, always rejected => R_prev jumps to 1
            [4, 0, 0, 0],  # t=1 null: Bonferroni needs 1/(0.5*0.25)=8, e-LOND needs 4
            [4, 0, 0, 0],  # t=2 null: perfectly correlated with t=1
        ]
        cert = elond_fdr_certificate_exact(probs, e_mat, gammas, [1, 2], alpha)
        self.assertEqual(cert.null_discount_ceiling, F(1, 4))
        self.assertLessEqual(cert.exact_fdr, cert.null_discount_ceiling)
        self.assertLessEqual(cert.exact_fdr, alpha)
        traj0 = elond_trajectory_exact([20, 4, 4], gammas, alpha)
        self.assertEqual(traj0, [True, True, True])
        # Online Bonferroni (reject iff alpha*gamma_t*E_t >= 1, ignoring R_prev) would NOT
        # reject at t=1 with E=4: 1/2 * 1/4 * 4 = 1/2 < 1, while e-LOND does (factor R_prev+1 = 2).
        self.assertLess(alpha * gammas[1] * 4, 1)
        self.assertGreaterEqual(alpha * gammas[1] * 2 * 4, 1)

    def test_elond_fdr_is_tight_at_horizon_one(self) -> None:
        # T=1, single null, gamma=1: E = 1/alpha w.p. alpha, else 0.  FDR = alpha exactly.
        for alpha in (F(1, 20), F(1, 10), F(1, 3), F(1)):
            probs = [alpha, 1 - alpha] if alpha < 1 else [F(1)]
            row = [1 / alpha, F(0)] if alpha < 1 else [F(1)]
            cert = elond_fdr_certificate_exact(probs, [row], [F(1)], [0], alpha)
            self.assertEqual(cert.exact_fdr, alpha)
            self.assertEqual(cert.null_discount_ceiling, alpha)

    def test_pathwise_inequality_and_fdr_bound_by_exact_enumeration(self) -> None:
        rng = random.Random(20261206)
        for _ in range(120):
            t_len = rng.randint(1, 6)
            n_omega = rng.randint(1, 6)
            nulls = {t for t in range(t_len) if rng.random() < 0.6}
            probs, e_mat, gammas = _random_space(rng, t_len, n_omega, nulls)
            alpha = F(rng.randint(1, 5), 10)
            cert = elond_fdr_certificate_exact(probs, e_mat, gammas, sorted(nulls), alpha)
            self.assertLessEqual(cert.exact_fdr, cert.null_discount_ceiling)
            self.assertLessEqual(cert.null_discount_ceiling, alpha)
            # pathwise: FDP <= alpha * sum_{t in H0} gamma_t E_t on EVERY outcome
            for w in range(n_omega):
                stream = [e_mat[t][w] for t in range(t_len)]
                fdp, bound = elond_pathwise_bound_exact(stream, gammas, alpha, sorted(nulls))
                self.assertLessEqual(fdp, bound)

    def test_adversarial_dependent_nulls_do_not_break_fdr(self) -> None:
        # All nulls perfectly comonotone, mean exactly 1: E_t = 4 w.p. 1/4 else 0, gammas 1/T.
        t_len = 4
        probs = [F(1, 4)] * 4
        gammas = [F(1, 4)] * t_len
        e_mat = [[F(4), F(0), F(0), F(0)] for _ in range(t_len)]
        alpha = F(1, 2)
        cert = elond_fdr_certificate_exact(probs, e_mat, gammas, list(range(t_len)), alpha)
        self.assertLessEqual(cert.exact_fdr, alpha * sum(gammas))

    def test_fdp_edge_cases_and_validation(self) -> None:
        self.assertEqual(elond_fdp_exact([False, False], [0, 1]), 0)
        self.assertEqual(elond_fdp_exact([True, True, False], [0]), F(1, 2))
        self.assertEqual(elond_fdp_exact([True], []), 0)
        with self.assertRaises(ValueError):
            elond_fdp_exact([True], [3])
        with self.assertRaises(ValueError):
            elond_fdr_certificate_exact([F(1)], [[F(1)]], [F(1)], [1], F(1, 2))
        with self.assertRaises(ValueError):
            # null e-value mean 2 > 1 is rejected as a precondition violation
            elond_fdr_certificate_exact([F(1)], [[F(2)]], [F(1)], [0], F(1, 2))
        with self.assertRaises(ValueError):
            elond_trajectory_exact([1], [F(1)], F(0))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            elond_trajectory_exact([1, 1], [F(2, 3), F(2, 3)], F(1, 2))


if __name__ == "__main__":
    unittest.main()
