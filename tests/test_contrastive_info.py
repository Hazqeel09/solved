"""Tests for solved.contrastive_info.

The InfoNCE bound ``log K - L <= I(X;Y)`` is checked against a brute-force enumeration of every
candidate tuple, with exact sampling probabilities and interval-arithmetic logarithms.
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction
from itertools import product

from mpmath import iv

from solved.contrastive_info import (
    alignment_identity,
    check_joint,
    ewc_objective,
    ewc_quadratic_minimizer,
    infonce_loss,
    infonce_loss_exact,
    kv_cache_logit_drift_bound,
    kv_drift_squares,
    mutual_information,
    optimal_critic,
    sink_mass_floor,
    slot_probability,
)

F = Fraction


def rand_joint(rng: random.Random, nx: int, ny: int) -> list[list[Fraction]]:
    while True:
        w = [[rng.randint(0, 6) for _ in range(ny)] for _ in range(nx)]
        t = sum(map(sum, w))
        j = [[F(v, t) for v in r] for r in w] if t else None
        if j and all(sum(r) > 0 for r in j) and all(sum(c) > 0 for c in zip(*j)):
            return j


class InfoNCEBoundTests(unittest.TestCase):
    def test_slot_probabilities_form_distributions(self) -> None:
        rng = random.Random(1)
        joint = rand_joint(rng, 2, 3)
        for k_count in (1, 2, 3):
            for k in range(k_count):
                total = sum(
                    slot_probability(joint, k, x, ys)
                    for x in range(2)
                    for ys in product(range(3), repeat=k_count)
                )
                self.assertEqual(total, 1)

    def test_bound_for_random_laws_and_critics(self) -> None:
        rng = random.Random(2018)
        for _ in range(40):
            nx, ny = rng.randint(1, 3), rng.randint(1, 3)
            joint = rand_joint(rng, nx, ny)
            info = mutual_information(joint)
            for k_count in (1, 2, 3):
                critic = [
                    [F(rng.randint(-8, 8), rng.randint(1, 4)) for _ in range(ny)] for _ in range(nx)
                ]
                loss = infonce_loss_exact(joint, critic, k_count)
                self.assertGreaterEqual(loss.b, 0)  # loss is nonnegative
                self.assertLessEqual((iv.log(iv.mpf(k_count)) - loss).a, info.b)  # the bound

    def test_bound_for_density_ratio_critic(self) -> None:
        rng = random.Random(7)
        for _ in range(25):
            nx, ny = rng.randint(2, 3), rng.randint(2, 3)
            joint = rand_joint(rng, nx, ny)
            critic = optimal_critic(joint)
            info = mutual_information(joint)
            for k_count in (1, 2, 3, 4):
                loss = infonce_loss_exact(joint, critic, k_count)
                value = iv.log(iv.mpf(k_count)) - loss
                self.assertLessEqual(value.a, info.b)
                # the density-ratio critic is at least as good as the constant critic
                self.assertGreaterEqual(value.b, -1e-12)

    def test_constant_critic_loss_is_log_k(self) -> None:
        joint = [[F(1, 4), F(1, 4)], [F(1, 6), F(1, 3)]]
        for k_count in (1, 2, 3):
            loss = infonce_loss_exact(joint, [[F(5, 3)] * 2] * 2, k_count)
            ref = iv.log(iv.mpf(k_count))
            self.assertLessEqual(abs(float(loss.mid - ref.mid)), 1e-12)

    def test_independent_variables_give_no_information(self) -> None:
        joint = [[F(1, 6), F(1, 6), F(1, 6)], [F(1, 6), F(1, 6), F(1, 6)]]
        self.assertLess(abs(float(mutual_information(joint).mid)), 1e-12)
        rng = random.Random(3)
        for k_count in (2, 3):
            critic = [[F(rng.randint(-5, 5), 2) for _ in range(3)] for _ in range(2)]
            loss = infonce_loss_exact(joint, critic, k_count)
            # bound with I = 0 says L >= log K
            self.assertGreaterEqual(loss.b, math.log(k_count) - 1e-12)

    def test_deterministic_pairing_k_two_hand_computed(self) -> None:
        # X = Y uniform on 2 symbols, so I = ln 2.  With K = 2 and a near-perfect critic, the single
        # negative equals the positive with probability 1/2 (tie, softmax 1/2, loss ln 2) and
        # differs otherwise (loss ~ 0): L = (1/2) ln 2, hence log K - L = (1/2) ln 2 < I.
        joint = [[F(1, 2), F(0)], [F(0), F(1, 2)]]
        info = mutual_information(joint)
        self.assertLess(abs(float(info.mid) - math.log(2)), 1e-12)
        critic = [[iv.mpf(40), iv.mpf(-40)], [iv.mpf(-40), iv.mpf(40)]]
        loss = infonce_loss_exact(joint, critic, 2)
        value = float((iv.log(iv.mpf(2)) - loss).mid)
        self.assertAlmostEqual(value, math.log(2) / 2, places=12)
        self.assertLess(value, float(info.mid))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            check_joint([[F(1, 2), F(1, 3)]])
        with self.assertRaises(ValueError):
            check_joint([[F(1, 2), F(1, 2)], [F(0), F(0)]])  # zero marginal
        with self.assertRaises(ValueError):
            infonce_loss_exact([[F(1)]], [[F(0)]], 0)
        with self.assertRaises(ValueError):
            infonce_loss_exact([[F(1, 2), F(1, 2)]], [[F(0)]], 1)


class ElementaryIdentityTests(unittest.TestCase):
    def test_per_sample_loss(self) -> None:
        loss_tie, log_k = infonce_loss([2.0, 2.0, 2.0, 2.0], 0)
        self.assertAlmostEqual(loss_tie, log_k, places=12)  # sanity (float)
        loss_good, _ = infonce_loss([5.0, 1.0, 0.5, -1.0], 0)
        self.assertGreaterEqual(loss_good, 0.0)
        with self.assertRaises(ValueError):
            infonce_loss([], 0)
        with self.assertRaises(ValueError):
            infonce_loss([1.0], 1)

    def test_ewc_minimizer_against_brute_force(self) -> None:
        th_star, j_min = ewc_quadratic_minimizer(F(3), F(1), F(0), F(4))
        self.assertEqual((th_star, j_min), (F(3), F(6)))
        rng = random.Random(4)
        for _ in range(100):
            h2, f = F(rng.randint(1, 9), rng.randint(1, 4)), F(rng.randint(1, 9), rng.randint(1, 4))
            th1, th2 = F(rng.randint(-9, 9), 3), F(rng.randint(-9, 9), 3)
            star, jmin = ewc_quadratic_minimizer(h2, f, th1, th2)
            self.assertEqual(ewc_objective(h2, f, th1, th2, star), jmin)
            # stationarity and strict minimality against a rational grid
            self.assertEqual(h2 * (star - th2) + f * (star - th1), 0)
            for d in (F(1, 7), F(-1, 5), F(2, 3), F(-3)):
                self.assertGreater(ewc_objective(h2, f, th1, th2, star + d), jmin)
            # identity J = Jmin + (h2+F)/2 (t-t*)^2
            t = F(rng.randint(-9, 9), 2)
            self.assertEqual(
                ewc_objective(h2, f, th1, th2, t), jmin + (h2 + f) / 2 * (t - star) ** 2
            )
            self.assertEqual(jmin == 0, th1 == th2)

    def test_ewc_validation(self) -> None:
        with self.assertRaises(ValueError):
            ewc_quadratic_minimizer(F(0), F(1), F(0), F(1))

    def test_alignment_identity_exact(self) -> None:
        pts = [
            ([F(1), F(0)], [F(0), F(1)]),
            ([F(3, 5), F(4, 5)], [F(-4, 5), F(3, 5)]),
            ([F(1), F(0)], [F(1), F(0)]),
            ([F(1), F(0)], [F(-1), F(0)]),
        ]
        for u, v in pts:
            lhs, rhs = alignment_identity(u, v, F(1, 2))
            self.assertEqual(lhs, rhs)
        with self.assertRaises(ValueError):
            alignment_identity([F(1), F(1)], [F(1), F(0)], F(1))
        with self.assertRaises(ValueError):
            alignment_identity([F(1)], [F(1)], F(0))

    def test_kv_drift_cauchy_schwarz(self) -> None:
        rng = random.Random(6)
        for _ in range(100):
            d = rng.randint(1, 8)
            q = [F(rng.randint(-5, 5), 2) for _ in range(d)]
            k = [F(rng.randint(-5, 5), 2) for _ in range(d)]
            kh = [F(rng.randint(-5, 5), 2) for _ in range(d)]
            lhs, rhs = kv_drift_squares(q, k, kh, d)
            self.assertLessEqual(lhs, rhs)
        # equality when q is parallel to the error
        lhs, rhs = kv_drift_squares([F(1), F(2)], [F(2), F(4)], [F(0), F(0)], 4)
        self.assertEqual(lhs, rhs)
        self.assertAlmostEqual(kv_cache_logit_drift_bound(2.0, 0.5, 64), 0.125, places=12)
        with self.assertRaises(ValueError):
            kv_cache_logit_drift_bound(-1.0, 0.1, 16)
        with self.assertRaises(ValueError):
            kv_drift_squares([F(1)], [F(1), F(2)], [F(0)], 1)

    def test_sink_floor_arithmetic(self) -> None:
        w = [F(1, 2), F(1, 4), F(1, 4)]
        self.assertEqual(sink_mass_floor(w, 0), F(1, 2))
        self.assertEqual(sink_mass_floor([F(1)], 0), F(1))
        rng = random.Random(1)
        for _ in range(50):
            n = rng.randint(1, 6)
            raw = [rng.randint(0, 5) for _ in range(n)]
            if sum(raw) == 0:
                raw[0] = 1
            weights = [F(r, sum(raw)) for r in raw]
            s = rng.randrange(n)
            self.assertEqual(sink_mass_floor(weights, s), weights[s])
        with self.assertRaises(ValueError):
            sink_mass_floor([F(1, 2)], 0)
        with self.assertRaises(ValueError):
            sink_mass_floor([F(1)], 2)


if __name__ == "__main__":
    unittest.main()
