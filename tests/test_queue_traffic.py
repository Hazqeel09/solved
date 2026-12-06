"""Tests for solved.queue_traffic.

Oracles: an exact event sweep for Little's law on finite traces, exact Gaussian elimination of
the P-K mean-value equations, and a seeded Lindley simulation (non-certificate sanity check).
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction as F

from solved.queue_traffic import (
    kingman_gg1_wait,
    little_triplet,
    occupancy_integral,
    pollaczek_khinchine_wait,
    simulate_mg1_lindley,
    sped_up_wait,
    total_sojourn,
)


def random_trace(rng: random.Random, m: int, horizon: int):
    arrivals, departures = [], []
    for _ in range(m):
        a = F(rng.randint(0, horizon * 4), 4)
        d = min(F(horizon), a + F(rng.randint(0, horizon * 2), 4))
        arrivals.append(a)
        departures.append(max(a, d))
    return arrivals, departures


def solve_mean_value(lam: F, es: F, cs2: F) -> F:
    """Exact solution of Lq = lam*Wq, Wq = Lq*es + lam*E[S^2]/2 by 2x2 elimination."""
    es2 = es * es * (1 + cs2)
    # unknowns (Lq, Wq):  Lq - lam*Wq = 0 ;  -es*Lq + Wq = lam*es2/2
    a11, a12, b1 = F(1), -lam, F(0)
    a21, a22, b2 = -es, F(1), lam * es2 / 2
    det = a11 * a22 - a12 * a21
    return (a11 * b2 - a21 * b1) / det


class LittleLaw(unittest.TestCase):
    def test_sweep_equals_total_sojourn_random_traces(self):
        rng = random.Random(2024)
        for _ in range(200):
            m = rng.randint(1, 12)
            arr, dep = random_trace(rng, m, 6)
            self.assertEqual(occupancy_integral(arr, dep, F(6)), total_sojourn(arr, dep))

    def test_L_equals_lambda_W(self):
        rng = random.Random(1)
        for _ in range(50):
            arr, dep = random_trace(rng, rng.randint(1, 10), 5)
            L, lam, W = little_triplet(arr, dep, F(5))
            self.assertEqual(L, lam * W)

    def test_known_trace(self):
        # one customer in [1,3), one in [2,4): N = 1 on [1,2), 2 on [2,3), 1 on [3,4)
        arr, dep = [F(1), F(2)], [F(3), F(4)]
        self.assertEqual(occupancy_integral(arr, dep, F(5)), F(4))
        L, lam, W = little_triplet(arr, dep, F(5))
        self.assertEqual((L, lam, W), (F(4, 5), F(2, 5), F(2)))

    def test_degenerate_and_invalid(self):
        self.assertEqual(occupancy_integral([], [], F(3)), 0)
        self.assertEqual(occupancy_integral([F(1)], [F(1)], F(2)), 0)  # zero sojourn
        with self.assertRaises(ValueError):
            occupancy_integral([F(1)], [F(0)], F(2))  # departs before arrival
        with self.assertRaises(ValueError):
            occupancy_integral([F(1)], [F(3)], F(2))  # still in system at the horizon
        with self.assertRaises(ValueError):
            occupancy_integral([F(-1)], [F(1)], F(2))
        with self.assertRaises(ValueError):
            occupancy_integral([F(1)], [], F(2))
        with self.assertRaises(ValueError):
            little_triplet([], [], F(2))
        with self.assertRaises(ValueError):
            little_triplet([F(0)], [F(0)], F(0))

    def test_identity_fails_if_customer_still_present_at_horizon(self):
        # the hypothesis d_i <= T matters: truncating a customer breaks area == sum of sojourns
        arr, dep = [F(1)], [F(5)]
        truncated = occupancy_integral(arr, [F(3)], F(3))
        self.assertNotEqual(truncated, total_sojourn(arr, dep))

    def test_simulated_trace_satisfies_little_exactly(self):
        _, arr, dep = simulate_mg1_lindley(0.5, lambda r: r.expovariate(1.0), 60, seed=3)
        T = max(F(x) for x in dep)
        A = [F(a) for a in arr]
        D = [F(d) for d in dep]
        L, lam, W = little_triplet(A, D, T)
        self.assertEqual(L, lam * W)


class PollaczekKhinchine(unittest.TestCase):
    def test_formula_equals_mean_value_solution(self):
        rng = random.Random(8)
        for _ in range(100):
            es = F(rng.randint(1, 9), rng.randint(1, 5))
            rho = F(rng.randint(1, 19), 20)
            lam = rho / es
            cs2 = F(rng.randint(0, 12), rng.randint(1, 4))
            self.assertEqual(solve_mean_value(lam, es, cs2), pollaczek_khinchine_wait(rho, es, cs2))

    def test_md1_half_of_mm1_exact_and_monotone(self):
        for rho in (F(1, 10), F(1, 2), F(9, 10)):
            md1 = pollaczek_khinchine_wait(rho, F(2), F(0))
            mm1 = pollaczek_khinchine_wait(rho, F(2), F(1))
            self.assertEqual(2 * md1, mm1)
            self.assertEqual(mm1, rho * 2 / (1 - rho))  # M/M/1: rho/(mu(1-rho)), mu = 1/2
            self.assertLess(pollaczek_khinchine_wait(rho, F(2), F(1, 2)), mm1)

    def test_heavy_traffic_lower_bound_and_blowup(self):
        es, cs2 = F(3), F(2)
        prev = F(0)
        for k in range(1, 12):
            eps = F(1, 2**k)
            rho = 1 - eps
            w = pollaczek_khinchine_wait(rho, es, cs2)
            self.assertGreaterEqual(w, rho * es * (1 + cs2) / (2 * eps))
            self.assertGreater(w, prev)
            prev = w

    def test_speedup_divides_by_k_exactly(self):
        for k in (F(2), F(3, 2), F(10)):
            base = pollaczek_khinchine_wait(F(3, 5), F(4), F(1))
            self.assertEqual(sped_up_wait(F(3, 5), F(4), F(1), k), base / k)
        with self.assertRaises(ValueError):
            sped_up_wait(F(1, 2), F(1), F(1), F(0))

    def test_validation(self):
        for args in [
            (F(1), F(1), F(0)),
            (F(0), F(1), F(0)),
            (F(1, 2), F(0), F(0)),
            (F(1, 2), F(1), F(-1)),
        ]:
            with self.assertRaises(ValueError):
                pollaczek_khinchine_wait(*args)

    def test_simulation_sanity_non_certificate(self):
        """NON-CERTIFICATE: seeded Lindley simulation within 8% of the P-K mean (rho = 1/2)."""
        n = 150_000
        mm1, _, _ = simulate_mg1_lindley(0.5, lambda r: r.expovariate(1.0), n, seed=11)
        md1, _, _ = simulate_mg1_lindley(0.5, lambda r: 1.0, n, seed=12)
        self.assertAlmostEqual(
            mm1, float(pollaczek_khinchine_wait(F(1, 2), F(1), F(1))), delta=0.08
        )
        self.assertAlmostEqual(
            md1, float(pollaczek_khinchine_wait(F(1, 2), F(1), F(0))), delta=0.06
        )
        with self.assertRaises(ValueError):
            simulate_mg1_lindley(0.0, lambda r: 1.0, 5, 0)


class KingmanApproximation(unittest.TestCase):
    def test_monotone_in_variability_and_utilisation(self):
        base = kingman_gg1_wait(F(1, 2), F(1), F(1), F(1))
        self.assertLess(base, kingman_gg1_wait(F(1, 2), F(2), F(1), F(1)))
        self.assertLess(base, kingman_gg1_wait(F(3, 4), F(1), F(1), F(1)))

    def test_reduces_to_pk_when_arrivals_are_poisson(self):
        # for ca^2 = 1 (Poisson) Kingman's formula coincides with P-K
        for rho in (F(1, 4), F(2, 3)):
            for cs2 in (F(0), F(1), F(5, 2)):
                self.assertEqual(
                    kingman_gg1_wait(rho, F(1), cs2, F(7, 3)),
                    pollaczek_khinchine_wait(rho, F(7, 3), cs2),
                )

    def test_validation(self):
        with self.assertRaises(ValueError):
            kingman_gg1_wait(F(1), F(1), F(1), F(1))
        with self.assertRaises(ValueError):
            kingman_gg1_wait(F(1, 2), F(-1), F(1), F(1))


if __name__ == "__main__":
    unittest.main()
