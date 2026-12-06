"""Tests for perch-and-ambush energy reduction, Erlang-B blocking, and Peclet flux bounds."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.perch_queue import (
    alternating_zero_downtime_rate,
    erlang_b,
    erlang_b_blocking,
    erlang_b_recursive,
    peclet_flux_gain,
    perch_power_ratio,
    sortie_capacity,
)


class PerchQueueTests(unittest.TestCase):
    def test_perch_power_reduction_and_sortie_capacity(self) -> None:
        # 0.5% active duty cycle with zero standby -> 200x power reduction
        self.assertEqual(
            perch_power_ratio(Fraction(1, 200), Fraction(20), Fraction(0)), Fraction(1, 200)
        )
        ratio = perch_power_ratio(Fraction(1, 100), Fraction(20), Fraction(1, 5))
        self.assertLess(ratio, Fraction(1))

        cap = sortie_capacity(
            battery_energy=Fraction(3600),
            reserve_frac=Fraction(1, 5),
            p_fly=Fraction(12),
            sortie_time=Fraction(4),
        )
        self.assertEqual(cap, Fraction(60))

    def test_two_vs_one_server_and_alternating_rate(self) -> None:
        for a in (Fraction(1, 100), Fraction(1, 10), Fraction(1, 2), Fraction(2)):
            b1 = erlang_b_blocking(1, a)
            b2 = erlang_b_blocking(2, a)
            self.assertGreater(b2, 0)
            self.assertLess(b2, b1)
            self.assertLess(b1, 1)

        # Zero-downtime rate equals P_chg / E_s when E = N * E_s
        e_s = Fraction(48)
        n = Fraction(50)
        p_chg = Fraction(4)
        self.assertEqual(alternating_zero_downtime_rate(n * e_s, n, p_chg), p_chg / e_s)

    def test_peclet_flux_sandwich(self) -> None:
        # Floating-point sanity check only (non-certificate); the proof is in Lean.
        for pe in (0.01, 0.2, 1.0, 3.0, 10.0):
            g = peclet_flux_gain(pe)
            self.assertGreater(g, 1.0)
            self.assertGreater(g, pe)
            self.assertLess(g, 1.0 + pe)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            erlang_b_blocking(3, Fraction(1, 2))
        with self.assertRaises(ValueError):
            peclet_flux_gain(0.0)
        with self.assertRaises(ValueError):
            perch_power_ratio(Fraction(1, 2), Fraction(10), Fraction(10))


def _balance_blocking(n: int, a: Fraction) -> Fraction:
    """Independent oracle: solve the M/M/n/n global balance equations by exact Gauss elimination.

    States 0..n; arrival rate a, service rate 1 per busy server. Returns pi_n.
    """
    size = n + 1
    # Unknown pi_0..pi_n; equations: balance for states 0..n-1 plus normalization (replaces last).
    rows = []
    for s in range(size - 1):
        row = [Fraction(0)] * (size + 1)
        row[s] -= a + s  # outflow (arrival a to s+1, service s to s-1)
        if s > 0:
            row[s - 1] += a
        row[s + 1] += s + 1
        rows.append(row)
    rows.append([Fraction(1)] * size + [Fraction(1)])
    for c in range(size):
        piv = next(r for r in range(c, size) if rows[r][c] != 0)
        rows[c], rows[piv] = rows[piv], rows[c]
        pv = rows[c][c]
        rows[c] = [x / pv for x in rows[c]]
        for r in range(size):
            if r != c and rows[r][c] != 0:
                f = rows[r][c]
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[c])]
    return rows[n][size]


def _simulate_loss(n: int, a: float, calls: int, seed: int) -> float:
    """Discrete-event M/M/n/n simulation (NOT a certificate; statistical sanity check only)."""
    rng = random.Random(seed)
    t = 0.0
    busy: list[float] = []
    blocked = 0
    for _ in range(calls):
        t += rng.expovariate(a)
        busy = [d for d in busy if d > t]
        if len(busy) >= n:
            blocked += 1
        else:
            busy.append(t + rng.expovariate(1.0))
    return blocked / calls


class ErlangBTests(unittest.TestCase):
    def test_definition_matches_recursion_and_closed_forms(self) -> None:
        for a in (Fraction(1, 10), Fraction(1), Fraction(7, 2), Fraction(20)):
            self.assertEqual(erlang_b(0, a), 1)
            self.assertEqual(erlang_b(1, a), a / (1 + a))
            self.assertEqual(erlang_b(2, a), (a * a / 2) / (1 + a + a * a / 2))
            for n in range(0, 25):
                self.assertEqual(erlang_b(n, a), erlang_b_recursive(n, a))

    def test_known_table_values_independent_of_code(self) -> None:
        # Classical Erlang-B table: B(10 servers, 5 erlangs) is about 0.01838.
        self.assertAlmostEqual(float(erlang_b(10, Fraction(5))), 0.018385, places=5)
        self.assertAlmostEqual(float(erlang_b(5, Fraction(5))), 0.28487, places=4)

    def test_balance_equation_oracle(self) -> None:
        for n in range(0, 9):
            for a in (Fraction(1, 3), Fraction(2), Fraction(9)):
                self.assertEqual(_balance_blocking(n, a), erlang_b(n, a))

    def test_monotone_in_servers_and_load(self) -> None:
        loads = [Fraction(k, 4) for k in range(1, 81)]
        for a in loads:
            prev = erlang_b(0, a)
            for n in range(1, 30):
                cur = erlang_b(n, a)
                self.assertLess(cur, prev)
                self.assertGreater(cur, 0)
                prev = cur
        for n in range(1, 20):
            for a, b in zip(loads, loads[1:]):
                self.assertLess(erlang_b(n, a), erlang_b(n, b))

    def test_load_monotonicity_fails_for_zero_servers(self) -> None:
        # n = 0 is the boundary: B(0, a) = 1 for every load, so strictness needs n >= 1.
        self.assertEqual(erlang_b(0, Fraction(1)), erlang_b(0, Fraction(2)))

    def test_random_property(self) -> None:
        rng = random.Random(2026)
        for _ in range(200):
            n = rng.randint(1, 40)
            a = Fraction(rng.randint(1, 400), rng.randint(1, 40))
            b = erlang_b(n, a)
            self.assertEqual(b, a * erlang_b(n - 1, a) / (n + a * erlang_b(n - 1, a)))
            self.assertTrue(0 < b < 1)

    def test_simulation_non_certificate(self) -> None:
        # Statistical sanity only: simulated blocking within 0.02 of the exact value.
        for n, a in ((1, 1.0), (3, 2.0), (5, 5.0)):
            exact = float(erlang_b(n, Fraction(a)))
            sim = _simulate_loss(n, a, 40000, seed=7 + n)
            self.assertLess(abs(sim - exact), 0.02)

    def test_validation(self) -> None:
        for bad_n in (-1, 1.5, True):
            with self.assertRaises(ValueError):
                erlang_b(bad_n, Fraction(1))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            erlang_b(3, Fraction(0))
        with self.assertRaises(ValueError):
            erlang_b_recursive(-2, Fraction(1))
        with self.assertRaises(ValueError):
            erlang_b_blocking(3, Fraction(1))


if __name__ == "__main__":
    unittest.main()
