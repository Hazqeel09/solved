"""Tests for solved.nash_minimax with independent oracles (support enumeration, fine grids)."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction as F

from solved.nash_minimax import (
    exploitability,
    payoff,
    replicator_kl_derivative,
    rps_payoff,
    saddle_value,
    solve_zero_sum_by_support_enumeration,
    two_by_two_saddle,
    weak_minimax_gap,
)

THIRD = F(1, 3)
RPS = [[F(0), F(-1), F(1)], [F(1), F(0), F(-1)], [F(-1), F(1), F(0)]]
# Skew-symmetric biased RPS with interior equilibrium proportional to (3, 1, 2).
BIASED = [[F(0), F(-2), F(1)], [F(2), F(0), F(-3)], [F(-1), F(3), F(0)]]
BIASED_EQ = [F(3, 6), F(1, 6), F(2, 6)]


def _rand_interior(rng: random.Random, size: int) -> list[F]:
    w = [rng.randint(1, 9) for _ in range(size)]
    s = sum(w)
    return [F(v, s) for v in w]


def _simplex_grid(size: int, denom: int):
    """All probability vectors with entries multiples of 1/denom."""
    if size == 1:
        yield [F(1)]
        return

    def rec(left: int, slots: int):
        if slots == 1:
            yield [F(left, denom)]
            return
        for k in range(left + 1):
            for rest in rec(left - k, slots - 1):
                yield [F(k, denom)] + rest

    yield from rec(denom, size)


class RpsAndTwoByTwoTests(unittest.TestCase):
    def test_rps_uniform_guarantee_and_pure_counters(self) -> None:
        unif = (THIRD, THIRD, THIRD)
        rng = random.Random(1)
        for _ in range(50):
            q = tuple(_rand_interior(rng, 3))
            self.assertEqual(rps_payoff(unif, q), 0)
        for opp in ((F(1), F(0), F(0)), (F(0), F(0), F(1))):
            self.assertEqual(rps_payoff(unif, opp), 0)
        self.assertEqual(rps_payoff((F(1), F(0), F(0)), (F(0), F(1), F(0))), -1)
        self.assertEqual(rps_payoff((F(0), F(1), F(0)), (F(0), F(0), F(1))), -1)
        self.assertEqual(rps_payoff((F(0), F(0), F(1)), (F(1), F(0), F(0))), -1)

    def test_rps_formula_matches_matrix_payoff(self) -> None:
        rng = random.Random(2)
        for _ in range(30):
            p, q = _rand_interior(rng, 3), _rand_interior(rng, 3)
            self.assertEqual(rps_payoff(tuple(p), tuple(q)), payoff(RPS, p, q))

    def test_two_by_two_saddle_against_enumeration_oracle(self) -> None:
        rng = random.Random(3)
        for _ in range(40):
            a, b, c, d = (F(rng.randint(1, 9)) for _ in range(4))
            p_s, q_s, v_s = two_by_two_saddle(a, b, c, d)
            self.assertTrue(0 < p_s < 1 and 0 < q_s < 1)
            mat = [[a, -b], [-c, d]]
            self.assertEqual(saddle_value(mat, [p_s, 1 - p_s], [q_s, 1 - q_s]), v_s)
            x, y, v = solve_zero_sum_by_support_enumeration(mat)
            self.assertEqual(v, v_s)

    def test_two_by_two_validation(self) -> None:
        with self.assertRaises(ValueError):
            two_by_two_saddle(F(0), F(1), F(1), F(1))
        with self.assertRaises(ValueError):
            two_by_two_saddle(F(1), F(-1), F(1), F(1))


class MinimaxTheoremTests(unittest.TestCase):
    def test_support_enumeration_certified_values_random_games(self) -> None:
        """Von Neumann on random integer games up to 3x4: a certified saddle exists, and its
        value is bracketed by a fine-grid maximin/minimax over mixed strategies."""
        rng = random.Random(20261206)
        found = 0
        for _ in range(60):
            m, n = rng.randint(1, 3), rng.randint(1, 4)
            a = [[F(rng.randint(-5, 5)) for _ in range(n)] for _ in range(m)]
            try:
                x, y, v = solve_zero_sum_by_support_enumeration(a)
            except ValueError:
                continue  # degenerate game; soundness is what is being tested
            found += 1
            self.assertEqual(exploitability(a, x, y), 0)
            # grid lower bound on max_x min_j and upper bound on min_y max_i bracket v
            denom = 6
            lo = max(
                min(sum((xx[i] * a[i][j] for i in range(m)), F(0)) for j in range(n))
                for xx in _simplex_grid(m, denom)
            )
            hi = min(
                max(sum((a[i][j] * yy[j] for j in range(n)), F(0)) for i in range(m))
                for yy in _simplex_grid(n, denom)
            )
            self.assertLessEqual(lo, v)
            self.assertLessEqual(v, hi)
        self.assertGreater(found, 40)

    def test_known_games(self) -> None:
        x, y, v = solve_zero_sum_by_support_enumeration(RPS)
        self.assertEqual((x, y, v), ([THIRD] * 3, [THIRD] * 3, F(0)))
        # Matching pennies: pure maximin/minimax gap is 2, mixed value is 0.
        mp = [[F(1), F(-1)], [F(-1), F(1)]]
        self.assertEqual(weak_minimax_gap(mp), 2)
        x, y, v = solve_zero_sum_by_support_enumeration(mp)
        self.assertEqual(v, 0)
        # Game with a pure saddle point (value 2): gap 0.
        pure = [[F(3), F(2)], [F(0), F(1)]]
        self.assertEqual(weak_minimax_gap(pure), 0)
        self.assertEqual(solve_zero_sum_by_support_enumeration(pure)[2], 2)
        # 1x1 and constant games.
        self.assertEqual(solve_zero_sum_by_support_enumeration([[F(7)]])[2], 7)

    def test_weak_minimax_never_negative(self) -> None:
        rng = random.Random(5)
        for _ in range(200):
            m, n = rng.randint(1, 4), rng.randint(1, 4)
            a = [[F(rng.randint(-9, 9)) for _ in range(n)] for _ in range(m)]
            self.assertGreaterEqual(weak_minimax_gap(a), 0)


class ExploitabilityTests(unittest.TestCase):
    def test_nonnegative_on_grid_and_zero_iff_saddle(self) -> None:
        """Brute force over a mixed-strategy grid: exploitability >= 0, and zero exactly when
        no unilateral deviation (checked against the full grid of deviations) helps."""
        a = [[F(2), F(-1)], [F(-1), F(1)]]
        grid = list(_simplex_grid(2, 5))
        hits = 0
        for x in grid:
            for y in grid:
                e = exploitability(a, x, y)
                self.assertGreaterEqual(e, 0)
                v = payoff(a, x, y)
                no_gain = all(payoff(a, xp, y) <= v for xp in grid) and all(
                    payoff(a, x, yp) >= v for yp in grid
                )
                self.assertEqual(e == 0, no_gain)
                hits += e == 0
        self.assertEqual(hits, 1)  # only (2/5, 3/5) x (2/5, 3/5)
        # Value 1/5, attained at x = y = (2/5, 3/5), from the exact solver.
        x, y, v = solve_zero_sum_by_support_enumeration(a)
        self.assertEqual(exploitability(a, x, y), 0)
        self.assertEqual(v, F(1, 5))

    def test_invalid_inputs(self) -> None:
        a = [[F(1), F(0)], [F(0), F(1)]]
        with self.assertRaises(ValueError):
            exploitability(a, [F(1, 2), F(1, 3)], [F(1, 2), F(1, 2)])
        with self.assertRaises(ValueError):
            exploitability(a, [F(1)], [F(1, 2), F(1, 2)])
        with self.assertRaises(ValueError):
            exploitability([], [F(1)], [F(1)])
        with self.assertRaises(ValueError):
            saddle_value(a, [F(1), F(0)], [F(0), F(1)])  # not a saddle point


class ReplicatorTests(unittest.TestCase):
    def test_kl_derivative_exactly_zero_at_interior_equilibrium(self) -> None:
        rng = random.Random(9)
        for mat, eq_x, eq_y in (
            (RPS, [THIRD] * 3, [THIRD] * 3),
            (BIASED, BIASED_EQ, BIASED_EQ),
        ):
            for _ in range(60):
                x, y = _rand_interior(rng, 3), _rand_interior(rng, 3)
                self.assertEqual(replicator_kl_derivative(mat, eq_x, eq_y, x, y), 0)

    def test_two_by_two_interior_equilibrium(self) -> None:
        a, b, c, d = F(3), F(1), F(2), F(4)
        p_s, q_s, _ = two_by_two_saddle(a, b, c, d)
        mat = [[a, -b], [-c, d]]
        xs, ys = [p_s, 1 - p_s], [q_s, 1 - q_s]
        rng = random.Random(10)
        for _ in range(40):
            x, y = _rand_interior(rng, 2), _rand_interior(rng, 2)
            self.assertEqual(replicator_kl_derivative(mat, xs, ys, x, y), 0)

    def test_derivative_nonzero_away_from_equilibrium(self) -> None:
        """Negative control: with a non-equilibrium reference point the derivative is not 0."""
        rng = random.Random(12)
        nonzero = 0
        for _ in range(40):
            x, y = _rand_interior(rng, 3), _rand_interior(rng, 3)
            if replicator_kl_derivative(BIASED, [THIRD] * 3, [THIRD] * 3, x, y) != 0:
                nonzero += 1
        self.assertGreater(nonzero, 30)

    def test_float_rk4_conservation_sanity(self) -> None:
        """Float RK4 integration (non-certificate): KL sum stays near its initial value."""
        import math

        mat = [[float(v) for v in row] for row in BIASED]
        xs = [float(v) for v in BIASED_EQ]

        def rhs(state: list[float]) -> list[float]:
            x, y = state[:3], state[3:]
            ay = [sum(mat[i][j] * y[j] for j in range(3)) for i in range(3)]
            xa = [sum(x[i] * mat[i][j] for i in range(3)) for j in range(3)]
            p = sum(x[i] * ay[i] for i in range(3))
            return [x[i] * (ay[i] - p) for i in range(3)] + [y[j] * (p - xa[j]) for j in range(3)]

        def kl_sum(state: list[float]) -> float:
            x, y = state[:3], state[3:]
            return sum(xs[i] * math.log(xs[i] / x[i]) for i in range(3)) + sum(
                xs[j] * math.log(xs[j] / y[j]) for j in range(3)
            )

        state = [0.5, 0.3, 0.2, 0.2, 0.3, 0.5]
        h0 = kl_sum(state)
        dt = 0.001
        for _ in range(5000):
            k1 = rhs(state)
            k2 = rhs([s + dt / 2 * k for s, k in zip(state, k1)])
            k3 = rhs([s + dt / 2 * k for s, k in zip(state, k2)])
            k4 = rhs([s + dt * k for s, k in zip(state, k3)])
            state = [
                s + dt / 6 * (a + 2 * b + 2 * c + d) for s, a, b, c, d in zip(state, k1, k2, k3, k4)
            ]
        self.assertAlmostEqual(kl_sum(state), h0, places=8)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            replicator_kl_derivative(RPS, [F(1), F(0), F(0)], [THIRD] * 3, [THIRD] * 3, [THIRD] * 3)
        with self.assertRaises(ValueError):
            replicator_kl_derivative(RPS, [THIRD] * 3, [THIRD] * 3, [F(1, 2), F(1, 2)], [THIRD] * 3)


if __name__ == "__main__":
    unittest.main()
