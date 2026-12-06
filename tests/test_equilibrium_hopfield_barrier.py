"""Tests for results/equilibrium-hopfield-barrier and solved/hopfield_barrier.py."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.hopfield_barrier import (
    equilibrium_window_feasible,
    fold_capacity,
    min_single_species_valency,
    multi_hopfield_witness,
    multi_response,
    occupancy_separation_ceiling,
    poly_response,
    semilog_derivative,
    superselectivity,
    tanh_separation_ceiling,
    therapeutic_window_log_odds,
)


class EquilibriumHopfieldBarrierTests(unittest.TestCase):
    def test_1d_pointwise_sharpness_and_superselectivity_random(self) -> None:
        rng = random.Random(20261129)
        for n in (1, 2, 3, 5, 7):
            for _ in range(35):
                beta = [Fraction(rng.randint(0, 12), rng.randint(1, 4)) for _ in range(n + 1)]
                if all(b == 0 for b in beta):
                    beta[0] = Fraction(1)
                alpha = [b * Fraction(rng.randint(0, 10), 10) for b in beta]
                x = Fraction(rng.randint(1, 20), rng.randint(1, 10))
                r = poly_response(alpha, beta, x)
                sd = semilog_derivative(alpha, beta, x)
                self.assertTrue(Fraction(0) <= r <= Fraction(1))
                self.assertLessEqual(abs(sd), n * r * (1 - r))
                self.assertLessEqual(abs(sd), Fraction(n, 4))
                if r > 0:
                    sel = superselectivity(alpha, beta, x)
                    self.assertLessEqual(sel + n * r, n)

    def test_hill_function_attains_exact_pointwise_and_finite_fold_equality(self) -> None:
        for n in (1, 2, 3, 4, 6):
            alpha = [Fraction(0)] * n + [Fraction(3, 2)]
            beta = [Fraction(5, 4)] + [Fraction(0)] * (n - 1) + [Fraction(3, 2)]
            for x in (Fraction(1, 3), Fraction(1), Fraction(2), Fraction(7, 2)):
                r = poly_response(alpha, beta, x)
                sd = semilog_derivative(alpha, beta, x)
                self.assertEqual(sd, n * r * (1 - r))
                self.assertEqual(superselectivity(alpha, beta, x), n * (1 - r))
            x1, x2 = Fraction(2, 5), Fraction(7, 3)
            r1 = poly_response(alpha, beta, x1)
            r2 = poly_response(alpha, beta, x2)
            self.assertEqual(r2 * (1 - r1), ((x2 / x1) ** n) * r1 * (1 - r2))

    def test_multi_species_odds_ratio_separation_and_witness_attainment(self) -> None:
        rng = random.Random(777)
        for caps in ([1], [3], [2, 2], [1, 2, 1], [0, 0]):
            m = len(caps)
            for _ in range(25):
                x = [Fraction(rng.randint(1, 12), rng.randint(1, 5)) for _ in range(m)]
                xp = [Fraction(rng.randint(1, 12), rng.randint(1, 5)) for _ in range(m)]
                beta = {}
                alpha = {}
                for idx in itertools.product(*(range(c + 1) for c in caps)):
                    b = Fraction(rng.randint(0, 8), rng.randint(1, 3))
                    a = b * Fraction(rng.randint(0, 6), 6)
                    beta[idx] = b
                    alpha[idx] = a
                if all(v == 0 for v in beta.values()):
                    beta[tuple(0 for _ in caps)] = Fraction(1)
                r1 = multi_response(caps, alpha, beta, x)
                r2 = multi_response(caps, alpha, beta, xp)
                cap_val = fold_capacity(caps, x, xp)
                self.assertGreaterEqual(cap_val, 1)
                self.assertLessEqual(r2 * (1 - r1), cap_val * r1 * (1 - r2))
                self.assertLessEqual(r1 * (1 - r2), cap_val * r2 * (1 - r1))
                sep_ceil = occupancy_separation_ceiling(caps, x, xp)
                tanh_ceil = tanh_separation_ceiling(caps, x, xp)
                self.assertTrue(math.isclose(sep_ceil, tanh_ceil, rel_tol=0.0, abs_tol=1e-12))
                self.assertLessEqual(abs(float(r2 - r1)), sep_ceil + 1e-12)

                w_alpha, w_beta = multi_hopfield_witness(caps, x, xp)
                w_r1 = float(multi_response(caps, w_alpha, w_beta, x))
                w_r2 = float(multi_response(caps, w_alpha, w_beta, xp))
                self.assertTrue(
                    math.isclose(
                        w_r2 * (1.0 - w_r1),
                        float(cap_val) * w_r1 * (1.0 - w_r2),
                        rel_tol=1e-9,
                        abs_tol=1e-12,
                    )
                )
                self.assertTrue(math.isclose(w_r2 - w_r1, sep_ceil, rel_tol=1e-9, abs_tol=1e-12))

    def test_therapeutic_window_valency_and_worked_tables(self) -> None:
        self.assertEqual(min_single_species_valency(2, Fraction(4, 5), Fraction(1, 10)), 6)
        self.assertEqual(min_single_species_valency(3, Fraction(4, 5), Fraction(1, 10)), 4)
        self.assertEqual(min_single_species_valency(5, Fraction(4, 5), Fraction(1, 10)), 3)
        self.assertEqual(min_single_species_valency(10, Fraction(4, 5), Fraction(1, 10)), 2)
        self.assertEqual(min_single_species_valency(2, Fraction(9, 10), Fraction(1, 20)), 8)
        self.assertEqual(min_single_species_valency(3, Fraction(9, 10), Fraction(1, 20)), 5)
        self.assertEqual(min_single_species_valency(5, Fraction(9, 10), Fraction(1, 20)), 4)
        self.assertEqual(min_single_species_valency(10, Fraction(9, 10), Fraction(1, 20)), 3)

        self.assertTrue(
            math.isclose(occupancy_separation_ceiling([2], [1], [3]), 0.5, abs_tol=1e-12)
        )
        self.assertTrue(
            math.isclose(occupancy_separation_ceiling([4], [1], [3]), 0.8, abs_tol=1e-12)
        )
        self.assertEqual(round(occupancy_separation_ceiling([3], [1], [3]), 4), 0.6772)

        self.assertTrue(
            math.isclose(
                therapeutic_window_log_odds(Fraction(4, 5), Fraction(1, 10)),
                math.log(36.0),
                abs_tol=1e-12,
            )
        )
        self.assertFalse(
            equilibrium_window_feasible([3], [1], [3], Fraction(4, 5), Fraction(1, 10))
        )
        self.assertTrue(equilibrium_window_feasible([4], [1], [3], Fraction(4, 5), Fraction(1, 10)))
        self.assertTrue(
            equilibrium_window_feasible([2, 2], [1, 1], [3, 3], Fraction(4, 5), Fraction(1, 10))
        )
        self.assertTrue(
            equilibrium_window_feasible([2, 2], [1, 4], [3, 1], Fraction(4, 5), Fraction(1, 10))
        )
        self.assertEqual(fold_capacity([2, 2], [1, 4], [3, 1]), Fraction(144))
        self.assertEqual(round(occupancy_separation_ceiling([2, 2], [1, 4], [3, 1]), 4), 0.8462)

    def test_validation_errors(self) -> None:
        with self.assertRaises(ValueError):
            poly_response([2], [1], 1)
        with self.assertRaises(ValueError):
            poly_response([1], [1], 0)
        with self.assertRaises(ValueError):
            min_single_species_valency(1, Fraction(4, 5), Fraction(1, 10))
        with self.assertRaises(ValueError):
            min_single_species_valency(3, Fraction(1, 10), Fraction(4, 5))
        with self.assertRaises(ValueError):
            fold_capacity([-1], [1], [2])


class EquilibriumNetworkOracleTests(unittest.TestCase):
    """Independent oracles: microstate enumeration, sympy differentiation, exact Fractions."""

    @staticmethod
    def _microstates(n: int, rng: random.Random):
        """Boltzmann weights of an n-site binding network, enumerated microstate by microstate.

        Each entry is (number bound, statistical weight, active fraction in [0, 1]).
        """
        k = [Fraction(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(n)]
        omega = {
            (i, j): Fraction(rng.randint(1, 9), rng.randint(1, 4))
            for i in range(n)
            for j in range(i + 1, n)
        }
        states = []
        for bits in itertools.product((0, 1), repeat=n):
            weight = Fraction(1)
            for i, b in enumerate(bits):
                if b:
                    weight *= k[i]
            for (i, j), om in omega.items():
                if bits[i] and bits[j]:
                    weight *= om
            states.append((sum(bits), weight, Fraction(rng.randint(0, 4), 4)))
        return states

    def test_enumerated_network_matches_sympy_derivative_and_obeys_barrier(self) -> None:
        import sympy

        rng = random.Random(31415)
        xs = sympy.Symbol("x", positive=True)
        slack_seen = 0
        for n in (1, 2, 3, 4):
            for _ in range(5):
                states = self._microstates(n, rng)
                num = sum(
                    sympy.Rational(w.numerator, w.denominator)
                    * sympy.Rational(a.numerator, a.denominator)
                    * xs**kb
                    for kb, w, a in states
                )
                den = sum(
                    sympy.Rational(w.numerator, w.denominator) * xs**kb for kb, w, _ in states
                )
                r_sym = num / den
                sharp_sym = xs * sympy.diff(r_sym, xs)
                alpha = [Fraction(0)] * (n + 1)
                beta = [Fraction(0)] * (n + 1)
                for kb, w, a in states:
                    alpha[kb] += w * a
                    beta[kb] += w
                for x in (Fraction(1, 5), Fraction(1), Fraction(3, 2), Fraction(8)):
                    xr = sympy.Rational(x.numerator, x.denominator)
                    r_val = r_sym.subs(xs, xr)
                    sd_val = sharp_sym.subs(xs, xr)
                    r = Fraction(int(r_val.p), int(r_val.q))
                    sd = Fraction(int(sd_val.p), int(sd_val.q))
                    self.assertEqual(r, poly_response(alpha, beta, x))
                    self.assertEqual(sd, semilog_derivative(alpha, beta, x))
                    self.assertLessEqual(abs(sd), n * r * (1 - r))
                    self.assertLessEqual(n * r * (1 - r), Fraction(n, 4))
                    # Stephan (2026, Remark 3.4): |x r'| <= (n/2) sqrt(r(1-r)); squared form.
                    self.assertLessEqual((n * r * (1 - r)) ** 2, Fraction(n * n, 4) * r * (1 - r))
                    if abs(sd) < n * r * (1 - r):
                        slack_seen += 1
        self.assertGreater(slack_seen, 0)

    def test_bound_fails_without_alpha_le_beta(self) -> None:
        """Stephan (2026) Example 3.5: r = (a1 x + x^2)/(1 + x^2), a1 > beta_1 = 0, n = 2."""
        import sympy

        x = sympy.Symbol("x", positive=True)
        r = (20 * x + x**2) / (1 + x**2)
        value = (x * sympy.diff(r, x)).subs(x, sympy.Rational(1, 2))
        self.assertGreater(value, sympy.Rational(2, 4))
        with self.assertRaises(ValueError):
            poly_response([0, 20, 1], [1, 0, 1], 1)

    def test_enumerated_two_species_network_obeys_barrier_exactly(self) -> None:
        rng = random.Random(2718)
        for _ in range(60):
            n_a, n_b = 2, 1
            ka = [Fraction(rng.randint(1, 6), rng.randint(1, 3)) for _ in range(n_a)]
            kb = Fraction(rng.randint(1, 6), rng.randint(1, 3))
            states = []
            for bits_a in itertools.product((0, 1), repeat=n_a):
                for bit_b in (0, 1):
                    w = Fraction(rng.randint(1, 5))
                    for i, b in enumerate(bits_a):
                        if b:
                            w *= ka[i]
                    if bit_b:
                        w *= kb
                    states.append((sum(bits_a), bit_b, w, Fraction(rng.randint(0, 3), 3)))

            def resp(xa: Fraction, xb: Fraction) -> Fraction:
                num = sum(w * a * xa**ia * xb**ib for ia, ib, w, a in states)
                den = sum(w * xa**ia * xb**ib for ia, ib, w, _ in states)
                return num / den

            x = (Fraction(rng.randint(1, 9), rng.randint(1, 4)), Fraction(rng.randint(1, 9), 3))
            xp = (Fraction(rng.randint(1, 9), rng.randint(1, 4)), Fraction(rng.randint(1, 9), 3))
            r1, r2 = resp(*x), resp(*xp)
            cap = fold_capacity([n_a, n_b], x, xp)
            self.assertLessEqual(r2 * (1 - r1), cap * r1 * (1 - r2))
            self.assertLessEqual(r1 * (1 - r2), cap * r2 * (1 - r1))
            d = abs(r2 - r1)
            # d <= (sqrt(C) - 1)/(sqrt(C) + 1)  <=>  C (1 - d)^2 >= (1 + d)^2  (exact, 0 <= d < 1)
            self.assertGreaterEqual(cap * (1 - d) ** 2, (1 + d) ** 2)

    def test_two_corner_witness_attains_both_bounds_in_exact_arithmetic(self) -> None:
        cases = [
            ([2], [Fraction(1)], [Fraction(3)]),
            ([4], [Fraction(1, 2)], [Fraction(3)]),
            ([2, 2], [Fraction(1), Fraction(1)], [Fraction(3), Fraction(1, 2)]),
            (
                [2, 4, 0],
                [Fraction(2), Fraction(1), Fraction(5)],
                [Fraction(1), Fraction(3), Fraction(2)],
            ),
        ]
        for caps, x, xp in cases:
            cap = fold_capacity(caps, x, xp)
            t = Fraction(1)
            for c, a, b in zip(caps, x, xp):
                t *= max(a / b, b / a) ** (c // 2)
            self.assertEqual(t * t, cap)
            i_on = tuple(c if a <= b else 0 for c, a, b in zip(caps, x, xp))
            i_off = tuple(0 if a <= b else c for c, a, b in zip(caps, x, xp))
            mon_on = Fraction(1)
            mon_off = Fraction(1)
            for a, io, jo in zip(x, i_on, i_off):
                mon_on *= a**io
                mon_off *= a**jo
            c_on = 1 / (mon_on * t)
            c_off = 1 / mon_off
            alpha = {i_on: c_on}
            beta = {i_on: c_on, i_off: c_off}
            r1 = multi_response(caps, alpha, beta, x)
            r2 = multi_response(caps, alpha, beta, xp)
            self.assertEqual(r1, 1 / (t + 1))
            self.assertEqual(r2, t / (t + 1))
            self.assertEqual(r2 * (1 - r1), cap * r1 * (1 - r2))
            self.assertEqual(r2 - r1, (t - 1) / (t + 1))

    def test_mpmath_interval_check_of_tanh_identity(self) -> None:
        from mpmath import iv

        rng = random.Random(99)
        for _ in range(40):
            caps = [rng.randint(0, 4) for _ in range(2)]
            x = [Fraction(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(2)]
            xp = [Fraction(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(2)]
            cap = fold_capacity(caps, x, xp)
            t = iv.sqrt(iv.mpf(cap.numerator) / iv.mpf(cap.denominator))
            lhs = (t - 1) / (t + 1)
            log_c = iv.mpf(0)
            for c, a, b in zip(caps, x, xp):
                ratio = (iv.mpf(b.numerator) * a.denominator) / (
                    iv.mpf(b.denominator) * a.numerator
                )
                log_c += c * abs(iv.log(ratio))
            e_half = iv.exp(log_c / 2)
            rhs = (e_half - 1) / (e_half + 1)  # tanh(log_c/4) = (e^{log_c/2} - 1)/(e^{log_c/2} + 1)
            # the two enclosures of the same real number must intersect
            self.assertLessEqual(max(lhs.a, rhs.a), min(lhs.b, rhs.b))


if __name__ == "__main__":
    unittest.main()
