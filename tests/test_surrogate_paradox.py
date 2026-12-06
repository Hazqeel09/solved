"""Exact unit tests for surrogate-paradox geometry and partial identification (Entry 28)."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.surrogate_paradox import (
    correlation_triple_feasible,
    manski_ate_exact,
    manski_attaining_means,
    simpson_analysis_exact,
    surrogate_cone_eval,
)


class SurrogateParadoxTests(unittest.TestCase):
    # Float and tolerance checks in this class are non-certificate sanity checks; the exact
    # (Fraction) oracle tests are in IndependentOracleTests below.
    def test_surrogate_paradox_threshold_and_4pt_witness(self) -> None:
        # Below threshold: rho_TS = 0.7, rho_SY = 0.7 => 0.49 + 0.49 = 0.98 < 1 -> paradox possible!
        low = surrogate_cone_eval(0.7, 0.7)
        self.assertFalse(low.paradox_impossible)
        self.assertLess(low.lower_bound, 0.0)
        # Explicit 4-point uniform witness achieves exact lower bound < 0
        a = math.sqrt(1.0 - 0.7**2)
        b = math.sqrt(1.0 - 0.7**2)
        s_vec = [1.0, 1.0, -1.0, -1.0]
        z_vec = [1.0, -1.0, 1.0, -1.0]
        t_vec = [0.7 * s + a * z for s, z in zip(s_vec, z_vec, strict=True)]
        y_vec = [0.7 * s - b * z for s, z in zip(s_vec, z_vec, strict=True)]
        cov_ty = sum(t * y for t, y in zip(t_vec, y_vec, strict=True)) / 4.0
        self.assertAlmostEqual(cov_ty, low.lower_bound, places=14)
        self.assertLess(cov_ty, 0.0)

        # Boundary: 0.6^2 + 0.8^2 = 1.0 => lower bound is identically 0
        bnd = surrogate_cone_eval(0.6, 0.8)
        self.assertFalse(bnd.paradox_impossible)
        self.assertAlmostEqual(bnd.lower_bound, 0.0, places=15)

        # Above threshold: 0.8^2 + 0.8^2 = 1.28 > 1 -> paradox strictly impossible!
        hi = surrogate_cone_eval(0.8, 0.8)
        self.assertTrue(hi.paradox_impossible)
        self.assertGreater(hi.lower_bound, 0.0)

    def test_simpson_reversal_cone_and_imbalance_floor(self) -> None:
        b1, b2 = Fraction(10), Fraction(0)
        d1, d2 = Fraction(2), Fraction(3)
        # Balanced assignment p = q = 1/3 cannot reverse
        bal = simpson_analysis_exact(b1, b2, d1, d2, Fraction(1, 3), Fraction(1, 3))
        self.assertFalse(bal.reversed_sign)
        self.assertGreaterEqual(bal.delta_agg, bal.min_stratum_effect)

        # Reversal at p = 1/10, q = 9/10 => imbalance 4/5 > min(2,3)/10 = 1/5
        rev = simpson_analysis_exact(b1, b2, d1, d2, Fraction(1, 10), Fraction(9, 10))
        self.assertTrue(rev.reversed_sign)
        self.assertIsNotNone(rev.min_imbalance_floor)
        assert rev.min_imbalance_floor is not None
        self.assertGreater(rev.imbalance, rev.min_imbalance_floor)

        # Zero baseline difference never reverses
        flat = simpson_analysis_exact(Fraction(5), Fraction(5), d1, d2, Fraction(0), Fraction(1))
        self.assertFalse(flat.reversed_sign)
        self.assertIsNone(flat.min_imbalance_floor)

    def test_manski_partial_id_and_missingness_wall(self) -> None:
        a, b = Fraction(0), Fraction(1)
        # Small missingness: q1 = 1/10, q0 = 1/10, mu1 = 9/10, mu0 = 1/10 => identified positive
        ident = manski_ate_exact(
            a, b, Fraction(1, 10), Fraction(1, 10), Fraction(9, 10), Fraction(1, 10)
        )
        self.assertEqual(ident.width, Fraction(1, 5))
        self.assertTrue(ident.sign_identified_positive)
        self.assertFalse(ident.missingness_wall_hit)
        self.assertEqual(ident.ate_lower, Fraction(31, 50))

        # Combined missingness q1 + q0 = 1 hits impossibility wall even with extreme mu1 = 1, mu0 = 0
        wall = manski_ate_exact(a, b, Fraction(1, 2), Fraction(1, 2), Fraction(1), Fraction(0))
        self.assertTrue(wall.missingness_wall_hit)
        self.assertFalse(wall.sign_identified_positive)
        self.assertEqual(wall.ate_lower, Fraction(0))

        # q1 + q0 > 1 forces strictly negative lower bound even for best-possible data
        beyond = manski_ate_exact(a, b, Fraction(3, 5), Fraction(3, 5), Fraction(1), Fraction(0))
        self.assertLess(beyond.ate_lower, 0)
        self.assertFalse(beyond.sign_identified_positive)

    def test_invalid_inputs_rejected(self) -> None:
        with self.assertRaises(ValueError):
            surrogate_cone_eval(1.1, 0.5)
        with self.assertRaises(ValueError):
            simpson_analysis_exact(
                Fraction(0), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(0)
            )
        with self.assertRaises(ValueError):
            manski_ate_exact(
                Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(1)
            )


class IndependentOracleTests(unittest.TestCase):
    """Oracles built from raw finite data, not from the closed forms in the module."""

    @staticmethod
    def _moments(w, u, v):
        return sum(wi * ui * vi for wi, ui, vi in zip(w, u, v, strict=True))

    def test_cone_on_exhaustive_small_spaces(self) -> None:
        # Every (T, S, Y) in {-1, 0, 1}^3 on 3 equally weighted points. Covariance form of the cone
        # (no standardization, so everything stays rational):
        # (c_TS c_SY - c_TY v_S)^2 <= (v_T v_S - c_TS^2)(v_S v_Y - c_SY^2).
        w = [Fraction(1, 3)] * 3
        vals = list(itertools.product((-1, 0, 1), repeat=3))
        checked = 0
        for t, s, y in itertools.product(vals, repeat=3):
            t, s, y = [Fraction(x) for x in t], [Fraction(x) for x in s], [Fraction(x) for x in y]
            ms = [self._moments(w, [1] * 3, z) for z in (t, s, y)]
            t = [x - ms[0] for x in t]
            s = [x - ms[1] for x in s]
            y = [x - ms[2] for x in y]
            vt, vs, vy = (self._moments(w, z, z) for z in (t, s, y))
            cts, csy, cty = (
                self._moments(w, t, s),
                self._moments(w, s, y),
                self._moments(w, t, y),
            )
            lhs = (cts * csy - cty * vs) ** 2
            rhs = (vt * vs - cts**2) * (vs * vy - csy**2)
            self.assertLessEqual(lhs, rhs)
            checked += 1
        self.assertEqual(checked, 27**3)

    def test_cone_witness_attains_endpoint_exactly(self) -> None:
        # Pythagorean pairs make sqrt(1 - rho^2) rational, so the 4-point witness is exact.
        roots = {
            Fraction(3, 5): Fraction(4, 5),
            Fraction(5, 13): Fraction(12, 13),
            Fraction(8, 17): Fraction(15, 17),
            Fraction(7, 25): Fraction(24, 25),
            Fraction(4, 5): Fraction(3, 5),
        }
        s_vec = [1, 1, -1, -1]
        z_vec = [1, -1, 1, -1]
        w = [Fraction(1, 4)] * 4
        for r_ts, a in roots.items():
            for r_sy, b in roots.items():
                t = [r_ts * s + a * z for s, z in zip(s_vec, z_vec, strict=True)]
                y = [r_sy * s - b * z for s, z in zip(s_vec, z_vec, strict=True)]
                s_f = [Fraction(s) for s in s_vec]
                self.assertEqual(self._moments(w, t, t), 1)
                self.assertEqual(self._moments(w, y, y), 1)
                self.assertEqual(self._moments(w, t, s_f), r_ts)
                self.assertEqual(self._moments(w, s_f, y), r_sy)
                r_ty = self._moments(w, t, y)
                self.assertEqual(r_ty, r_ts * r_sy - a * b)
                # it lies on the boundary of the cone, and is <= 0 iff rho_TS^2 + rho_SY^2 <= 1
                self.assertTrue(correlation_triple_feasible(r_ts, r_sy, r_ty))
                self.assertEqual(r_ty <= 0, r_ts**2 + r_sy**2 <= 1)
                # just beyond the endpoint is infeasible
                self.assertFalse(correlation_triple_feasible(r_ts, r_sy, r_ty - Fraction(1, 10**6)))

    def test_positive_sign_forced_iff_sum_of_squares_exceeds_one(self) -> None:
        # rho_TY = 0 is feasible exactly when rho_TS^2 + rho_SY^2 <= 1.
        grid = [Fraction(k, 20) for k in range(1, 20)]
        for r_ts in grid:
            for r_sy in grid:
                forced = r_ts**2 + r_sy**2 > 1
                zero_ok = correlation_triple_feasible(r_ts, r_sy, Fraction(0))
                self.assertEqual(zero_ok, not forced)

    def test_mediation_identity_from_normal_equations(self) -> None:
        rng = random.Random(7)
        checked = 0
        for _ in range(20):
            n = 6
            w = [Fraction(1, n)] * n
            t = [Fraction(rng.randint(-5, 5)) for _ in range(n)]
            s = [Fraction(rng.randint(-5, 5)) for _ in range(n)]
            y = [Fraction(rng.randint(-5, 5)) for _ in range(n)]
            m = self._moments
            stt, sss, sst = m(w, t, t), m(w, s, s), m(w, s, t)
            det = stt * sss - sst**2
            if det == 0:
                continue
            # Solve the 2x2 normal equations of Y ~ S + T by Cramer's rule.
            b_s = (m(w, y, s) * stt - m(w, y, t) * sst) / det
            b_t = (m(w, y, t) * sss - m(w, y, s) * sst) / det
            beta_yt = m(w, y, t) / stt
            beta_st = sst / stt
            self.assertEqual(beta_yt, b_s * beta_st + b_t)
            # The T-normal equation <Y - b_s S - b_t T, T> = 0 holds; perturbing b_t breaks it
            # and with it the identity.
            resid = [yi - b_s * si - b_t * ti for yi, si, ti in zip(y, s, t, strict=True)]
            self.assertEqual(m(w, resid, t), 0)
            self.assertEqual(m(w, [r - ti for r, ti in zip(resid, t, strict=True)], t), -stt)
            self.assertNotEqual(beta_yt, b_s * beta_st + (b_t + 1))
            checked += 1
        self.assertGreater(checked, 10)

    def test_simpson_identity_from_raw_cells(self) -> None:
        # Build cell means from counts and compute the aggregated treated-minus-control difference.
        rng = random.Random(11)
        checked = 0
        for _ in range(200):
            n1, n2 = rng.randint(2, 9), rng.randint(2, 9)
            nt1, nt2 = rng.randint(0, n1), rng.randint(0, n2)
            if nt1 in (0, n1) or nt2 in (0, n2):
                continue
            b1, b2 = Fraction(rng.randint(-5, 5)), Fraction(rng.randint(-5, 5))
            d1, d2 = Fraction(rng.randint(1, 4)), Fraction(rng.randint(1, 4))
            treated = nt1 * (b1 + d1) + nt2 * (b2 + d2)
            control = (n1 - nt1) * b1 + (n2 - nt2) * b2
            n_t, n_c = nt1 + nt2, n1 + n2 - nt1 - nt2
            direct = treated / n_t - control / n_c
            p = Fraction(nt1, n_t)  # share of stratum 1 among treated
            q = Fraction(n1 - nt1, n_c)  # share of stratum 1 among controls
            rep = simpson_analysis_exact(b1, b2, d1, d2, p, q)
            self.assertEqual(rep.delta_agg, direct)
            if direct < 0:
                assert rep.min_imbalance_floor is not None
                self.assertGreater(rep.imbalance, rep.min_imbalance_floor)
            checked += 1
        self.assertGreater(checked, 20)

    def test_simpson_necessary_condition_exhaustive_grid(self) -> None:
        reversals = 0
        for p10, q10 in itertools.product(range(11), repeat=2):
            p, q = Fraction(p10, 10), Fraction(q10, 10)
            for b1, b2 in itertools.product(range(-3, 4), repeat=2):
                for d1, d2 in itertools.product((1, 2), repeat=2):
                    rep = simpson_analysis_exact(
                        Fraction(b1), Fraction(b2), Fraction(d1), Fraction(d2), p, q
                    )
                    if p == q:
                        self.assertFalse(rep.reversed_sign)
                    if rep.reversed_sign:
                        reversals += 1
                        assert rep.min_imbalance_floor is not None
                        self.assertGreater(rep.imbalance, rep.min_imbalance_floor)
        self.assertGreater(reversals, 0)

    def test_manski_bounds_by_enumerating_missing_distributions(self) -> None:
        # Outcomes on the grid {0, 1, 2}; the missing part of each arm is any pmf on the grid.
        # ATE extremes over all pmfs on a simplex grid must equal the closed-form endpoints and be
        # attained at point masses on {a, b}.
        a, b = Fraction(0), Fraction(2)
        simplex = [
            (Fraction(i, 4), Fraction(j, 4), Fraction(4 - i - j, 4))
            for i in range(5)
            for j in range(5 - i)
        ]

        def miss_mean(pmf):
            return pmf[1] * 1 + pmf[2] * 2

        for q1, q0 in itertools.product((Fraction(0), Fraction(1, 4), Fraction(3, 4)), repeat=2):
            for mo1, mo0 in itertools.product((Fraction(1, 2), Fraction(3, 2)), repeat=2):
                ates = [
                    (1 - q1) * mo1 + q1 * miss_mean(p1) - ((1 - q0) * mo0 + q0 * miss_mean(p0))
                    for p1 in simplex
                    for p0 in simplex
                ]
                rep = manski_ate_exact(a, b, q1, q0, mo1, mo0)
                self.assertEqual(min(ates), rep.ate_lower)
                self.assertEqual(max(ates), rep.ate_upper)
                (lo1, lo0), (hi1, hi0) = manski_attaining_means(a, b)
                self.assertEqual(
                    (1 - q1) * mo1 + q1 * lo1 - ((1 - q0) * mo0 + q0 * lo0), rep.ate_lower
                )
                self.assertEqual(
                    (1 - q1) * mo1 + q1 * hi1 - ((1 - q0) * mo0 + q0 * hi0), rep.ate_upper
                )
                self.assertEqual(rep.width, (b - a) * (q1 + q0))
                if q1 + q0 >= 1:
                    self.assertLessEqual(rep.ate_lower, 0)

    def test_manski_attaining_means_validates(self) -> None:
        with self.assertRaises(ValueError):
            manski_attaining_means(Fraction(1), Fraction(1))

    def test_confounding_floor_elementary(self) -> None:
        rng = random.Random(3)
        positive = 0
        for _ in range(300):
            gamma = Fraction(rng.randint(-9, 9), 3)
            rho = Fraction(rng.randint(-6, 6), 6)
            tau = Fraction(rng.randint(-9, 0), 3)
            naive = tau + gamma * rho
            if naive > 0:
                positive += 1
                self.assertLessEqual(naive, gamma * rho)
                self.assertLessEqual(naive, abs(gamma))
        self.assertGreater(positive, 5)


if __name__ == "__main__":
    unittest.main()
