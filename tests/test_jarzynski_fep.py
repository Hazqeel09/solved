"""Exact and randomized unit tests for ``solved.jarzynski_fep``.

Uses only Python stdlib ``unittest.TestCase`` (no external test runner required).
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved import jarzynski_fep as jf


class ZwanzigRatioAndBARTests(unittest.TestCase):
    def test_zwanzig_ratio_and_bar_root_uniqueness(self):
        """Theorems 1, 2, 3: Zwanzig identity, two-sided bracket, Boltzmann ratio, and unique BAR root."""
        rng = random.Random(801)
        for _ in range(40):
            n = rng.randint(2, 6)
            beta = rng.uniform(0.2, 3.0)
            u0 = [rng.uniform(-3.0, 3.0) for _ in range(n)]
            u1 = [rng.uniform(-3.0, 3.0) for _ in range(n)]
            du = [b - a for a, b in zip(u0, u1)]

            p0, f0 = jf.boltzmann_ensemble(beta, u0)
            p1, f1 = jf.boltzmann_ensemble(beta, u1)
            df = f1 - f0

            # Theorem 1: Zwanzig identity & two-sided bracket
            e_exp = sum(pi * math.exp(-beta * d) for pi, d in zip(p0, du))
            self.assertAlmostEqual(e_exp, math.exp(-beta * df), delta=1e-11 * math.exp(-beta * df))
            m0 = sum(pi * d for pi, d in zip(p0, du))
            m1 = sum(pi * d for pi, d in zip(p1, du))
            self.assertLessEqual(m1, df + 1e-12)
            self.assertLessEqual(df, m0 + 1e-12)

            kl01 = sum(a * math.log(a / b) for a, b in zip(p0, p1))
            kl10 = sum(b * math.log(b / a) for a, b in zip(p0, p1))
            self.assertAlmostEqual(beta * (m0 - df), kl01, places=11)
            self.assertAlmostEqual(beta * (df - m1), kl10, places=11)
            self.assertAlmostEqual(beta * (m0 - m1), kl01 + kl10, places=11)

            # Theorem 2: equilibrium Boltzmann ratio & random positive bridge identity
            w = [rng.uniform(0.1, 5.0) for _ in range(n)]
            for a, b, d in zip(p0, p1, du):
                self.assertAlmostEqual(math.log(a / b), beta * (d - df), places=11)
            bridge_ratio = sum(a * wi * math.exp(-beta * d) for a, wi, d in zip(p0, w, du)) / sum(
                b * wi for b, wi in zip(p1, w)
            )
            self.assertAlmostEqual(
                bridge_ratio, math.exp(-beta * df), delta=1e-10 * math.exp(-beta * df)
            )

            # Theorem 3: unique BAR root equals exact ΔF
            df_bar = jf.solve_bar_free_energy(beta, p0, p1, du)
            self.assertAlmostEqual(df_bar, df, places=10)
            self.assertAlmostEqual(jf.bar_residual(beta, p0, p1, du, df), 0.0, places=12)
            self.assertLess(jf.bar_residual(beta, p0, p1, du, df - 0.5), 0.0)
            self.assertGreater(jf.bar_residual(beta, p0, p1, du, df + 0.5), 0.0)

    def test_exact_bar_bridge_optimality_and_overlap_sandwich(self):
        """Theorems 4 & 5: exact Fraction verification of BAR optimality & the per-ensemble-size chi-square comparison (2n vs n samples)."""
        rng = random.Random(802)
        for _ in range(40):
            n = rng.randint(2, 6)
            p_num = [rng.randint(1, 15) for _ in range(n)]
            q_num = [rng.randint(1, 15) for _ in range(n)]
            p = [Fraction(v, sum(p_num)) for v in p_num]
            q = [Fraction(v, sum(q_num)) for v in q_num]

            ov = jf.exact_bar_overlap(p, q)
            tv = jf.exact_tv(p, q)
            bhatt = sum(math.sqrt(float(a * b)) for a, b in zip(p, q))
            self.assertLessEqual(1 - tv, ov)
            self.assertLessEqual(float(ov), bhatt + 1e-13)
            self.assertLessEqual(bhatt, 1.0 + 1e-13)

            v_bar = jf.exact_bar_variance_factor(p, q)
            self.assertGreaterEqual(v_bar, Fraction(0))
            self.assertLessEqual(v_bar, jf.exact_chi2(q, p))
            self.assertLessEqual(v_bar, jf.exact_chi2(p, q))

            # Optimal weights attain v_bar exactly; random weights >= v_bar
            w_opt = jf.exact_bar_optimal_weights(p, q)
            self.assertEqual(jf.exact_bridge_variance_factor(p, q, w_opt), v_bar)
            w_rand = [Fraction(rng.randint(1, 10), rng.randint(1, 5)) for _ in range(n)]
            self.assertGreaterEqual(jf.exact_bridge_variance_factor(p, q, w_rand), v_bar)

        # Asymmetric shift table check from PROOF.md
        p0 = [Fraction(999, 1000), Fraction(1, 1000)]
        p1 = [Fraction(1, 2), Fraction(1, 2)]
        self.assertAlmostEqual(float(jf.exact_bar_variance_factor(p0, p1)), 0.992, places=3)
        self.assertAlmostEqual(float(jf.exact_chi2(p1, p0)), 249.250, places=3)


class JarzynskiBiasAndStagingTests(unittest.TestCase):
    def test_exact_jarzynski_bias_nonneg_one_sample_and_monotone(self):
        """Theorem 6: exact exhaustive i.i.d. check of Bias_1 = KL and Bias_{N+1} <= Bias_N."""
        cases = [
            ([0.8, 0.2], [0.2, 0.8]),
            ([0.9, 0.1], [0.3, 0.7]),
            ([0.5, 0.3, 0.2], [0.1, 0.4, 0.5]),
        ]
        for p0, p1 in cases:
            weights = [q / p for p, q in zip(p0, p1)]
            kl01 = sum(p * math.log(p / q) for p, q in zip(p0, p1))
            max_n = 7 if len(p0) == 2 else 5
            biases = [
                jf.exact_jarzynski_bias_enumeration(n, p0, weights) for n in range(1, max_n + 1)
            ]
            self.assertAlmostEqual(biases[0], kl01, places=13)
            for idx in range(len(biases)):
                self.assertGreaterEqual(biases[idx], -1e-14)
            for idx in range(len(biases) - 1):
                self.assertLessEqual(biases[idx + 1], biases[idx] + 1e-13)

    def test_alchemical_ti_and_staging_kl_collapse(self):
        """Theorem 7: midpoint TI matches ΔF and staged KL collapses as O(1/M^2) per window."""
        u0 = [0.0, 1.0, 3.0]
        u1 = [4.0, 1.0, 0.0]
        du = [b - a for a, b in zip(u0, u1)]
        beta = 1.0
        _, f0 = jf.boltzmann_ensemble(beta, u0)
        _, f1 = jf.boltzmann_ensemble(beta, u1)
        df = f1 - f0

        # Numerical TI via 200-point midpoint rule
        n_pts = 200
        ti_est = 0.0
        max_var = 0.0
        for k in range(n_pts):
            lam = (k + 0.5) / n_pts
            p_lam, _ = jf.boltzmann_ensemble(beta, [a + lam * d for a, d in zip(u0, du)])
            mean_du = sum(pi * d for pi, d in zip(p_lam, du))
            var_du = sum(pi * (d - mean_du) ** 2 for pi, d in zip(p_lam, du))
            ti_est += mean_du / n_pts
            max_var = max(max_var, (beta**2) * var_du)
        self.assertAlmostEqual(ti_est, df, places=4)

        # Verify per-window KL <= (1/2) V (1/M)^2 and total KL <= V / (2M)
        for m_win in (1, 2, 4, 8, 16):
            kls, total_kl = jf.alchemical_window_kls(beta, u0, u1, m_win)
            for kl in kls:
                self.assertLessEqual(kl, 0.5 * max_var / (m_win * m_win) + 1e-4)
            self.assertLessEqual(total_kl, 0.5 * max_var / m_win + 1e-4)


class ValidationEdgeCasesTests(unittest.TestCase):
    def test_invalid_inputs_raise_value_error(self):
        with self.assertRaises(ValueError):
            jf.exact_bar_overlap([], [])
        with self.assertRaises(ValueError):
            jf.exact_bar_overlap([Fraction(1), Fraction(0)], [Fraction(1, 2), Fraction(1, 2)])
        with self.assertRaises(ValueError):
            jf.exact_bridge_variance_factor(
                [Fraction(1, 2), Fraction(1, 2)],
                [Fraction(1, 2), Fraction(1, 2)],
                [Fraction(0), Fraction(1)],
            )
        with self.assertRaises(ValueError):
            jf.boltzmann_ensemble(0.0, [1.0, 2.0])
        with self.assertRaises(ValueError):
            jf.exact_jarzynski_bias_enumeration(0, [0.5, 0.5], [1.0, 1.0])
        with self.assertRaises(ValueError):
            jf.alchemical_window_kls(1.0, [0.0], [1.0], 0)


class EqualBudgetAndProtocolTests(unittest.TestCase):
    def test_equal_budget_counterexample_exact(self):
        """BAR does not beat FEP at an equal total budget (exact rational counterexample)."""
        p = [Fraction(1, 2), Fraction(1, 2)]
        q = [Fraction(9, 10), Fraction(1, 10)]
        self.assertEqual(jf.exact_bar_overlap(p, q), Fraction(17, 21))
        fac = jf.equal_budget_variance_factors(p, q)
        self.assertEqual(fac["bar"], Fraction(16, 17))
        self.assertEqual(fac["fep_from_p"], Fraction(16, 25))
        self.assertGreater(fac["bar"], min(fac["fep_from_p"], fac["fep_from_q"]))
        # per-ensemble comparison (2n vs n samples) still holds
        self.assertLessEqual(jf.exact_bar_variance_factor(p, q), fac["fep_from_p"])

    def test_equal_budget_failure_frequency_random(self):
        rng = random.Random(803)
        fails = 0
        trials = 300
        for _ in range(trials):
            n = rng.randint(2, 4)
            pn = [rng.randint(1, 20) for _ in range(n)]
            qn = [rng.randint(1, 20) for _ in range(n)]
            p = [Fraction(v, sum(pn)) for v in pn]
            q = [Fraction(v, sum(qn)) for v in qn]
            f = jf.equal_budget_variance_factors(p, q)
            self.assertLessEqual(jf.exact_bar_variance_factor(p, q), f["fep_from_p"])
            if f["bar"] > min(f["fep_from_p"], f["fep_from_q"]):
                fails += 1
        self.assertGreater(fails, 0)  # equal-budget dominance is false in general (BAR vs FEP)
        self.assertLess(fails, trials)  # and it does hold in some cases

    def test_identical_ensembles_zero_variance(self):
        p = [Fraction(1, 3)] * 3
        fac = jf.equal_budget_variance_factors(p, p)
        self.assertEqual(fac, {"bar": 0, "fep_from_p": 0, "fep_from_q": 0})

    def test_jarzynski_equality_enumeration(self):
        """Brute-force path enumeration: E[exp(-beta W)] = Z_n / Z_0 with invariant kernels."""
        rng = random.Random(804)
        for steps in (1, 2, 3):
            for _ in range(5):
                k = rng.randint(1, 3)
                wts = [
                    [Fraction(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(k)]
                    for _ in range(steps + 1)
                ]
                for maker in (jf.metropolis_kernel, jf.heat_bath_kernel):
                    kers = [maker(w) for w in wts[1:]]
                    st = jf.protocol_path_statistics(wts, kers)
                    self.assertEqual(st["total_probability"], 1)
                    self.assertEqual(st["mean_exp_neg_work"], st["z_ratio"])

    def test_noninvariant_kernel_breaks_equality(self):
        """Negative control: a kernel not leaving pi_1 invariant violates the equality."""
        wts = [[Fraction(1), Fraction(3)], [Fraction(2), Fraction(1)], [Fraction(1), Fraction(1)]]
        swap = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
        ident = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        st = jf.protocol_path_statistics(wts, [swap, ident])
        self.assertEqual(st["total_probability"], 1)
        self.assertEqual(st["mean_exp_neg_work"], Fraction(5, 8))
        self.assertEqual(st["z_ratio"], Fraction(1, 2))

    def test_zwanzig_is_one_step_identity_kernel_special_case(self):
        wts = [[Fraction(1), Fraction(2), Fraction(5)], [Fraction(3), Fraction(1), Fraction(1)]]
        ident = [[Fraction(int(i == j)) for j in range(3)] for i in range(3)]
        st = jf.protocol_path_statistics(wts, [ident])
        self.assertEqual(st["mean_exp_neg_work"], st["z_ratio"])  # identity kernel is invariant

    def test_protocol_validation(self):
        with self.assertRaises(ValueError):
            jf.protocol_path_statistics([[1, 1]], [[[1, 0], [0, 1]]])
        with self.assertRaises(ValueError):
            jf.protocol_path_statistics([[1, 1], [1, 0]], [[[1, 0], [0, 1]]])
        with self.assertRaises(ValueError):
            jf.protocol_path_statistics([[1, 1], [1, 1]], [[[Fraction(1, 2), 0], [0, 1]]])

    def test_staging_surrogate_unique_minimizer(self):
        for m in (1, 2, 5):
            uni = jf.staging_surrogate([Fraction(1, m)] * m)
            self.assertEqual(uni, Fraction(1, m))
        rng = random.Random(805)
        for _ in range(100):
            m = rng.randint(2, 6)
            raw = [rng.randint(1, 9) for _ in range(m)]
            d = [Fraction(v, sum(raw)) for v in raw]
            val = jf.staging_surrogate(d)
            self.assertGreaterEqual(val, Fraction(1, m))
            self.assertEqual(val == Fraction(1, m), all(x == Fraction(1, m) for x in d))
        with self.assertRaises(ValueError):
            jf.staging_surrogate([Fraction(1, 2)])
        with self.assertRaises(ValueError):
            jf.staging_surrogate([])


if __name__ == "__main__":
    unittest.main()
