"""Exact unit tests for scaffold-split leakage, Y-randomization, and AD minimax (Entry 32)."""

from __future__ import annotations

import itertools
import random
import unittest
from fractions import Fraction

from solved.split_leakage import (
    cluster_mean_variance_exact,
    collision_rate_by_enumeration,
    hat_matrix_exact,
    kish_design_effect_exact,
    loo_leverage_residuals_exact,
    mcshane_envelope_exact,
    ridge_fit_exact,
    ridge_leverages_exact,
    scaffold_leakage_exact,
)


class SplitLeakageTests(unittest.TestCase):
    # Float and tolerance checks in this class are non-certificate sanity checks; the exact
    # (Fraction) oracle tests are in IndependentOracleTests below.
    def test_scaffold_leakage_chebyshev_and_jensen_floor(self) -> None:
        # Skewed Bemis-Murcko scaffold sizes with 80% random train split
        sizes = [1, 1, 2, 5, 11]  # N = 20, G = 5, mean m_bar = 4
        res = scaffold_leakage_exact(sizes, Fraction(4, 5))
        self.assertEqual(res.total_n, 20)
        self.assertEqual(res.mean_scaffold_size, Fraction(4))
        # Size-biased Chebyshev dominance, Jensen concavity ceiling on p_unif, and redundancy floor
        self.assertGreater(res.p_collision, res.p_uniform_cluster)
        self.assertLess(float(res.p_uniform_cluster), res.jensen_unif_ceiling)
        self.assertGreaterEqual(res.p_collision, res.redundancy_floor)
        self.assertEqual(res.redundancy_floor, Fraction(3, 5))
        # Over 87% of random-split test points collide with their own training scaffold!
        self.assertGreater(res.p_collision, Fraction(87, 100))

        # Equal scaffold sizes attain exact equality p_coll == p_unif == Jensen ceiling
        eq = scaffold_leakage_exact([4, 4, 4, 4], Fraction(1, 2))
        self.assertEqual(eq.p_collision, eq.p_uniform_cluster)
        self.assertEqual(eq.p_collision, Fraction(7, 8))
        self.assertAlmostEqual(float(eq.p_collision), eq.jensen_unif_ceiling, places=15)
        self.assertGreaterEqual(eq.p_collision, eq.redundancy_floor)

    def test_kish_design_effect_collapse(self) -> None:
        # G = 10 scaffolds of m = 5 molecules each (N = 50)
        deff0, neff0 = kish_design_effect_exact(10, 5, Fraction(0))
        self.assertEqual(deff0, Fraction(1))
        self.assertEqual(neff0, Fraction(50))

        deff_half, neff_half = kish_design_effect_exact(10, 5, Fraction(1, 2))
        self.assertEqual(deff_half, Fraction(3))
        self.assertEqual(neff_half, Fraction(50, 3))
        self.assertGreaterEqual(neff_half, Fraction(10))
        self.assertLessEqual(neff_half, Fraction(50))

        deff1, neff1 = kish_design_effect_exact(10, 5, Fraction(1))
        self.assertEqual(deff1, Fraction(5))
        self.assertEqual(neff1, Fraction(10))

    def test_mcshane_whitney_minimax_envelope(self) -> None:
        # 1D metric space with L = 2, training points (0 -> 1), (4 -> 5), query at z = 1 (dists 1, 3)
        env = mcshane_envelope_exact(
            [Fraction(1), Fraction(5)], [Fraction(1), Fraction(3)], Fraction(2)
        )
        # f_lo = max(1 - 2, 5 - 6) = -1; f_hi = min(1 + 2, 5 + 6) = 3; mid = 1; rad = 2 = L * d_min
        self.assertEqual(env.f_lower, Fraction(-1))
        self.assertEqual(env.f_upper, Fraction(3))
        self.assertEqual(env.f_midpoint, Fraction(1))
        self.assertEqual(env.minimax_radius, Fraction(2))
        self.assertLessEqual(env.minimax_radius, env.nearest_neighbor_bound)
        # Every alternative prediction yhat suffers worst-case error >= minimax_radius
        for yhat in [Fraction(-2), Fraction(0), Fraction(1), Fraction(2), Fraction(5)]:
            worst = max(abs(yhat - env.f_lower), abs(yhat - env.f_upper))
            self.assertGreaterEqual(worst, env.minimax_radius)

    def test_loo_leverage_identity_and_mse_optimism(self) -> None:
        y = [Fraction(2), Fraction(5), Fraction(9)]
        y_hat = [Fraction(21, 10), Fraction(46, 10), Fraction(85, 10)]
        h_diag = [Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)]
        loo_res, train_sse, loo_sse = loo_leverage_residuals_exact(y, y_hat, h_diag)
        # Check pointwise inflation factor 1 / (1 - H_ii)
        self.assertEqual(loo_res[0], (y[0] - y_hat[0]) / Fraction(4, 5))
        self.assertEqual(loo_res[1], (y[1] - y_hat[1]) / Fraction(1, 2))
        self.assertEqual(loo_res[2], (y[2] - y_hat[2]) / Fraction(1, 5))
        # High leverage (0.8) inflates squared residual by 25x!
        self.assertGreater(loo_sse, train_sse)

    def test_invalid_inputs_rejected(self) -> None:
        with self.assertRaises(ValueError):
            scaffold_leakage_exact([0, 2], Fraction(1, 2))
        with self.assertRaises(ValueError):
            kish_design_effect_exact(5, 2, Fraction(2))
        with self.assertRaises(ValueError):
            mcshane_envelope_exact(
                [Fraction(0), Fraction(10)], [Fraction(1), Fraction(1)], Fraction(1)
            )
        with self.assertRaises(ValueError):
            loo_leverage_residuals_exact([Fraction(1)], [Fraction(1)], [Fraction(1)])


class IndependentOracleTests(unittest.TestCase):
    def test_collision_rate_matches_assignment_enumeration(self) -> None:
        for sizes in ([1], [2], [3, 1], [2, 2, 1], [1, 1, 1], [4, 3], [5, 2, 1, 1]):
            for f in (Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)):
                self.assertEqual(
                    collision_rate_by_enumeration(sizes, f),
                    scaffold_leakage_exact(sizes, f).p_collision,
                )
        # singletons never collide
        self.assertEqual(collision_rate_by_enumeration([1, 1, 1], Fraction(1, 2)), 0)
        with self.assertRaises(ValueError):
            collision_rate_by_enumeration([8, 8], Fraction(1, 2))

    def test_chebyshev_jensen_and_floor_on_random_size_profiles(self) -> None:
        rng = random.Random(13)
        for _ in range(100):
            sizes = [rng.randint(1, 12) for _ in range(rng.randint(1, 8))]
            f = Fraction(rng.randint(1, 19), 20)
            res = scaffold_leakage_exact(sizes, f)
            self.assertLessEqual(res.p_uniform_cluster, res.p_collision)
            self.assertLessEqual(float(res.p_uniform_cluster), res.jensen_unif_ceiling + 1e-12)
            self.assertGreaterEqual(res.p_collision, res.redundancy_floor)
            mbar = res.mean_scaffold_size
            if mbar.denominator == 1:  # exact (Fraction) Jensen check for integer mean size
                self.assertLessEqual(res.p_uniform_cluster, 1 - (1 - f) ** (int(mbar) - 1))

    def test_design_effect_from_covariance_matrix(self) -> None:
        for g, m in [(1, 1), (1, 4), (3, 1), (3, 4), (5, 3)]:
            for rho in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(1)):
                sigma = Fraction(7, 3)
                var = cluster_mean_variance_exact(g, m, sigma, rho)
                deff, n_eff = kish_design_effect_exact(g, m, rho)
                self.assertEqual(var, sigma * deff / (g * m))
                self.assertEqual(sigma / var, n_eff)
                self.assertLessEqual(g, n_eff)
                self.assertLessEqual(n_eff, g * m)
        # rho = 1 collapses to G independent clusters
        self.assertEqual(kish_design_effect_exact(4, 6, Fraction(1))[1], 4)
        with self.assertRaises(ValueError):
            cluster_mean_variance_exact(2, 2, Fraction(1), Fraction(-1))

    def test_y_randomization_isotropic_ensemble_and_permutation_counterexample(self) -> None:
        # Rademacher labels (+-s, independent): E[y_i y_j] = s^2 delta_ij, so E|Py|^2 = s^2 tr P.
        design = [[Fraction(1), Fraction(k)] for k in (0, 1, 2, 5)]
        hat = hat_matrix_exact(design)
        n = len(design)
        s2 = Fraction(9)
        total = Fraction(0)
        for signs in itertools.product((-1, 1), repeat=n):
            py = [sum(hat[i][j] * signs[j] for j in range(n)) for i in range(n)]
            total += sum(v * v for v in py) * s2 / 2**n
        trace = sum(hat[i][i] for i in range(n))
        self.assertEqual(trace, 2)
        self.assertEqual(total, s2 * trace)
        # idempotent and symmetric
        for i in range(n):
            for j in range(n):
                self.assertEqual(hat[i][j], hat[j][i])
                self.assertEqual(sum(hat[i][k] * hat[k][j] for k in range(n)), hat[i][j])
        # A permutation (Y-scrambling) ensemble of a fixed vector is NOT isotropic: with
        # P = projection on (1, 1, 0, 0)/sqrt 2, E|Py|^2 = s^2 (1 - 1/(n - 1)) != s^2 tr P.
        y = [Fraction(v) for v in (3, -1, -2, 0)]
        s2_emp = sum(v * v for v in y) / 4
        proj = [[Fraction(1, 2), Fraction(1, 2), 0, 0], [Fraction(1, 2), Fraction(1, 2), 0, 0]]
        perms = list(itertools.permutations(range(4)))
        acc = Fraction(0)
        for perm in perms:
            yp = [y[k] for k in perm]
            acc += sum(sum(proj[i][j] * yp[j] for j in range(2)) ** 2 for i in range(2))
        expect_perm = acc / len(perms)
        self.assertEqual(sum(y), 0)
        self.assertNotEqual(expect_perm, s2_emp * 1)
        self.assertEqual(expect_perm, s2_emp * (1 - Fraction(1, 3)))

    def test_mcshane_envelope_against_enumeration_of_lipschitz_functions(self) -> None:
        # Path metric on {0..6}, L = 1, integer data: enumerate ALL integer-valued 1-Lipschitz
        # functions (steps in {-1, 0, 1}) matching the data; pointwise min/max equal the envelopes.
        points = list(range(7))
        data = {1: 2, 5: 3}
        funcs = []
        for start in range(-10, 11):
            for steps in itertools.product((-1, 0, 1), repeat=6):
                vals = [start]
                for s in steps:
                    vals.append(vals[-1] + s)
                if all(vals[i] == v for i, v in data.items()):
                    funcs.append(vals)
        self.assertGreater(len(funcs), 0)
        for z in points:
            env = mcshane_envelope_exact(
                [Fraction(v) for v in data.values()],
                [Fraction(abs(z - i)) for i in data],
                Fraction(1),
            )
            self.assertEqual(min(f[z] for f in funcs), env.f_lower)
            self.assertEqual(max(f[z] for f in funcs), env.f_upper)
            mid = env.f_midpoint
            worst = {max(abs(mid - f[z]) for f in funcs)}
            self.assertEqual(worst, {env.minimax_radius})
            # any other prediction has a strictly larger worst case
            for delta in (Fraction(1, 4), Fraction(-1, 4)):
                alt = max(abs(mid + delta - f[z]) for f in funcs)
                self.assertGreater(alt, env.minimax_radius)

    def test_loo_identity_against_exact_refits(self) -> None:
        rng = random.Random(17)
        for lam in (Fraction(0), Fraction(1, 2), Fraction(3)):
            for _ in range(15):
                n, p = rng.randint(4, 7), rng.randint(1, 3)
                x = [[Fraction(rng.randint(-4, 4)) for _ in range(p)] for _ in range(n)]
                y = [Fraction(rng.randint(-6, 6)) for _ in range(n)]
                try:
                    beta = ridge_fit_exact(x, y, lam)
                    hs = ridge_leverages_exact(x, lam)
                except ValueError:
                    continue  # rank-deficient OLS design
                if any(h == 1 for h in hs):
                    continue
                loo_resid = []
                for i in range(n):
                    try:
                        beta_i = ridge_fit_exact(x, y, lam, drop=i)
                    except ValueError:
                        break
                    loo_resid.append(y[i] - sum(a * b for a, b in zip(x[i], beta_i, strict=True)))
                else:
                    fit = [sum(a * b for a, b in zip(row, beta, strict=True)) for row in x]
                    for i in range(n):
                        self.assertEqual(loo_resid[i], (y[i] - fit[i]) / (1 - hs[i]))
                    if lam > 0:
                        self.assertTrue(all(0 <= h < 1 for h in hs))
                        train = sum((y[i] - fit[i]) ** 2 for i in range(n))
                        self.assertLessEqual(train, sum(r * r for r in loo_resid))

    def test_leverage_one_and_singular_edge_cases(self) -> None:
        # square invertible design: H = I, leverage 1, and the leave-one-out OLS refit is singular
        x = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        self.assertEqual(ridge_leverages_exact(x, Fraction(0)), [1, 1])
        with self.assertRaises(ValueError):
            ridge_fit_exact(x, [Fraction(1), Fraction(2)], Fraction(0), drop=0)
        # ridge regularization keeps leverage strictly below 1 and the refit well-posed
        hs = ridge_leverages_exact(x, Fraction(1))
        self.assertTrue(all(h == Fraction(1, 2) for h in hs))
        ridge_fit_exact(x, [Fraction(1), Fraction(2)], Fraction(1), drop=0)
        with self.assertRaises(ValueError):
            ridge_fit_exact([], [], Fraction(1))
        with self.assertRaises(ValueError):
            ridge_leverages_exact(x, Fraction(-1))
        with self.assertRaises(ValueError):
            hat_matrix_exact([])


if __name__ == "__main__":
    unittest.main()
