import random
import unittest
from fractions import Fraction
from itertools import product
from math import comb, exp, log, sqrt

from solved.noise_confounding import (
    a_noise_limited_ceiling,
    bayes_noise,
    binomial_tv,
    collision_probability,
    constant_feature_loo_law,
    decide_verdict,
    deployed_risk_interval,
    eb_psi,
    eb_unit_halfwidth,
    expected_nn_estimator,
    expected_pair_estimator,
    fit_risk_halfwidth,
    gram,
    hidden_coordinate_laws,
    holdout_breakeven_fraction,
    holdout_halfwidth,
    holdout_risk_interval,
    holdout_transfer_cost,
    kissing_upper_bound,
    loo_ci_constants,
    loo_ci_halfwidth,
    loo_ci_halfwidth_cs,
    loo_ci_halfwidth_cs_sharp,
    loo_errors_primal,
    loo_normal_halfwidth,
    loo_risk,
    loo_risk_interval,
    loo_risk_primal,
    loo_samples_needed,
    loo_stability_term_cs,
    loo_stability_term_cs_sharp,
    marginal,
    matched_pairs,
    max_entry_gap,
    mixture_vs_null,
    nearest_neighbours,
    nn_bounded_difference,
    nn_concentration_slack,
    nn_distance_slack,
    nn_mean_sq_distance,
    nn_residual_variance,
    pair_bias_slack,
    pair_halfwidth,
    pair_l_crit,
    pair_statistics,
    plan_pairs,
    predictable_centres,
    prefix_losses,
    prefix_weights,
    progressive_validation_interval,
    removal_stability,
    replace_stability,
    replicate_identity,
    ridge_fit_primal,
    ridge_loo_residuals_closed,
    ridge_loo_residuals_refit,
    ridge_pred_bound,
    ridge_predict_primal,
    risk_transfer_bound,
    solve,
    split_hoeffding_slack,
    thm_c_bound,
    thm_c_eps,
    total_variation,
    transfer_bound,
)

F = Fraction


def random_bank(rng, n, m):
    return [[rng.choice((-1, 0, 1)) for _ in range(m)] for _ in range(n)]


class RidgeLoo(unittest.TestCase):
    def test_solve(self):
        self.assertEqual(solve([[2, 0], [0, 4]], [1, 1]), [F(1, 2), F(1, 4)])
        self.assertEqual(solve([], []), [])
        with self.assertRaises(ValueError):
            solve([[1, 1], [1, 1]], [1, 2])

    def test_closed_form_matches_refit(self):
        rng = random.Random(1)
        for _ in range(25):
            n, m = rng.randint(2, 6), rng.randint(1, 5)
            k = gram(random_bank(rng, n, m))
            y = [rng.randint(-3, 3) for _ in range(n)]
            mu = F(rng.randint(1, 9), rng.randint(1, 4))
            self.assertEqual(
                ridge_loo_residuals_closed(k, y, mu), ridge_loo_residuals_refit(k, y, mu)
            )

    def test_boundaries(self):
        k = [[F(1), F(1)], [F(1), F(1)]]  # rank one, still fine for mu > 0
        self.assertEqual(len(ridge_loo_residuals_closed(k, [1, 2], 1)), 2)
        with self.assertRaises(ValueError):
            ridge_loo_residuals_closed(k, [1, 2], 0)
        with self.assertRaises(ValueError):
            ridge_loo_residuals_refit(k, [1, 2], -1)
        with self.assertRaises(ValueError):
            ridge_loo_residuals_closed([[F(1)]], [1], 1)  # n = 1
        with self.assertRaises(ValueError):
            ridge_loo_residuals_closed(k, [1], 1)  # size mismatch
        with self.assertRaises(ValueError):
            gram([[]])

    def test_zero_responses_give_zero_risk(self):
        k = gram([[1, 0], [0, 1], [1, 1]])
        self.assertEqual(loo_risk(k, [0, 0, 0], 1), 0)


class ExcessRiskIdentity(unittest.TestCase):
    """Lemma 0 and Proposition E on a finite law, by exact enumeration of all samples."""

    X = (0, 1, 2)
    NOISE = (-1, 1)
    F_STAR = {0: 0, 1: 1, 2: -1}

    def kernels(self):
        a = {0: [1, 0, 1], 1: [0, 1, 1], 2: [1, 1, 0]}
        b = {0: [1, 1, 1, 0], 1: [1, -1, 0, 1], 2: [0, 0, 1, 1]}
        return a, b

    def expected_loo_and_excess(self, bank, mu, n):
        feats = [bank[x] for x in self.X]
        kfull = gram(feats)  # indexed by x
        law = [(x, self.F_STAR[x] + e) for x in self.X for e in self.NOISE]
        pr = F(1, len(law))
        e_loo = F(0)
        for sample in product(law, repeat=n):
            idx = [x for x, _ in sample]
            y = [v for _, v in sample]
            k = [[kfull[a][b] for b in idx] for a in idx]
            e_loo += pr**n * loo_risk(k, y, mu)
        # fit on n-1 points, error against f* in L2(P_X)
        excess = F(0)
        for sample in product(law, repeat=n - 1):
            idx = [x for x, _ in sample]
            y = [v for _, v in sample]
            m = [
                [kfull[a][b] + (mu if i == j else 0) for j, b in enumerate(idx)]
                for i, a in enumerate(idx)
            ]
            alpha = solve(m, y)
            for x in self.X:
                fhat = sum(kfull[x][j] * al for j, al in zip(idx, alpha))
                excess += pr ** (n - 1) * F(1, len(self.X)) * (fhat - self.F_STAR[x]) ** 2
        return e_loo, excess

    def test_lemma0_and_prop_e(self):
        sigma2 = F(1)
        mu = F(1, 2)
        a, b = self.kernels()
        la, ea = self.expected_loo_and_excess(a, mu, 3)
        lb, eb = self.expected_loo_and_excess(b, mu, 3)
        self.assertEqual(la, sigma2 + ea)
        self.assertEqual(lb, sigma2 + eb)
        self.assertEqual(la - lb, ea - eb)  # sigma^2 cancels
        self.assertGreaterEqual(la, sigma2)


class ThmC(unittest.TestCase):
    def test_deterministic_bound_holds(self):
        rng = random.Random(7)
        worst = 0
        for _ in range(40):
            n = rng.randint(3, 6)
            m = rng.randint(2, 6)
            fa = random_bank(rng, n, m)
            fb = [row[:] for row in fa]
            for _ in range(rng.randint(0, 2)):  # perturb a few features
                fb[rng.randrange(n)][rng.randrange(m)] = rng.choice((-1, 0, 1))
            ka, kb = gram(fa), gram(fb)
            eps = max_entry_gap(ka, kb)
            b = 2
            y = [rng.randint(-b, b) for _ in range(n)]
            lam = F(rng.randint(1, 6), 2)
            mu = (n - 1) * lam
            gap = abs(loo_risk(ka, y, mu) - loo_risk(kb, y, mu))
            bound = thm_c_bound(b, 1, lam, eps)
            self.assertLessEqual(gap, bound)
            if bound:
                worst = max(worst, gap / bound)
        self.assertLess(worst, 1)

    def test_zero_gap_and_guards(self):
        self.assertEqual(thm_c_bound(1, 1, 1, 0), 0)
        with self.assertRaises(ValueError):
            thm_c_bound(1, 1, 0, 1)
        with self.assertRaises(ValueError):
            thm_c_eps(1, 0, 5, F(1, 2))
        self.assertGreater(thm_c_eps(1, 10, 20, 0.1), thm_c_eps(1, 1000, 20, 0.1))


class ThmB(unittest.TestCase):
    def test_same_observable_law_different_noise(self):
        h = {0: 0, 1: 2, 2: -1}
        law1, law2 = hidden_coordinate_laws((0, 1, 2), h)
        self.assertAlmostEqual(float(sum(law1.values())), 1.0)
        # banks that see only U observe (U, Y)
        self.assertEqual(marginal(law1, (0, 2)), marginal(law2, (0, 2)))
        # the full law differs
        self.assertNotEqual(law1, law2)
        # Bayes noise given the full input (U, V)
        self.assertEqual(bayes_noise(law1, (0, 1)), 2)
        self.assertEqual(bayes_noise(law2, (0, 1)), 1)
        # the best any (U, Y)-based method can identify is E Var(Y | U) = 2 in both
        self.assertEqual(bayes_noise(law1, (0,)), 2)
        self.assertEqual(bayes_noise(law2, (0,)), 2)

    def test_single_u_value(self):
        law1, law2 = hidden_coordinate_laws((5,), {5: 0})
        self.assertEqual(marginal(law1, (0, 2)), marginal(law2, (0, 2)))


class ThmA(unittest.TestCase):
    def test_tv_at_most_collision_probability(self):
        for m_cells, n in [(1, 1), (2, 2), (3, 2), (4, 3), (3, 3), (5, 2)]:
            for q in (F(1), F(3, 4), F(1, 2)):
                null, mix = mixture_vs_null(m_cells, n, q)
                self.assertEqual(sum(null.values()), 1)
                self.assertEqual(sum(mix.values()), 1)
                tv = total_variation(null, mix)
                self.assertLessEqual(tv, collision_probability(m_cells, n))
                # on the event "all cells distinct" the two laws coincide
                for key in null:
                    cells = [c for c, _ in key]
                    if len(set(cells)) == n:
                        self.assertEqual(null[key], mix[key])

    def test_q_half_means_no_difference(self):
        null, mix = mixture_vs_null(3, 3, F(1, 2))
        self.assertEqual(null, mix)

    def test_detectable_when_collisions_certain(self):
        # one cell, n = 2, q = 1: the two labels agree surely under the mixture
        null, mix = mixture_vs_null(1, 2, F(1))
        self.assertGreater(total_variation(null, mix), 0)
        self.assertEqual(collision_probability(1, 2), 1)

    def test_collision_probability(self):
        self.assertEqual(collision_probability(10, 0), 0)
        self.assertEqual(collision_probability(10, 1), 0)
        self.assertEqual(collision_probability(10, 11), 1)
        self.assertEqual(collision_probability(2, 2), F(1, 2))
        with self.assertRaises(ValueError):
            collision_probability(0, 1)


class NearestNeighbour(unittest.TestCase):
    def test_edge_cases(self):
        with self.assertRaises(ValueError):
            nn_residual_variance([(0,)], [1])
        with self.assertRaises(ValueError):
            nn_residual_variance([(0,), (1,)], [1])
        with self.assertRaises(ValueError):
            nearest_neighbours([(0,), (1, 2)])
        # n = 2: each is the other's neighbour
        self.assertEqual(nn_residual_variance([(0,), (5,)], [1, 3]), F(2))
        # constant X: ties go to the lowest other index
        self.assertEqual(nearest_neighbours([(1,)] * 4), [1, 0, 0, 0])
        # duplicates with equal labels: zero
        self.assertEqual(nn_residual_variance([(1,), (1,), (1,)], [2, 2, 2]), 0)
        # tie in distance: lowest index wins
        self.assertEqual(nearest_neighbours([(0,), (-1,), (1,)])[0], 1)
        self.assertEqual(nn_mean_sq_distance([(0,), (3,)]), 9)

    def test_known_value(self):
        xs = [(0,), (1,), (10,)]
        ys = [0, 1, 4]
        # N = [1, 0, 1]; sum sq = 1 + 1 + 9 = 11; /6
        self.assertEqual(nn_residual_variance(xs, ys), F(11, 6))

    def test_expectation_identity_with_ties(self):
        # X on a grid with ties and duplicates; homoscedastic mean-zero noise
        grids = [
            [((0,), 0), ((1,), 2), ((2,), -1)],
            [((0, 0), 1), ((0, 1), 0), ((1, 0), 0), ((1, 1), 3)],
        ]
        for grid in grids:
            pts = [(x, f, (-1, 0, 1)) for x, f in grid]
            for n in (2, 3):
                est, sigma2, gap = expected_nn_estimator(pts, n)
                self.assertEqual(est, sigma2 + gap)
                self.assertGreaterEqual(est, sigma2)

    def test_constant_target_is_unbiased(self):
        pts = [((i,), 7, (-2, 2)) for i in range(3)]
        est, sigma2, gap = expected_nn_estimator(pts, 3)
        self.assertEqual(gap, 0)
        self.assertEqual(est, sigma2)

    def test_heteroscedastic_rejected(self):
        with self.assertRaises(ValueError):
            expected_nn_estimator([((0,), 0, (-1, 1)), ((1,), 0, (-2, 2))], 2)
        with self.assertRaises(ValueError):
            expected_nn_estimator([((0,), 0, (0, 1))], 2)

    def test_bounded_difference_distinct_points(self):
        rng = random.Random(3)
        for d in (1, 2, 3):
            for _ in range(150):
                n = rng.randint(2, 9)
                grid = list(product(range(4), repeat=d))
                xs = rng.sample(grid, min(n, len(grid)))
                n = len(xs)
                if n < 2:
                    continue
                ys = [rng.randint(0, 2) for _ in range(n)]
                base = nn_residual_variance(xs, ys)
                k = rng.randrange(n)
                free = [g for g in grid if g not in xs]
                if not free:
                    continue
                xs2 = list(xs)
                xs2[k] = rng.choice(free)
                ys2 = list(ys)
                ys2[k] = rng.randint(0, 2)
                diff = abs(nn_residual_variance(xs2, ys2) - base)
                self.assertLessEqual(diff, nn_bounded_difference(n, d, 2))

    def test_bounded_difference_fails_with_duplicates(self):
        n = 12
        xs = [(0,)] * n
        ys = [0] * n
        ys2 = list(ys)
        ys2[0] = 1  # point 0 is every other point's neighbour
        diff = nn_residual_variance(xs, ys2) - nn_residual_variance(xs, ys)
        self.assertGreater(diff, nn_bounded_difference(n, 1, 1))

    def test_slack_formulas(self):
        self.assertEqual(kissing_upper_bound(2), 6)
        self.assertEqual(kissing_upper_bound(5), 3**5)
        with self.assertRaises(ValueError):
            kissing_upper_bound(0)
        s1 = nn_concentration_slack(100, 2, 2, 0.05)
        s2 = nn_concentration_slack(400, 2, 2, 0.05)
        self.assertAlmostEqual(s1 / s2, 2.0)
        self.assertLess(nn_concentration_slack(100, 2, 2, 0.5), s1)
        with self.assertRaises(ValueError):
            nn_concentration_slack(1, 2, 2, 0.05)
        with self.assertRaises(ValueError):
            nn_concentration_slack(10, 2, 2, 1)
        self.assertGreater(
            split_hoeffding_slack(1, 50, 100, 0.05), split_hoeffding_slack(1, 50, 1, 0.05)
        )
        with self.assertRaises(ValueError):
            split_hoeffding_slack(1, 0, 1, 0.05)
        # D has bounded difference (1 + 2 gamma) Delta^2 / n, so its slack is 2x the sigma-hat one at R = Delta
        self.assertAlmostEqual(
            nn_distance_slack(100, 2, 2, 0.05), 2 * nn_concentration_slack(100, 2, 2, 0.05)
        )
        with self.assertRaises(ValueError):
            nn_distance_slack(1, 2, 1, 0.1)


class MatchedPairs(unittest.TestCase):
    def test_pairing_is_disjoint_and_depends_on_x_only(self):
        rng = random.Random(5)
        for _ in range(30):
            n = rng.randint(2, 9)
            xs = [(rng.randint(0, 4), rng.randint(0, 4)) for _ in range(n)]  # many ties/duplicates
            pairs = matched_pairs(xs)
            used = [i for a, b, _ in pairs for i in (a, b)]
            self.assertEqual(len(used), len(set(used)))
            self.assertEqual(len(pairs), n // 2)
            q1, _ = pair_statistics(xs, [rng.randint(0, 3) for _ in range(n)])
            q2, _ = pair_statistics(xs, [rng.randint(0, 3) for _ in range(n)])
            self.assertEqual(len(q1), len(q2))
            self.assertEqual(matched_pairs(xs), pairs)

    def test_edge_cases(self):
        self.assertEqual(matched_pairs([(0,), (3,)]), [(0, 1, 9)])
        self.assertEqual(len(matched_pairs([(0,), (1,), (5,)])), 1)  # odd: one point unmatched
        self.assertEqual(matched_pairs([(1,)] * 4)[0][2], 0)  # duplicates allowed
        with self.assertRaises(ValueError):
            matched_pairs([(0,)])
        with self.assertRaises(ValueError):
            matched_pairs([(0,), (1, 2)])
        with self.assertRaises(ValueError):
            pair_statistics([(0,), (1,)], [1])

    def test_slack_and_lcrit_are_inverse(self):
        rho2 = [F(1, 4), F(1, 9), F(0), F(2)]
        budget = F(1, 10)
        lc = pair_l_crit(rho2, budget)
        self.assertAlmostEqual(
            float(pair_bias_slack(rho2, F(lc).limit_denominator(10**9))), float(budget), places=6
        )
        self.assertEqual(pair_l_crit([F(0), F(0)], budget), float("inf"))
        self.assertEqual(pair_bias_slack(rho2, 0), 0)
        with self.assertRaises(ValueError):
            pair_l_crit([], budget)
        with self.assertRaises(ValueError):
            pair_bias_slack(rho2, -1)

    def test_conditional_mean_and_hoeffding_tail_exact(self):
        # fixed inputs and pairing; homoscedastic noise on {-1, 0, 1}
        noise = (-1, 0, 1)
        sigma2 = F(2, 3)
        fs = [(F(0), F(1, 2)), (F(1), F(1)), (F(-1), F(1, 4))]
        mean, law = expected_pair_estimator(fs, noise)
        k = len(fs)
        self.assertEqual(mean, sigma2 + sum((a - b) ** 2 for a, b in fs) / (2 * k))
        self.assertEqual(sum(law.values()), 1)
        fvals = [v for pr in fs for v in pr]
        y_range = (max(fvals) + 1) - (min(fvals) - 1)
        for delta in (0.5, 0.2, 0.05, 0.01):
            t = pair_halfwidth(k, y_range, delta)
            lower_tail = sum(p for v, p in law.items() if float(v) < float(mean) - t)
            upper_tail = sum(p for v, p in law.items() if float(v) > float(mean) + t)
            self.assertLessEqual(float(lower_tail), delta)
            self.assertLessEqual(float(upper_tail), delta)
        # sigma^2 <= mean always, and the lower certificate qbar - t - S_L is below sigma^2 when L is valid
        self.assertGreaterEqual(mean, sigma2)
        with self.assertRaises(ValueError):
            expected_pair_estimator(fs, (0, 1))

    def test_pair_halfwidth_guards(self):
        with self.assertRaises(ValueError):
            pair_halfwidth(0, 1, 0.1)
        with self.assertRaises(ValueError):
            pair_halfwidth(3, 1, 1.0)
        self.assertAlmostEqual(pair_halfwidth(100, 2, 0.05) / pair_halfwidth(400, 2, 0.05), 2.0)


class ReplicatesAndDecision(unittest.TestCase):
    def test_replicate_identity_and_representation_loss(self):
        # items 0..3 with distinct regression values; the model sees only the parity of the item
        item_f = {0: 0, 1: 2, 2: 0, 3: -2}
        noise = (-1, 1)
        eq, var_i, var_x = replicate_identity(item_f, noise, lambda i: i % 2)
        self.assertEqual(eq, var_i)  # E q = E Var(Y | I)
        self.assertEqual(var_i, 1)
        self.assertGreater(var_x, var_i)  # coarse representation: sigma_X^2 >= sigma_I^2
        eq2, var_i2, var_x2 = replicate_identity(item_f, noise, lambda i: i)
        self.assertEqual((eq2, var_i2, var_x2), (1, 1, 1))  # injective representation
        with self.assertRaises(ValueError):
            replicate_identity(item_f, (0, 1), lambda i: i)

    def test_plan_pairs(self):
        self.assertEqual(plan_pairs(0.2), 193)  # Gaussian noise, 95%, relative half-width 0.2
        self.assertLess(plan_pairs(0.2, kurtosis=1.0), plan_pairs(0.2))
        self.assertGreater(plan_pairs(0.1), 3 * plan_pairs(0.2))
        # Var(q) = sigma^4 (kappa + 1) / 2, exactly, for Rademacher noise (kappa = 1): q in {0, 2}
        _, law = expected_pair_estimator([(0, 0)], (-1, 1))
        mean = sum(v * p for v, p in law.items())
        var = sum(v * v * p for v, p in law.items()) - mean**2
        self.assertEqual((mean, var), (1, 1))
        for bad in ((0, 3.0, 0.95), (0.2, 0.5, 0.95), (0.2, 3.0, 1.0)):
            with self.assertRaises(ValueError):
                plan_pairs(bad[0], bad[1], bad[2])
        with self.assertRaises(ValueError):
            plan_pairs(0.2, relative=False)

    def test_decision_table(self):
        self.assertEqual(decide_verdict(0.5, 0.6, 0.2, 0.0, 0.1), "misspecified")
        self.assertEqual(decide_verdict(0.30, 0.34, 0.5, 0.25, 0.1), "noise_limited")
        self.assertEqual(decide_verdict(0.30, 0.50, 0.5, 0.25, 0.1), "undetermined")
        # without a lower bound on sigma^2, noise_limited needs the risk itself below tau
        self.assertEqual(decide_verdict(0.01, 0.04, 0.1, 0.0, 0.05), "noise_limited")
        self.assertEqual(decide_verdict(0.20, 0.30, 0.2, 0.0, 0.05), "undetermined")
        self.assertEqual(decide_verdict(0.9, 0.9, 0.1, 0.8, 0.1), "inconsistent")
        with self.assertRaises(ValueError):
            decide_verdict(0, 0, 0, -1, 0.1)

    def test_theorem_a_ceiling_and_hoeffding_step(self):
        c = a_noise_limited_ceiling(10, 10_000)
        self.assertLess(c, 0.01)
        self.assertGreater(a_noise_limited_ceiling(100, 10_000), c)
        with self.assertRaises(ValueError):
            a_noise_limited_ceiling(5, 5)
        # exact binomial tail used in the proof: P(Bin(u, 1/2) < u/4) <= exp(-u/8)
        from math import comb, exp

        for u in range(1, 60):
            tail = sum(comb(u, j) for j in range(u + 1) if j < u / 4) / 2**u
            self.assertLessEqual(tail, exp(-u / 8))


if __name__ == "__main__":
    unittest.main()


# ------------------------------------------------ Result L1: finite-sample LOO risk interval


def random_ridge_instance(rng, n, m, b, c0=F(0), grid=4):
    """Rational features, labels within ``b`` of ``c0``, and the exact ``kappa = max |phi|^2``."""
    feats = [[F(rng.randint(-grid, grid), grid) for _ in range(m)] for _ in range(n)]
    ys = [c0 + b * F(rng.randint(-2, 2), 2) for _ in range(n)]
    return feats, ys


def kappa_of(feats):
    return max(sum(v * v for v in f) for f in feats) or F(1)


def sup_pred_gap(w1, w2, pool):
    return max(abs(sum(p * (a - c) for p, a, c in zip(f, w1, w2))) for f in pool)


class LooRiskInterval(unittest.TestCase):
    def test_primal_loo_matches_kernel_loo(self):
        rng = random.Random(7)
        for _ in range(15):
            n, m = rng.randint(2, 5), rng.randint(1, 3)
            feats, ys = random_ridge_instance(rng, n, m, F(1))
            lam = F(rng.randint(1, 6), rng.randint(1, 4))
            k = [[sum(p * q for p, q in zip(f, g)) for g in feats] for f in feats]
            self.assertEqual(loo_risk_primal(feats, ys, lam), loo_risk(k, ys, (n - 1) * lam))

    def test_norm_and_prediction_bounds(self):
        rng = random.Random(8)
        for _ in range(60):
            n, m = rng.randint(1, 5), rng.randint(1, 3)
            b = F(rng.randint(1, 3), 2)
            c0 = F(rng.randint(-2, 2))
            feats, ys = random_ridge_instance(rng, n, m, b, c0)
            kappa, lam = kappa_of(feats), F(rng.randint(1, 8), rng.randint(1, 8))
            w = ridge_fit_primal(feats, ys, lam, c0)
            self.assertLessEqual(sum(v * v for v in w), b * b / (4 * lam))
            fbound = ridge_pred_bound(2 * float(b), float(kappa), float(lam))
            for f in feats:
                self.assertLessEqual(abs(float(sum(p * v for p, v in zip(f, w)))), fbound + 1e-12)

    def test_replace_stability_random_and_adversarial(self):
        rng = random.Random(9)
        worst = 0.0
        for trial in range(120):
            n, m = rng.randint(1, 4), rng.randint(1, 3)
            b = F(1, 2)
            feats, ys = random_ridge_instance(rng, n + 1, m, b)
            lam = F(rng.randint(1, 8), rng.randint(2, 40))
            if trial % 3 == 0:  # adversarial: aligned unit-ish features, extreme labels
                feats = [[F(1) if i == 0 else F(0) for i in range(m)] for _ in range(n + 1)]
                feats[-1] = [-v for v in feats[-1]]
                ys = [b] * n + [-b]
            kappa = kappa_of(feats)
            pool = feats
            k = rng.randrange(n)
            a, a2 = feats[:n], list(feats[:n])
            ya, ya2 = ys[:n], list(ys[:n])
            a2[k], ya2[k] = feats[n], ys[n]
            w1 = ridge_fit_primal(a, ya, lam)
            w2 = ridge_fit_primal(a2, ya2, lam)
            gap = float(sup_pred_gap(w1, w2, pool))
            bound = replace_stability(n, 1.0, float(kappa), float(lam))
            self.assertLessEqual(gap, bound + 1e-12)
            worst = max(worst, gap / bound)
        self.assertGreater(worst, 0.1)  # the check is not vacuous: the bound is within a factor 10

    def test_removal_stability(self):
        rng = random.Random(10)
        for _ in range(100):
            n, m = rng.randint(1, 5), rng.randint(1, 3)
            feats, ys = random_ridge_instance(rng, n + 1, m, F(1, 2))
            lam = F(rng.randint(1, 8), rng.randint(2, 40))
            kappa = kappa_of(feats)
            w_big = ridge_fit_primal(feats, ys, lam)
            w_small = ridge_fit_primal(feats[:n], ys[:n], lam)
            gap = float(sup_pred_gap(w_big, w_small, feats))
            self.assertLessEqual(gap, removal_stability(n, 1.0, float(kappa), float(lam)) + 1e-12)

    def test_loo_bounded_difference_every_replacement(self):
        rng = random.Random(11)
        for clip in (True, False):
            for _ in range(8):
                n, m = rng.randint(2, 4), rng.randint(1, 2)
                b = F(1, 2)
                c0 = F(rng.randint(-1, 1), 2)
                feats, ys = random_ridge_instance(rng, n + 3, m, b, c0)
                kappa = kappa_of(feats)
                lam = F(rng.randint(1, 4), rng.randint(2, 6))
                cst = loo_ci_constants(1.0, float(kappa), float(lam), clip)
                cb = (cst["B"] + cst["Q"]) / n
                clipb = b if clip else None
                base = loo_risk_primal(feats[:n], ys[:n], lam, c0, clipb)
                for k in range(n):
                    for r in range(n, n + 3):  # replace point k by point r
                        f2, y2 = feats[:n], ys[:n]
                        f2 = list(f2)
                        y2 = list(y2)
                        f2[k], y2[k] = feats[r], ys[r]
                        diff = abs(float(loo_risk_primal(f2, y2, lam, c0, clipb) - base))
                        self.assertLessEqual(diff, cb + 1e-12)
                        self.assertLessEqual(float(base), cst["B"] + 1e-12)

    def test_exact_law_enumeration_which_risk_and_tails(self):
        # Finite law: 2 inputs x 2 labels, with exact enumeration of all samples of size 3.
        b, c0, lam = F(1, 2), F(1, 4), F(1, 2)
        phis = {0: [F(1), F(0)], 1: [F(1, 2), F(1, 2)]}
        atoms = [(0, c0 - b), (0, c0 + b), (1, c0 - b), (1, c0 + b)]
        probs = [F(1, 8), F(3, 8), F(2, 8), F(2, 8)]
        kappa = max(sum(v * v for v in f) for f in phis.values())
        n = 3
        for clip in (True, False):
            clipb = b if clip else None
            cst = loo_ci_constants(1.0, float(kappa), float(lam), clip)

            def fit_risk(sample):
                w = ridge_fit_primal([phis[x] for x, _ in sample], [y for _, y in sample], lam, c0)
                return sum(
                    p * (y - ridge_predict_primal(w, phis[x], c0, clipb)) ** 2
                    for (x, y), p in zip(atoms, probs)
                )

            idx = range(len(atoms))
            loo, d_stat, mass = [], [], []
            for combo in product(idx, repeat=n):
                sample = [atoms[i] for i in combo]
                pr = F(1)
                for i in combo:
                    pr *= probs[i]
                feats = [phis[x] for x, _ in sample]
                ys = [y for _, y in sample]
                lhat = loo_risk_primal(feats, ys, lam, c0, clipb)
                loo.append(lhat)
                d_stat.append(fit_risk(sample) - lhat)
                mass.append(pr)
            self.assertEqual(sum(mass), 1)
            mean_loo = sum(p * v for p, v in zip(mass, loo))
            # E LOO_3 equals the expected risk of the fit on 2 points (which risk is covered).
            rbar2 = F(0)
            for combo in product(idx, repeat=n - 1):
                pr = F(1)
                for i in combo:
                    pr *= probs[i]
                rbar2 += pr * fit_risk([atoms[i] for i in combo])
            self.assertEqual(mean_loo, rbar2)
            # two-sided tail of Result L1 (valid, extremely loose here)
            for t in (0.0, 0.01, 0.05, 0.1, 0.2, 0.4):
                tail = float(sum(p for p, v in zip(mass, loo) if abs(float(v - mean_loo)) >= t))
                self.assertLessEqual(
                    tail, min(1.0, 2 * exp(-2 * n * t * t / (cst["B"] + cst["Q"]) ** 2)) + 1e-12
                )
            # the random risk of the fit on all n points: mean of D within the removal bound,
            # tail with the (B + 2Q) constant.
            mean_d = sum(p * v for p, v in zip(mass, d_stat))
            shift = cst["sigma_g"] * removal_stability(n - 1, 1.0, float(kappa), float(lam))
            self.assertLessEqual(abs(float(mean_d)), shift + 1e-12)
            for t in (0.0, 0.05, 0.1, 0.3):
                tail = float(sum(p for p, v in zip(mass, d_stat) if abs(float(v - mean_d)) >= t))
                bound = 2 * exp(-2 * n * t * t / (cst["B"] + 2 * cst["Q"]) ** 2)
                self.assertLessEqual(tail, min(1.0, bound) + 1e-12)

    def test_halfwidth_formulas_guards_and_inverse(self):
        c = loo_ci_constants(1.0, 1.0, 1.0, True)
        self.assertAlmostEqual(c["B"], 1.0)
        self.assertAlmostEqual(c["F"], 0.25)
        self.assertAlmostEqual(c["Q"], 2 * 1.0 * 2 * (0.25 + 0.5) / 1.0)
        n, delta = 1000, 0.05
        self.assertAlmostEqual(
            loo_ci_halfwidth(n, 1.0, 1.0, 1.0, delta), (c["B"] + c["Q"]) * sqrt(log(40) / (2 * n))
        )
        cu = loo_ci_constants(1.0, 1.0, 1.0, False)
        self.assertAlmostEqual(cu["M"], cu["F"])
        self.assertLess(cu["B"], c["B"])  # F < b here, so the unclipped loss range is smaller
        # scaling: at fixed kappa and lam the half-width is homogeneous of degree 2 in R.
        self.assertAlmostEqual(
            loo_ci_halfwidth(n, 2.0, 1.0, 1.0, delta), 4 * loo_ci_halfwidth(n, 1.0, 1.0, 1.0, delta)
        )
        # monotone in n, delta, lam; inverse
        self.assertGreater(
            loo_ci_halfwidth(100, 1.0, 1.0, 0.5, 0.05), loo_ci_halfwidth(400, 1.0, 1.0, 0.5, 0.05)
        )
        self.assertGreater(
            loo_ci_halfwidth(100, 1.0, 1.0, 0.5, 0.01), loo_ci_halfwidth(100, 1.0, 1.0, 0.5, 0.1)
        )
        self.assertGreater(
            loo_ci_halfwidth(100, 1.0, 1.0, 0.1, 0.05), loo_ci_halfwidth(100, 1.0, 1.0, 1.0, 0.05)
        )
        for target in (0.3, 0.05):
            need = loo_samples_needed(target, 1.0, 1.0, 1.0, 0.05)
            self.assertLessEqual(loo_ci_halfwidth(need, 1.0, 1.0, 1.0, 0.05), target)
            self.assertGreater(loo_ci_halfwidth(need - 1, 1.0, 1.0, 1.0, 0.05), target)
        lo, hi = loo_risk_interval(0.2, 10, 1.0, 1.0, 1.0, 0.05)
        self.assertEqual((lo, hi), (0.0, 1.0))  # vacuous at n = 10, clipped to [0, B]
        lo, hi = loo_risk_interval(0.2, 10**6, 1.0, 1.0, 1.0, 0.05)
        self.assertAlmostEqual(hi - lo, 2 * loo_ci_halfwidth(10**6, 1.0, 1.0, 1.0, 0.05))
        for bad in (
            lambda: loo_ci_halfwidth(1, 1.0, 1.0, 1.0, 0.05),
            lambda: loo_ci_halfwidth(10, 1.0, 1.0, 0.0, 0.05),
            lambda: loo_ci_halfwidth(10, 1.0, 1.0, 1.0, 1.0),
            lambda: loo_ci_halfwidth(10, 0.0, 1.0, 1.0, 0.5),
            lambda: replace_stability(0, 1.0, 1.0, 1.0),
            lambda: removal_stability(0, 1.0, 1.0, 1.0),
            lambda: ridge_fit_primal([[1]], [1], 0),
            lambda: ridge_fit_primal([], [], 1),
            lambda: loo_errors_primal([[1]], [1], 1),
            lambda: loo_samples_needed(0, 1.0, 1.0, 1.0, 0.05),
            lambda: fit_risk_halfwidth(1, 1.0, 1.0, 1.0, 0.05),
        ):
            with self.assertRaises(ValueError):
                bad()

    def test_n_equals_two_edge(self):
        feats, ys = [[F(1), F(0)], [F(0), F(1)]], [F(1, 2), F(-1, 2)]
        errs = loo_errors_primal(feats, ys, F(1, 2))
        self.assertEqual(len(errs), 2)
        # the fit on one point (N = 1) predicts phi(x_i) . w with w = phi_j y_j / (phi_j^2 + lam)
        w = ridge_fit_primal([feats[1]], [ys[1]], F(1, 2))
        self.assertEqual(w, [F(0), F(-1, 2) / F(3, 2)])
        self.assertEqual(errs[0], ys[0] ** 2)  # orthogonal features: prediction at x_0 is 0

    def test_holdout_tradeoff(self):
        n, delta = 10**7, 0.05
        for lam in (1.0, 0.3, 0.05):
            rho = holdout_breakeven_fraction(1.0, 1.0, lam)
            h_loo = loo_ci_halfwidth(n, 1.0, 1.0, lam, delta)
            # exact algebra: holdout of fraction rho has the LOO half-width at rho = rho*
            self.assertAlmostEqual(holdout_halfwidth(rho * n, 1.0, delta), h_loo, places=12)
            self.assertLess(holdout_halfwidth(2 * rho * n, 1.0, delta), h_loo)
            self.assertGreater(holdout_halfwidth(0.5 * rho * n, 1.0, delta), h_loo)
        # the refit-transfer bound for an n_train-point sub-fit is a sum of removal steps
        cst = loo_ci_constants(1.0, 1.0, 0.5, True)
        got = holdout_transfer_cost(100, 80, 1.0, 1.0, 0.5)
        want = cst["sigma_g"] * sum(removal_stability(k, 1.0, 1.0, 0.5) for k in range(80, 100))
        self.assertAlmostEqual(got, want)
        self.assertEqual(holdout_transfer_cost(100, 100, 1.0, 1.0, 0.5), 0.0)
        # a fixed fraction: the transfer cost does not vanish with n (about ln(1/(1-rho)) * const)
        c1 = holdout_transfer_cost(1000, 800, 1.0, 1.0, 0.5)
        c2 = holdout_transfer_cost(100000, 80000, 1.0, 1.0, 0.5)
        self.assertAlmostEqual(c1 / c2, 1.0, delta=0.02)
        with self.assertRaises(ValueError):
            holdout_transfer_cost(10, 11, 1.0, 1.0, 1.0)
        with self.assertRaises(ValueError):
            holdout_halfwidth(0, 1.0, 0.05)

    def test_holdout_interval_exact_hoeffding_coverage(self):
        # Exact binomial check of the Hoeffding half-width for Bernoulli(p) losses (range R^2 = 1):
        # the exact coverage of [mean - h, mean + h] is at least 1 - delta.
        from math import comb

        n_test, delta = 40, 0.1
        h = holdout_halfwidth(n_test, 1.0, delta)
        for p in (F(1, 10), F(1, 2), F(9, 10)):
            cover = sum(
                comb(n_test, k) * p**k * (1 - p) ** (n_test - k)
                for k in range(n_test + 1)
                if abs(k / n_test - float(p)) <= h
            )
            self.assertGreaterEqual(float(cover), 1 - delta)
        lo, hi = holdout_risk_interval(0.3, n_test, 1.0, delta)
        self.assertAlmostEqual(hi - lo, 2 * h)
        self.assertEqual(holdout_risk_interval(0.0, 1, 1.0, 0.5)[0], 0.0)
        self.assertEqual(holdout_risk_interval(1.0, 1, 1.0, 0.5)[1], 1.0)
        with self.assertRaises(ValueError):
            holdout_risk_interval(-0.1, 10, 1.0, 0.1)

    def test_transfer_bound_holds_on_random_chains(self):
        rng = random.Random(12)
        for _ in range(20):
            n, m = rng.randint(3, 6), rng.randint(1, 3)
            b = F(1, 2)
            feats, ys = random_ridge_instance(rng, n + 2, m, b)
            kappa = kappa_of(feats)
            lam = F(rng.randint(1, 8), rng.randint(2, 20))
            n_train = rng.randint(1, n - 1)
            w_all = ridge_fit_primal(feats[:n], ys[:n], lam)
            w_sub = ridge_fit_primal(feats[:n_train], ys[:n_train], lam)
            gap = float(sup_pred_gap(w_all, w_sub, feats))
            budget = sum(
                removal_stability(k, 1.0, float(kappa), float(lam)) for k in range(n_train, n)
            )
            self.assertLessEqual(gap, budget + 1e-12)

    def test_comparison_with_normal_approximation(self):
        # the normal interval is narrower than any finite-sample bound; quantify the gap.
        n, delta = 1000, 0.05
        h_norm = loo_normal_halfwidth(0.1, n, delta)
        self.assertAlmostEqual(h_norm, 1.959963984540054 * 0.1 / sqrt(n))
        ratios = [
            loo_ci_halfwidth(n, 1.0, 1.0, lam, delta) / h_norm for lam in (1.0, 0.3, 0.1, 0.01)
        ]
        self.assertTrue(all(r > 20 for r in ratios))
        self.assertEqual(ratios, sorted(ratios))
        # for lam <= 0.1 the rigorous interval is wider than the range [0, R^2] at n = 1000.
        self.assertGreater(loo_ci_halfwidth(n, 1.0, 1.0, 0.1, delta), 1.0)
        self.assertLess(loo_ci_halfwidth(n, 1.0, 1.0, 1.0, delta), 0.2)
        # fit-risk interval is wider than the LOO-risk interval
        self.assertGreater(
            fit_risk_halfwidth(n, 1.0, 1.0, 1.0, delta), loo_ci_halfwidth(n, 1.0, 1.0, 1.0, delta)
        )
        with self.assertRaises(ValueError):
            loo_normal_halfwidth(-1.0, n, delta)


class LooRiskSharper(unittest.TestCase):
    """Result L2: Cauchy-Schwarz stability term and progressive validation (empirical Bernstein)."""

    def test_cs_stability_is_never_worse_than_needed_and_beats_l1_for_small_lam(self):
        for lam in (1.0, 0.3, 0.1, 0.01):
            c = loo_ci_constants(1.0, 1.0, lam)
            q_cs = loo_stability_term_cs(1000, 1.0, 1.0, lam)
            if lam <= 0.3:
                self.assertLess(q_cs, c["Q"])
            self.assertLessEqual(
                loo_ci_halfwidth_cs(1000, 1.0, 1.0, lam, 0.05),
                loo_ci_halfwidth(1000, 1.0, 1.0, lam, 0.05),
            )
        with self.assertRaises(ValueError):
            loo_stability_term_cs(1, 1.0, 1.0, 0.1)

    def test_cs_bounded_difference_random_and_adversarial(self):
        # exact Fractions: replacing one of n points changes LOO_n by at most (B + Q_cs)/n,
        # with B = R^2 (clipped predictions).
        rng = random.Random(21)
        worst = 0.0
        for trial in range(150):
            n, m = rng.randint(3, 6), rng.randint(1, 3)
            b = F(1, 2)
            feats, ys = random_ridge_instance(rng, n, m, b)
            lam = F(rng.randint(1, 8), rng.randint(2, 60))
            f2, y2 = [list(f) for f in feats], list(ys)
            k = rng.randrange(n)
            f2[k] = [F(rng.randint(-4, 4), 4) for _ in range(m)]
            y2[k] = b * F(rng.randint(-2, 2), 2)
            if trial % 3 == 0:  # adversarial: aligned features, opposite extreme labels
                feats = [[F(1)] + [F(0)] * (m - 1) for _ in range(n)]
                f2 = [list(f) for f in feats]
                ys = [b] * n
                y2 = list(ys)
                f2[k], y2[k] = [-v for v in feats[k]], -b
            kappa = max(kappa_of(feats), kappa_of(f2))
            c0 = F(0)
            d = abs(
                loo_risk_primal(feats, ys, lam, c0, clip_b=b)
                - loo_risk_primal(f2, y2, lam, c0, clip_b=b)
            )
            bound = (1.0 + loo_stability_term_cs(n, 1.0, float(kappa), float(lam))) / n
            self.assertLessEqual(float(d), bound + 1e-12)
            worst = max(worst, float(d) / bound)
        self.assertGreater(worst, 0.001)

    def test_cs_per_point_change_sum(self):
        # the intermediate inequality: sum_j |phi_j . (w_{-j} - w'_{-j})| over j != k
        # is at most (1 + kappa/(N lam)) 2 (F + b) sqrt(kappa/lam), N = n - 1.
        rng = random.Random(22)
        for _ in range(80):
            n, m = rng.randint(3, 6), rng.randint(1, 3)
            b = F(1, 2)
            feats, ys = random_ridge_instance(rng, n, m, b)
            lam = F(rng.randint(1, 8), rng.randint(2, 60))
            f2, y2 = [list(f) for f in feats], list(ys)
            k = rng.randrange(n)
            f2[k] = [F(rng.randint(-4, 4), 4) for _ in range(m)]
            y2[k] = b * F(rng.randint(-2, 2), 2)
            kappa = float(max(kappa_of(feats), kappa_of(f2)))
            total = 0.0
            for j in range(n):
                if j == k:
                    continue
                keep = [i for i in range(n) if i != j]
                w1 = ridge_fit_primal([feats[i] for i in keep], [ys[i] for i in keep], lam)
                w2 = ridge_fit_primal([f2[i] for i in keep], [y2[i] for i in keep], lam)
                total += abs(float(sum(p * (u - v) for p, u, v in zip(feats[j], w1, w2))))
            fb = ridge_pred_bound(1.0, kappa, float(lam))
            bound = (1 + kappa / ((n - 1) * float(lam))) * 2 * (fb + 0.5) * sqrt(kappa / float(lam))
            self.assertLessEqual(total, bound + 1e-12)

    def test_scalar_inequality_behind_empirical_bernstein(self):
        # exp(l x - psi(l) x^2) <= 1 + l x for x >= -1, 0 <= l < 1 (proved in PROOF.md, L2 (ii)).
        for lam in (0.01, 0.1, 0.3, 0.5, 0.8, 0.95, 0.999):
            for i in range(-1000, 4001):
                x = i / 1000
                self.assertLessEqual(
                    exp(lam * x - eb_psi(lam) * x * x), 1 + lam * x + 1e-12, (lam, x)
                )

    def test_supermartingale_by_exact_enumeration(self):
        # i.i.d. sample from a finite law; prefix ridge fits; M = exp(l sum (Y - mu) - psi sum (Y - m)^2)
        # has expectation <= 1 (exact sum over all sequences, every lam of the grid).
        rng = random.Random(5)
        b = 0.5
        cells = [[1.0, 0.0], [0.0, 1.0], [0.6, 0.8]]
        pcell = [0.5, 0.3, 0.2]
        qpos = [0.9, 0.2, 0.6]
        outcomes = [(a, s) for a in range(3) for s in (1, -1)]
        pout = [pcell[a] * (qpos[a] if s == 1 else 1 - qpos[a]) for a, s in outcomes]
        lam_ridge, n = 0.1, 5
        big_b = 1.0
        rng.random()
        cache = {}

        def risk_and_pred(prefix):
            if prefix in cache:
                return cache[prefix]
            feats = [cells[a] for a, _ in prefix]
            ys = [s * b for _, s in prefix]
            t = len(prefix)
            m = 2
            gm = [
                [
                    sum(f[i] * f[j] for f in feats) + (t * lam_ridge if i == j else 0.0)
                    for j in range(m)
                ]
                for i in range(m)
            ]
            rhs = [sum(f[i] * y for f, y in zip(feats, ys)) for i in range(m)]
            w = _solve2(gm, rhs)
            preds = [max(-b, min(b, sum(p * v for p, v in zip(c, w)))) for c in cells]
            risk = sum(
                pcell[a] * (qpos[a] * (b - preds[a]) ** 2 + (1 - qpos[a]) * (-b - preds[a]) ** 2)
                for a in range(3)
            )
            cache[prefix] = (risk, preds)
            return cache[prefix]

        for lam in (0.5, 0.25, 0.1):
            total = 0.0
            for seq in product(range(6), repeat=n):
                pts = [outcomes[i] for i in seq]
                prob = 1.0
                for i in seq:
                    prob *= pout[i]
                ys_unit, mus = [], []
                for t in range(1, n):
                    risk, preds = risk_and_pred(tuple(pts[:t]))
                    a, s = pts[t]
                    ys_unit.append((s * b - preds[a]) ** 2 / big_b)
                    mus.append(risk / big_b)
                cen = predictable_centres(ys_unit)
                expo = lam * sum(y - mu for y, mu in zip(ys_unit, mus)) - eb_psi(lam) * sum(
                    (y - m) ** 2 for y, m in zip(ys_unit, cen)
                )
                total += prob * exp(expo)
            self.assertLessEqual(total, 1.0 + 1e-9)
            self.assertGreater(total, 0.5)  # not vacuous

    def test_exact_failure_probability_of_the_interval(self):
        b, lam_ridge, n = 0.5, 0.1, 6
        cells = [[1.0, 0.0], [0.0, 1.0], [0.6, 0.8]]
        pcell = [1 / 3] * 3
        qpos = [0.95, 0.05, 0.5]
        outcomes = [(a, s) for a in range(3) for s in (1, -1)]
        pout = [pcell[a] * (qpos[a] if s == 1 else 1 - qpos[a]) for a, s in outcomes]
        cache = {}

        def fit(prefix):
            if prefix not in cache:
                feats = [cells[a] for a, _ in prefix]
                ys = [s * b for _, s in prefix]
                t = len(prefix)
                gm = [
                    [
                        sum(f[i] * f[j] for f in feats) + (t * lam_ridge if i == j else 0.0)
                        for j in range(2)
                    ]
                    for i in range(2)
                ]
                rhs = [sum(f[i] * y for f, y in zip(feats, ys)) for i in range(2)]
                w = _solve2(gm, rhs)
                preds = [max(-b, min(b, sum(p * v for p, v in zip(c, w)))) for c in cells]
                risk = sum(
                    pcell[a]
                    * (qpos[a] * (b - preds[a]) ** 2 + (1 - qpos[a]) * (-b - preds[a]) ** 2)
                    for a in range(3)
                )
                cache[prefix] = (risk, preds)
            return cache[prefix]

        for delta in (0.9, 0.5):
            fail = 0.0
            for seq in product(range(6), repeat=n):
                pts = [outcomes[i] for i in seq]
                prob = 1.0
                for i in seq:
                    prob *= pout[i]
                losses = []
                rbar = 0.0
                for t in range(1, n):
                    risk, preds = fit(tuple(pts[:t]))
                    a, s = pts[t]
                    losses.append((s * b - preds[a]) ** 2)
                    rbar += risk / (n - 1)
                lo, hi, mean, h = progressive_validation_interval(losses, 1.0, delta, grid_size=3)
                if abs(mean - rbar) > h:
                    fail += prob
            self.assertLessEqual(fail, delta)

    def test_seeded_monte_carlo_coverage_and_width(self):
        # finite design (exact risks), n = 2000, lam = 0.1, 40 replicates, seed 2026.
        rng = random.Random(2026)
        m, support = 3, 8
        feats_s = [[rng.uniform(-1, 1) for _ in range(m)] for _ in range(support)]
        kappa = max(sum(v * v for v in f) for f in feats_s)
        feats_s = [[v / sqrt(kappa) for v in f] for f in feats_s]
        fx = [rng.uniform(-0.4, 0.4) for _ in range(support)]
        b, lam, n, t0, reps, delta = 0.5, 0.1, 2000, 200, 40, 0.05

        def prefix_risk_avg(xs_idx, ys):
            tot = 0.0
            fe = [feats_s[i] for i in xs_idx]
            gm = [[0.0] * m for _ in range(m)]
            rhs = [0.0] * m
            cnt = 0
            for t in range(1, n):
                f, y = fe[t - 1], ys[t - 1]
                for i in range(m):
                    rhs[i] += f[i] * y
                    for j in range(m):
                        gm[i][j] += f[i] * f[j]
                if t < t0:
                    continue
                a = [[gm[i][j] + (t * lam if i == j else 0.0) for j in range(m)] for i in range(m)]
                w = _solve_float(a, rhs)
                r = 0.0
                for x in range(support):
                    p = max(-b, min(b, sum(u * v for u, v in zip(feats_s[x], w))))
                    r += (b * b - 2 * p * fx[x] + p * p) / support
                tot += r
                cnt += 1
            return tot / cnt

        covered, widths, normal_cov, normal_w = 0, [], 0, []
        for _ in range(reps):
            idx = [rng.randrange(support) for _ in range(n)]
            ys = [b if rng.random() < 0.5 + fx[i] / (2 * b) else -b for i in idx]
            fe = [feats_s[i] for i in idx]
            losses = prefix_losses(fe, ys, lam, t0=t0, clip_b=b)
            lo, hi, mean, h = progressive_validation_interval(losses, 1.0, delta)
            rbar = prefix_risk_avg(idx, ys)
            covered += lo <= rbar <= hi
            widths.append(h)
            mu = sum(losses) / len(losses)
            sd = sqrt(sum((v - mu) ** 2 for v in losses) / (len(losses) - 1))
            hn = 1.959963984540054 * sd / sqrt(len(losses))
            normal_cov += abs(mu - rbar) <= hn
            normal_w.append(hn)
        self.assertGreaterEqual(covered / reps, 0.95)
        ratio = (sum(widths) / reps) / (sum(normal_w) / reps)
        self.assertLess(ratio, 8.0)  # within a small constant factor of the normal interval
        self.assertGreater(ratio, 1.0)

    def test_prefix_losses_match_primal_fit(self):
        rng = random.Random(31)
        feats = [[rng.uniform(-1, 1), rng.uniform(-1, 1)] for _ in range(8)]
        ys = [rng.choice([-0.5, 0.5]) for _ in range(8)]
        got = prefix_losses(feats, ys, 0.2, t0=3)
        for idx, t in enumerate(range(3, 8)):
            w = ridge_fit_primal(feats[:t], ys[:t], F(1, 5))
            pred = float(sum(F(p) * v for p, v in zip(feats[t], w)))
            self.assertAlmostEqual(got[idx], (ys[t] - pred) ** 2, places=9)

    def test_eb_halfwidth_is_scale_adaptive(self):
        low = eb_unit_halfwidth([0.1] * 400, 0.05)
        noisy = eb_unit_halfwidth([0.0, 1.0] * 200, 0.05)
        self.assertLess(low, noisy)
        self.assertLess(low, 0.05)
        with self.assertRaises(ValueError):
            eb_unit_halfwidth([1.5], 0.05)
        with self.assertRaises(ValueError):
            progressive_validation_interval([2.0], 1.0, 0.05)


def _solve2(a, b):
    det = a[0][0] * a[1][1] - a[0][1] * a[1][0]
    return [
        (b[0] * a[1][1] - a[0][1] * b[1]) / det,
        (a[0][0] * b[1] - a[1][0] * b[0]) / det,
    ]


def _solve_float(a, b):
    n = len(b)
    m = [row[:] + [b[i]] for i, row in enumerate(a)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(m[r][c]))
        m[c], m[p] = m[p], m[c]
        for r in range(c + 1, n):
            fac = m[r][c] / m[c][c]
            for k in range(c, n + 1):
                m[r][k] -= fac * m[c][k]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        x[r] = (m[r][n] - sum(m[r][k] * x[k] for k in range(r + 1, n))) / m[r][r]
    return x


class LooRiskTransfer(unittest.TestCase):
    """Theorem T (risk transfer between two weight vectors) and the deployed-fit interval."""

    SUPPORT = [(0.6, 0.0), (0.0, 0.8), (-0.5, 0.5), (0.3, -0.7)]  # |phi|^2 <= kappa = 0.64
    KAPPA = 0.64
    B_HALF = 0.5  # R = 1, c0 = 0

    def _risk(self, w, clip):
        total = 0.0
        for f in self.SUPPORT:
            a = f[0] * w[0] + f[1] * w[1]
            if clip:
                a = max(-self.B_HALF, min(self.B_HALF, a))
            for y in (-self.B_HALF, 0.0, self.B_HALF):
                total += (y - a) ** 2
        return total / (3 * len(self.SUPPORT))

    def _atoms(self):
        return [(f, y) for f in self.SUPPORT for y in (-self.B_HALF, 0.0, self.B_HALF)]

    def test_theorem_t_random_ridge_pairs_exact_law(self):
        rng = random.Random(7)
        atoms = self._atoms()
        for clip in (True, False):
            for lam in (0.05, 0.3, 1.0):
                fbound = ridge_pred_bound(1.0, self.KAPPA, lam)
                for _ in range(120):
                    ws = []
                    for _ in range(2):
                        n = rng.randint(2, 4)
                        smp = [rng.choice(atoms) for _ in range(n)]
                        w = ridge_fit_primal(
                            [list(map(F, f)) for f, _ in smp],
                            [F(y) for _, y in smp],
                            F(lam),
                        )
                        ws.append([float(v) for v in w])
                    gap = abs(self._risk(ws[0], clip) - self._risk(ws[1], clip))
                    bound = risk_transfer_bound(
                        ws[0], ws[1], 1.0, self.KAPPA, clip, pred_bound=fbound
                    )
                    self.assertLessEqual(gap, bound + 1e-12)

    def test_theorem_t_arbitrary_weights_clipped(self):
        rng = random.Random(11)
        for _ in range(300):
            w = [rng.uniform(-3, 3) for _ in range(2)]
            v = [rng.uniform(-3, 3) for _ in range(2)]
            gap = abs(self._risk(w, True) - self._risk(v, True))
            self.assertLessEqual(gap, risk_transfer_bound(w, v, 1.0, self.KAPPA, True) + 1e-12)
        with self.assertRaises(ValueError):
            risk_transfer_bound(w, v, 1.0, self.KAPPA, False)

    def test_corollary_every_sample_enumerated(self):
        atoms = self._atoms()
        lam = 0.1
        for n, t0 in ((3, 1), (3, 2)):
            for smp in product(atoms, repeat=n):
                feats = [list(f) for f, _ in smp]
                ys = [y for _, y in smp]
                pre, w_n = prefix_weights(feats, ys, lam, t0=t0)
                theta = transfer_bound(pre, w_n, 1.0, self.KAPPA)
                mean_r = sum(self._risk(w, True) for w in pre) / len(pre)
                gap = abs(self._risk(w_n, True) - mean_r)
                self.assertLessEqual(gap, theta + 1e-12)

    def test_corollary_random_samples_size_four(self):
        rng = random.Random(5)
        atoms = self._atoms()
        for _ in range(1500):
            smp = [rng.choice(atoms) for _ in range(4)]
            feats = [list(f) for f, _ in smp]
            ys = [y for _, y in smp]
            pre, w_n = prefix_weights(feats, ys, 0.05, t0=1)
            theta = transfer_bound(pre, w_n, 1.0, self.KAPPA)
            mean_r = sum(self._risk(w, True) for w in pre) / len(pre)
            self.assertLessEqual(abs(self._risk(w_n, True) - mean_r), theta + 1e-12)

    def test_prefix_weights_match_primal_fit(self):
        rng = random.Random(3)
        feats = [[rng.uniform(-1, 1), rng.uniform(-1, 1)] for _ in range(7)]
        ys = [rng.choice([-0.5, 0.5]) for _ in range(7)]
        pre, w_n = prefix_weights(feats, ys, 0.2, t0=2, c0=0.0)
        self.assertEqual(len(pre), 5)
        for t, w in zip(range(2, 8), pre + [w_n]):
            ref = ridge_fit_primal(feats[:t], ys[:t], F(1, 5))
            for a, b in zip(w, ref):
                self.assertAlmostEqual(a, float(b), places=9)
        with self.assertRaises(ValueError):
            prefix_weights(feats, ys, 0.2, t0=7)
        with self.assertRaises(ValueError):
            transfer_bound([], w_n, 1.0, 1.0)

    def test_seeded_monte_carlo_deployed_interval(self):
        rng = random.Random(2027)
        m, support = 3, 8
        feats_s = [[rng.uniform(-1, 1) for _ in range(m)] for _ in range(support)]
        kappa = max(sum(v * v for v in f) for f in feats_s)
        feats_s = [[v / sqrt(kappa) for v in f] for f in feats_s]
        kappa = 1.0
        fx = [rng.uniform(-0.4, 0.4) for _ in range(support)]
        b, lam, n, t0, reps, delta = 0.5, 0.3, 600, 300, 25, 0.05

        def risk(w):
            r = 0.0
            for x in range(support):
                p = max(-b, min(b, sum(u * v for u, v in zip(feats_s[x], w))))
                r += (b * b - 2 * p * fx[x] + p * p) / support
            return r

        covered, widths, thetas = 0, [], []
        for _ in range(reps):
            idx = [rng.randrange(support) for _ in range(n)]
            ys = [b if rng.random() < 0.5 + fx[i] / (2 * b) else -b for i in idx]
            fe = [feats_s[i] for i in idx]
            lo, hi, mean, h, theta = deployed_risk_interval(
                fe, ys, lam, delta, 1.0, kappa, t0=t0, grid_size=3
            )
            _, w_n = prefix_weights(fe, ys, lam, t0=t0)
            covered += lo <= risk(w_n) <= hi
            widths.append(h + theta)
            thetas.append(theta)
            self.assertGreaterEqual(theta, 0.0)
        self.assertEqual(covered, reps)
        self.assertLess(sum(widths) / reps, 1.0)


class LooRiskSharpCs(unittest.TestCase):
    """Result L2 (i) with the sharper constant Q_cs/2 (Lean: ``QcsSharp``)."""

    def test_sharp_bounded_difference_random_and_adversarial(self):
        rng = random.Random(2301)
        worst = 0.0
        for trial in range(200):
            n, m = rng.randint(3, 6), rng.randint(1, 3)
            b = F(1, 2)
            feats, ys = random_ridge_instance(rng, n, m, b)
            lam = F(rng.randint(1, 8), rng.randint(2, 60))
            f2, y2 = [list(f) for f in feats], list(ys)
            k = rng.randrange(n)
            f2[k] = [F(rng.randint(-4, 4), 4) for _ in range(m)]
            y2[k] = b * F(rng.randint(-2, 2), 2)
            if trial % 3 == 0:
                feats = [[F(1)] + [F(0)] * (m - 1) for _ in range(n)]
                f2 = [list(f) for f in feats]
                ys = [b] * n
                y2 = list(ys)
                f2[k], y2[k] = [-v for v in feats[k]], -b
            kappa = float(max(kappa_of(feats), kappa_of(f2)))
            d = abs(
                loo_risk_primal(feats, ys, lam, F(0), clip_b=b)
                - loo_risk_primal(f2, y2, lam, F(0), clip_b=b)
            )
            bound = (1.0 + loo_stability_term_cs_sharp(n, 1.0, kappa, float(lam))) / n
            self.assertLessEqual(float(d), bound + 1e-12)
            worst = max(worst, float(d) / bound)
        self.assertGreater(worst, 0.001)

    def test_sharp_per_point_sum_and_quadratic_form(self):
        # sum_{j != k} |phi_j . (w_{-j} - w'_{-j})| <= (1 + kappa/(N lam)) (F + b) sqrt(kappa/lam)
        rng = random.Random(2302)
        worst = 0.0
        for _ in range(120):
            n, m = rng.randint(3, 6), rng.randint(1, 3)
            b = F(1, 2)
            feats, ys = random_ridge_instance(rng, n, m, b)
            lam = F(rng.randint(1, 8), rng.randint(2, 60))
            f2, y2 = [list(f) for f in feats], list(ys)
            k = rng.randrange(n)
            f2[k] = [F(rng.randint(-4, 4), 4) for _ in range(m)]
            y2[k] = b * F(rng.randint(-2, 2), 2)
            kappa = float(max(kappa_of(feats), kappa_of(f2)))
            total = 0.0
            for j in range(n):
                if j == k:
                    continue
                keep = [i for i in range(n) if i != j]
                w1 = ridge_fit_primal([feats[i] for i in keep], [ys[i] for i in keep], lam)
                w2 = ridge_fit_primal([f2[i] for i in keep], [y2[i] for i in keep], lam)
                total += abs(float(sum(p * (u - v) for p, u, v in zip(feats[j], w1, w2))))
            c = loo_ci_constants(1.0, kappa, float(lam))
            big_n = n - 1
            bound = (
                (1 + kappa / (big_n * float(lam))) * (c["F"] + c["b"]) * sqrt(kappa / float(lam))
            )
            self.assertLessEqual(total, bound + 1e-12)
            worst = max(worst, total / bound)
        self.assertGreater(worst, 1e-4)

    def test_sharp_halfwidth_is_at_most_cs_halfwidth(self):
        for lam in (1.0, 0.3, 0.1, 0.01):
            for n in (50, 1000):
                self.assertLessEqual(
                    loo_ci_halfwidth_cs_sharp(n, 1.0, 1.0, lam, 0.05),
                    loo_ci_halfwidth_cs(n, 1.0, 1.0, lam, 0.05),
                )
                self.assertAlmostEqual(
                    loo_stability_term_cs_sharp(n, 1.0, 1.0, lam) * 2,
                    loo_stability_term_cs(n, 1.0, 1.0, lam),
                )


class LooTwoPoint(unittest.TestCase):
    """Two-point (Le Cam) lower bound on the length of a valid interval for ``E LOO_n``
    (Lean: ``two_point_length``) in the exactly solvable constant-feature model."""

    def test_exact_law_matches_primal_enumeration(self):
        n, lam, p = 5, F(1, 4), F(1, 3)
        b = F(1, 2)
        law = constant_feature_loo_law(n, p, lam, b)
        self.assertEqual(sum(w for w, _ in law), 1)
        for k, (w, loo) in enumerate(law):
            ys = [b] * k + [-b] * (n - k)
            direct = loo_risk_primal([[F(1)]] * n, ys, lam, F(0), clip_b=b)
            self.assertEqual(loo, direct)
            self.assertEqual(w, comb(n, k) * p**k * (1 - p) ** (n - k))

    def test_mean_is_expected_risk_of_n_minus_1_fit(self):
        # E LOO_n = sigma^2 + E (mu - rho ybar_{n-1})^2 with sigma^2 = 4 b^2 p (1 - p)
        n, lam, p, b = 6, F(1, 3), F(2, 5), F(1, 2)
        rho = 1 / (1 + lam)
        mean = sum(w * v for w, v in constant_feature_loo_law(n, p, lam, b))
        mu = b * (2 * p - 1)
        m = n - 1
        risk = 4 * b * b * p * (1 - p)
        for k in range(m + 1):
            ybar = b * (2 * k - m) / m
            risk += comb(m, k) * p**k * (1 - p) ** (m - k) * (mu - rho * ybar) ** 2
        self.assertEqual(mean, risk)

    def test_two_point_inequality_by_exact_enumeration(self):
        # any interval rule LOO +- h valid (coverage >= 1 - delta) for both laws has
        # P0(length >= |theta0 - theta1|) >= 1 - 2 delta - TV.
        n, lam, b = 12, F(1, 5), F(1, 2)
        p0, p1 = F(2, 5), F(1, 2)
        law0, law1 = (
            constant_feature_loo_law(n, p0, lam, b),
            constant_feature_loo_law(n, p1, lam, b),
        )
        th0, th1 = sum(w * v for w, v in law0), sum(w * v for w, v in law1)
        tv = binomial_tv(n, p0, p1)
        delta = F(1, 4)
        self.assertGreater(abs(th0 - th1), 0)
        checked = 0
        for num in range(1, 400):
            h = F(num, 2000)
            cov0 = sum(w for w, v in law0 if abs(v - th0) <= h)
            cov1 = sum(w for w, v in law1 if abs(v - th1) <= h)
            if cov0 >= 1 - delta and cov1 >= 1 - delta:
                lhs = sum(w for w, _ in law0 if 2 * h >= abs(th0 - th1))
                self.assertGreaterEqual(lhs, 1 - 2 * delta - tv)
                checked += 1
        self.assertGreater(checked, 0)
        # and the width floor is below the normal half-width: no separation from normal here
        sd = sqrt(float(sum(w * v * v for w, v in law0) - th0 * th0))
        self.assertLess(float(abs(th0 - th1)) / 2, 1.96 * sd)

    def test_guards(self):
        with self.assertRaises(ValueError):
            constant_feature_loo_law(1, F(1, 2), F(1))
        self.assertEqual(binomial_tv(3, F(1, 2), F(1, 2)), 0)
