import random
import unittest
from fractions import Fraction
from itertools import product

from solved.noise_confounding import (
    a_noise_limited_ceiling,
    bayes_noise,
    collision_probability,
    decide_verdict,
    expected_nn_estimator,
    expected_pair_estimator,
    gram,
    hidden_coordinate_laws,
    kissing_upper_bound,
    loo_risk,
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
    replicate_identity,
    ridge_loo_residuals_closed,
    ridge_loo_residuals_refit,
    solve,
    split_hoeffding_slack,
    thm_c_bound,
    thm_c_eps,
    total_variation,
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
