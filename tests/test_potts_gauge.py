"""Tests for Potts zero-sum gauge, multi-information floor and Chow-Liu over spanning trees."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.potts_gauge import (
    Joint,
    chow_liu_tree,
    gauge_shift,
    is_rooted_tree,
    log_partition_bregman_kl,
    mutual_information,
    pairwise_kl_pythagorean,
    potts_energy,
    pruefer_edge_sets,
    rooted_trees,
    total_correlation,
    tree_edges,
    tree_kl,
    tree_model_kl,
    tree_weight,
    zero_sum_gauge_exact,
)


class PottsGaugeTests(unittest.TestCase):
    def test_zero_sum_gauge_pythagorean_optimality(self) -> None:
        j_mat = [
            [Fraction(3), Fraction(1), Fraction(5)],
            [Fraction(-2), Fraction(4), Fraction(1)],
            [Fraction(6), Fraction(0), Fraction(-3)],
        ]
        res = zero_sum_gauge_exact(j_mat)
        # Zero row sums and zero column sums
        for row in res.j_tilde:
            self.assertEqual(sum(row), 0)
        for b in range(3):
            self.assertEqual(sum(res.j_tilde[a][b] for a in range(3)), 0)
        # Exact Pythagorean Frobenius identity
        self.assertEqual(res.frob_original, res.frob_zero_sum + res.frob_gauge_excess)
        self.assertGreater(res.frob_gauge_excess, 0)

        # Any gauge shift J'(a, b) = J(a, b) + f(a) + g(b) projects to the SAME J_tilde
        f_shift = [Fraction(7), Fraction(-4), Fraction(2)]
        g_shift = [Fraction(-1), Fraction(5), Fraction(9)]
        j_shifted = [[j_mat[a][b] + f_shift[a] + g_shift[b] for b in range(3)] for a in range(3)]
        res_shift = zero_sum_gauge_exact(j_shifted)
        self.assertEqual(res_shift.j_tilde, res.j_tilde)
        self.assertGreaterEqual(res_shift.frob_original, res.frob_zero_sum)

        # Boltzmann invariance check
        h1 = [0.4, -0.2, 0.9]
        h2 = [-0.5, 0.7, 0.1]
        j_f = [[float(v) for v in row] for row in j_mat]
        jt_f = [[float(v) for v in row] for row in res.j_tilde]
        r_means = [sum(row) / 3.0 for row in j_f]
        c_means = [sum(j_f[a][b] for a in range(3)) / 3.0 for b in range(3)]
        h1_t = [h1[a] + r_means[a] for a in range(3)]
        h1_t = [v - sum(h1_t) / 3.0 for v in h1_t]
        h2_t = [h2[b] + c_means[b] for b in range(3)]
        h2_t = [v - sum(h2_t) / 3.0 for v in h2_t]
        z_orig = sum(math.exp(h1[a] + h2[b] + j_f[a][b]) for a in range(3) for b in range(3))
        z_new = sum(math.exp(h1_t[a] + h2_t[b] + jt_f[a][b]) for a in range(3) for b in range(3))
        for a in range(3):
            for b in range(3):
                p_orig = math.exp(h1[a] + h2[b] + j_f[a][b]) / z_orig
                p_new = math.exp(h1_t[a] + h2_t[b] + jt_f[a][b]) / z_new
                self.assertAlmostEqual(p_orig, p_new, places=13)

    def test_multi_information_pythagorean_floor(self) -> None:
        joint = [[0.35, 0.10], [0.15, 0.40]]
        r1 = [0.6, 0.4]
        r2 = [0.3, 0.7]
        kl_prod, mi, kl1, kl2 = pairwise_kl_pythagorean(joint, r1, r2)
        self.assertAlmostEqual(kl_prod, mi + kl1 + kl2, places=14)
        self.assertGreater(mi, 0.0)
        self.assertGreater(kl_prod, mi)

    def test_log_partition_bregman_kl_convexity(self) -> None:
        phi = [-2.0, 0.5, 1.0, 3.0]
        breg, kl = log_partition_bregman_kl(phi, 0.3, 1.2)
        self.assertAlmostEqual(breg, kl, places=14)
        self.assertGreater(kl, 0.0)

    def test_invalid_inputs_rejected(self) -> None:
        with self.assertRaises(ValueError):
            zero_sum_gauge_exact([])
        with self.assertRaises(ValueError):
            pairwise_kl_pythagorean([[0.5, 0.5]], [1.0, 0.0], [0.5, 0.5])
        with self.assertRaises(ValueError):
            log_partition_bregman_kl([], 0.0, 1.0)


def _random_joint(rng: random.Random, n_sites: int, q: int) -> Joint:
    weights = {x: rng.random() + 0.05 for x in itertools.product(range(q), repeat=n_sites)}
    total = sum(weights.values())
    return {x: w / total for x, w in weights.items()}


def _markov_chain_joint(n_sites: int, q: int, stay: float) -> Joint:
    """Path-structured Markov chain 0-1-2-...; a genuine tree-structured distribution."""
    joint: Joint = {}
    for x in itertools.product(range(q), repeat=n_sites):
        prob = 1.0 / q
        for a, b in zip(x, x[1:], strict=False):
            prob *= stay if a == b else (1.0 - stay) / (q - 1)
        joint[x] = prob
    return joint


class ChowLiuTests(unittest.TestCase):
    """Brute-force oracles for the Chow-Liu theorem (sanity checks, floating point)."""

    def test_rooted_tree_enumeration_matches_cayley_and_prufer(self) -> None:
        for n_sites in range(1, 6):
            expected = 1 if n_sites == 1 else n_sites ** (n_sites - 2)
            for root in range(n_sites):
                trees = rooted_trees(n_sites, root)
                self.assertEqual(len(trees), expected)
                self.assertEqual(
                    {tree_edges(root, par) for par in trees}, set(pruefer_edge_sets(n_sites))
                )
        self.assertFalse(is_rooted_tree(0, (0, 2, 1)))  # 1 <-> 2 cycle never reaches the root
        self.assertFalse(is_rooted_tree(0, (1, 0)))  # root is not its own parent
        self.assertTrue(is_rooted_tree(1, (1, 1, 1)))

    def test_kl_identity_and_optimality_over_all_trees(self) -> None:
        rng = random.Random(20261206)
        for n_sites, q in ((3, 2), (4, 2), (3, 3), (4, 3)):
            p = _random_joint(rng, n_sites, q)
            tc = total_correlation(p, n_sites, q)
            for root in (0, n_sites - 1):
                trees = rooted_trees(n_sites, root)
                kls = {par: tree_kl(p, n_sites, q, root, par) for par in trees}
                for par in trees:  # KL(p || p_T) = TC(p) - W(T), computed two independent ways
                    self.assertAlmostEqual(
                        kls[par], tc - tree_weight(p, n_sites, q, root, par), places=11
                    )
                    self.assertGreaterEqual(kls[par], -1e-12)
                best = chow_liu_tree(p, n_sites, q, root)
                self.assertTrue(is_rooted_tree(root, best))
                self.assertAlmostEqual(kls[best], min(kls.values()), places=11)
                # maximum weight <=> minimum KL
                best_w = max(tree_weight(p, n_sites, q, root, par) for par in trees)
                self.assertAlmostEqual(tree_weight(p, n_sites, q, root, best), best_w, places=11)

    def test_empirical_tree_beats_random_tree_models(self) -> None:
        """Result 6(b)/(d): KL(p||p_T) <= KL(p||q_T) for random positive normalised q_T."""
        rng = random.Random(424242)

        def rand_dist(size: int) -> list[float]:
            raw = [rng.random() + 0.05 for _ in range(size)]
            return [v / sum(raw) for v in raw]

        for n_sites, q in ((3, 2), (4, 2), (3, 3)):
            p = _random_joint(rng, n_sites, q)
            best = chow_liu_tree(p, n_sites, q, 0)
            kl_best = tree_kl(p, n_sites, q, 0, best)
            for par in rooted_trees(n_sites, 0):
                kl_emp = tree_kl(p, n_sites, q, 0, par)
                for _ in range(5):
                    q_root = rand_dist(q)
                    q_cond = {i: [rand_dist(q) for _ in range(q)] for i in range(n_sites) if i != 0}
                    kl_model = tree_model_kl(p, n_sites, q, 0, par, q_root, q_cond)
                    self.assertLessEqual(kl_emp, kl_model + 1e-12)  # (b)
                    self.assertLessEqual(kl_best, kl_model + 1e-12)  # (d)
        with self.assertRaises(ValueError):
            tree_model_kl(p, 3, 3, 0, (0, 0, 0), [0.5, 0.5, 0.0], {1: [], 2: []})
        uniform = [1 / 3] * 3
        with self.assertRaises(ValueError):  # missing conditional rows
            tree_model_kl(p, 3, 3, 0, (0, 0, 0), uniform, {1: [uniform] * 3, 2: [uniform]})
        with self.assertRaises(ValueError):  # missing site
            tree_model_kl(p, 3, 3, 0, (0, 0, 0), uniform, {1: [uniform] * 3})

    def test_optimal_undirected_tree_independent_of_root(self) -> None:
        rng = random.Random(7)
        p = _random_joint(rng, 4, 2)
        edge_sets = {tree_edges(r, chow_liu_tree(p, 4, 2, r)) for r in range(4)}
        self.assertEqual(len(edge_sets), 1)

    def test_tree_structured_distribution_is_recovered_with_zero_kl(self) -> None:
        for n_sites, q, stay in ((4, 2, 0.8), (3, 3, 0.6)):
            p = _markov_chain_joint(n_sites, q, stay)
            par = chow_liu_tree(p, n_sites, q, 0)
            self.assertEqual(par, tuple([0] + list(range(n_sites - 1))))
            self.assertAlmostEqual(tree_kl(p, n_sites, q, 0, par), 0.0, places=12)
            # every other tree has strictly positive KL (the chain is the unique perfect fit)
            for other in rooted_trees(n_sites, 0):
                if other != par:
                    self.assertGreater(tree_kl(p, n_sites, q, 0, other), 1e-6)

    def test_independent_sites_all_trees_tie(self) -> None:
        marg = [[0.2, 0.8], [0.5, 0.5], [0.9, 0.1]]
        p = {
            x: marg[0][x[0]] * marg[1][x[1]] * marg[2][x[2]]
            for x in itertools.product(range(2), repeat=3)
        }
        for par in rooted_trees(3, 0):
            self.assertAlmostEqual(tree_kl(p, 3, 2, 0, par), 0.0, places=12)
            self.assertAlmostEqual(tree_weight(p, 3, 2, 0, par), 0.0, places=12)

    def test_degenerate_sizes_and_validation(self) -> None:
        single = {(0,): 0.25, (1,): 0.75}
        self.assertEqual(chow_liu_tree(single, 1, 2, 0), (0,))
        self.assertAlmostEqual(tree_kl(single, 1, 2, 0, (0,)), 0.0, places=15)
        unary = {(0, 0): 1.0}  # alphabet of size one
        self.assertAlmostEqual(tree_kl(unary, 2, 1, 0, (0, 0)), 0.0, places=15)
        with self.assertRaises(ValueError):
            mutual_information(single, 1, 2, 0, 0)
        with self.assertRaises(ValueError):
            tree_kl({(0,): 0.5, (1,): 0.5}, 1, 2, 0, (1,))  # not a rooted tree
        with self.assertRaises(ValueError):
            total_correlation({(0,): 0.0, (1,): 1.0}, 1, 2)  # not strictly positive
        with self.assertRaises(ValueError):
            total_correlation({(0,): 0.4, (1,): 0.4}, 1, 2)  # does not sum to one
        with self.assertRaises(ValueError):
            rooted_trees(3, 5)
        with self.assertRaises(ValueError):
            chow_liu_tree(_markov_chain_joint(3, 2, 0.7), 3, 2, root=9)


class MultiSiteGaugeTests(unittest.TestCase):
    def test_energy_invariant_under_gauge_shift_exactly(self) -> None:
        rng = random.Random(31)
        n_sites, q = 4, 3

        def rand_frac() -> Fraction:
            return Fraction(rng.randint(-9, 9), rng.randint(1, 5))

        h = [[rand_frac() for _ in range(q)] for _ in range(n_sites)]
        pairs = list(itertools.combinations(range(n_sites), 2))
        coupling = {pr: [[rand_frac() for _ in range(q)] for _ in range(q)] for pr in pairs}
        f_shift = {pr: [rand_frac() for _ in range(q)] for pr in pairs}
        g_shift = {pr: [rand_frac() for _ in range(q)] for pr in pairs}
        h2, coupling2 = gauge_shift(h, coupling, f_shift, g_shift)
        self.assertNotEqual(coupling, coupling2)
        for x in itertools.product(range(q), repeat=n_sites):
            self.assertEqual(potts_energy(h, coupling, x), potts_energy(h2, coupling2, x))

    def test_zero_sum_projection_is_least_frobenius_over_gauge_orbit(self) -> None:
        rng = random.Random(5)
        q = 3
        block = [[Fraction(rng.randint(-6, 6)) for _ in range(q)] for _ in range(q)]
        res = zero_sum_gauge_exact(block)
        best = res.frob_zero_sum
        for _ in range(200):  # random gauge shifts never beat the projection
            f = [Fraction(rng.randint(-5, 5), 2) for _ in range(q)]
            g = [Fraction(rng.randint(-5, 5), 2) for _ in range(q)]
            shifted = [[block[a][b] + f[a] + g[b] for b in range(q)] for a in range(q)]
            frob = sum(v * v for row in shifted for v in row)
            self.assertGreaterEqual(frob, best)
            excess = sum(
                (shifted[a][b] - res.j_tilde[a][b]) ** 2 for a in range(q) for b in range(q)
            )
            self.assertEqual(frob, best + excess)
        # a single-symbol alphabet has the trivial zero gauge; a zero block is its own optimum
        self.assertEqual(zero_sum_gauge_exact([[Fraction(7)]]).j_tilde, [[Fraction(0)]])
        zero = zero_sum_gauge_exact([[Fraction(0)] * 2] * 2)
        self.assertEqual(zero.frob_zero_sum, 0)

    def test_invalid_energy_inputs(self) -> None:
        with self.assertRaises(ValueError):
            potts_energy([[Fraction(0)] * 2] * 2, {}, (0,))
        with self.assertRaises(ValueError):
            potts_energy([[Fraction(0)] * 2] * 2, {(1, 0): [[Fraction(0)] * 2] * 2}, (0, 1))


if __name__ == "__main__":
    unittest.main()
