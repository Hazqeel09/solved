"""Tests for exact multiple-choice knapsack bit allocation.

Oracle: exhaustive enumeration with exact Fractions. Random instances use fixed seeds.
"""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction as F

from solved.bit_allocation import (
    base_cost,
    brute_force,
    certify,
    chain_dp,
    chain_units,
    class_dp,
    coarse_granularity,
    core_solve,
    cross_term_moments,
    dual_bound,
    exact_gcd_budget,
    frontier_certificate,
    greedy_prefix,
    greedy_skip,
    greedy_states,
    lower_hull,
    majorant_regret_bound,
    normalize,
    prune,
    sandwich_dp,
    separable_majorant,
)


def convex_drops(rng: random.Random, k: int) -> list[F]:
    return sorted((F(rng.randint(1, 60), rng.choice([1, 2, 3])) for _ in range(k)), reverse=True)


def dists_from_drops(drops: list[F]) -> list[F]:
    """Distortions for len(drops)+1 options, index 0 the cheapest (largest)."""
    d = [F(rng_top(drops))]
    for x in reversed(drops):
        d.append(d[-1] + x)
    return list(reversed(d))


def rng_top(drops: list[F]) -> int:
    return len(drops) % 3


def random_general(rng: random.Random):
    inst = []
    for _ in range(rng.randint(1, 4)):
        k = rng.randint(0, 3)
        costs = sorted(rng.sample(range(1, 30), k + 1))
        if rng.random() < 0.5:
            d = dists_from_drops(convex_drops(rng, k))
        else:
            d = sorted(
                (F(rng.randint(0, 60), rng.choice([1, 2])) for _ in range(k + 1)), reverse=True
            )
        inst.append(list(zip(costs, d, strict=True)))
    return inst


def budgets(inst):
    c0 = base_cost(inst)
    top = sum(max(c for c, _ in layer) for layer in inst)
    return sorted({c0 - 1, c0, c0 + 1, top - 1, top, top + 3, (c0 + top) // 2})


class CounterexampleTests(unittest.TestCase):
    def test_divisible_chain_breaks_greedy(self) -> None:
        a = [(1, F(100)), (2, F(70)), (3, F(41)), (4, F(40))]
        b = [(2, F(100)), (4, F(50)), (6, F(25, 2) * 2)]
        inst = [a, b]
        self.assertEqual(chain_units(inst), [1, 2])
        self.assertEqual(brute_force(inst, 6), F(120))
        self.assertEqual(chain_dp(inst, 6), F(120))
        self.assertEqual(greedy_skip(inst, 6), F(140))
        self.assertEqual(greedy_prefix(inst, 6), F(141))
        self.assertEqual(dual_bound(inst, 6), F(116))

    def test_nonconvex_single_layer(self) -> None:
        inst = [[(2, F(100)), (3, F(90)), (4, F(60))]]
        self.assertEqual(brute_force(inst, 3), F(90))
        self.assertEqual(greedy_prefix(inst, 3), F(100))
        self.assertEqual(dual_bound(inst, 3), F(80))
        self.assertEqual(chain_dp(inst, 3), F(90))

    def test_noncontiguous_equal_n(self) -> None:
        inst = [[(2, F(11)), (3, F(1)), (4, F(0))], [(2, F(36)), (4, F(20)), (8, F(0))]]
        self.assertEqual(brute_force(inst, 6), F(31))
        self.assertEqual(greedy_skip(inst, 6), F(36))
        self.assertEqual(dual_bound(inst, 6), F(29))
        cert = certify(inst, 6)
        assert cert is not None
        self.assertEqual((cert.lower, cert.upper, cert.exact), (F(29), F(36), False))

    def test_unbounded_ratio(self) -> None:
        for m in (10, 100, 1000):
            inst = [[(1, F(2)), (2, F(1))], [(m, F(m)), (2 * m, F(1))]]
            self.assertEqual(brute_force(inst, 2 * m + 1), F(3))
            self.assertEqual(greedy_skip(inst, 2 * m + 1), F(m + 1))


class HullTests(unittest.TestCase):
    def test_collinear_points_kept_or_dropped(self) -> None:
        layer = [(1, F(6)), (2, F(4)), (3, F(2)), (4, F(1))]
        self.assertEqual(len(lower_hull(layer)), 4)
        self.assertEqual(lower_hull(layer, keep_collinear=False), [(1, F(6)), (3, F(2)), (4, F(1))])

    def test_budgeted_prefix_needs_collinear_points(self) -> None:
        # Layer 0 is collinear over three points; the budget allows exactly one unit step.
        inst = [[(1, F(6)), (2, F(4)), (3, F(2))], [(1, F(5)), (2, F(4))]]
        self.assertEqual(brute_force(inst, 3), F(9))
        self.assertEqual(greedy_prefix(inst, 3), F(9))
        self.assertEqual([s.cost for s in greedy_states(inst)], [2, 3, 4, 5])
        # The same layer with the collinear middle point removed makes the prefix stop early.
        dropped = [lower_hull(inst[0], keep_collinear=False), inst[1]]
        self.assertEqual(dropped[0], [(1, F(6)), (3, F(2))])
        self.assertEqual(greedy_prefix(dropped, 3), F(11))

    def test_prune_removes_dominated(self) -> None:
        self.assertEqual(prune([(3, F(5)), (2, F(5)), (2, F(7)), (4, F(5))]), [(2, F(5))])


class BoundaryTests(unittest.TestCase):
    def test_infeasible_budget(self) -> None:
        inst = [[(2, F(3)), (4, F(1))], [(1, F(2))]]
        self.assertIsNone(brute_force(inst, 2))
        self.assertIsNone(dual_bound(inst, 2))
        self.assertIsNone(greedy_prefix(inst, 2))
        self.assertIsNone(greedy_skip(inst, 2))
        self.assertIsNone(certify(inst, 2))
        self.assertIsNone(chain_dp(inst, 2))
        self.assertEqual(sandwich_dp(inst, 2, 1), (None, None))
        self.assertIsNone(exact_gcd_budget(inst, 2))

    def test_gcd_budget_with_zero_gcd(self) -> None:
        # every layer has a single cost, so the gcd of the increments is 0 (g > 0 is required
        # for the refinement; the budget is then left unchanged and the optimum is a constant)
        inst = [[(2, F(1)), (2, F(3))], [(1, F(0))]]
        self.assertEqual(exact_gcd_budget(inst, 5), 5)
        self.assertEqual(exact_gcd_budget(inst, 3), 3)
        self.assertEqual(brute_force(inst, 5), F(1))
        self.assertEqual(chain_dp(inst, 5), F(1))

    def test_budget_at_base_and_max(self) -> None:
        inst = [[(2, F(3)), (4, F(1))], [(1, F(2)), (3, F(0))]]
        self.assertEqual(brute_force(inst, 3), F(5))
        self.assertEqual(greedy_prefix(inst, 3), F(5))
        cert = certify(inst, 7)
        assert cert is not None
        self.assertEqual((cert.lower, cert.upper, cert.exact), (F(1), F(1), True))
        cert_big = certify(inst, 1000)
        assert cert_big is not None
        self.assertTrue(cert_big.exact)

    def test_empty_and_single_layer(self) -> None:
        self.assertEqual(brute_force([], 0), F(0))
        self.assertEqual(dual_bound([], 0), F(0))
        self.assertEqual(greedy_skip([], 5), F(0))
        self.assertEqual(chain_dp([], 0), F(0))
        self.assertEqual(class_dp([], 0), F(0))
        cert = certify([], 0)
        assert cert is not None and cert.exact
        single = [[(3, F(7))]]
        self.assertEqual(chain_dp(single, 3), F(7))
        self.assertEqual(class_dp(single, 3), F(7))
        self.assertIsNone(chain_dp(single, 2))
        one = [[(1, F(9)), (2, F(4)), (3, F(1))]]
        for b in range(0, 6):
            self.assertEqual(chain_dp(one, b), brute_force(one, b))
            self.assertEqual(class_dp(one, b), brute_force(one, b))

    def test_ties_in_slopes(self) -> None:
        inst = [[(1, F(4)), (2, F(2))], [(1, F(4)), (2, F(2))], [(1, F(4)), (2, F(2))]]
        for b in range(3, 8):
            expected = brute_force(inst, b)
            self.assertEqual(greedy_prefix(inst, b), expected)
            cert = certify(inst, b)
            assert cert is not None
            self.assertEqual(cert.upper, expected)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            normalize([[]])
        with self.assertRaises(ValueError):
            normalize([[(-1, F(1))]])
        with self.assertRaises(ValueError):
            normalize([[(1.5, F(1))]])
        with self.assertRaises(ValueError):
            normalize([[(True, F(1))]])
        with self.assertRaises(ValueError):
            normalize([[(1, 0.5)]])
        with self.assertRaises(ValueError):
            dual_bound([[(1, F(1))]], 1.5)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            sandwich_dp([[(1, F(1))]], 1, 0)
        with self.assertRaises(ValueError):
            chain_dp([[(1, F(3)), (3, F(1))], [(1, F(3)), (4, F(1))]], 6)
        with self.assertRaises(ValueError):
            class_dp([[(1, F(3)), (2, F(2)), (4, F(1))]], 6)
        with self.assertRaises(ValueError):
            class_dp([[(1, F(9)), (2, F(8)), (3, F(1))]], 6)
        with self.assertRaises(ValueError):
            brute_force([[(1, F(1)), (2, F(0))]] * 30, 100, limit=10)


class RandomAgreementTests(unittest.TestCase):
    def test_certificate_and_bounds(self) -> None:
        rng = random.Random(11)
        for _ in range(500):
            inst = random_general(rng)
            for b in budgets(inst):
                opt = brute_force(inst, b)
                cert = certify(inst, b)
                if opt is None:
                    self.assertIsNone(cert)
                    self.assertIsNone(dual_bound(inst, b))
                    self.assertIsNone(greedy_skip(inst, b))
                    continue
                assert cert is not None
                lower = dual_bound(inst, b)
                assert lower is not None
                self.assertLessEqual(lower, opt)
                self.assertLessEqual(cert.lower, opt)
                self.assertLessEqual(opt, cert.upper)
                self.assertEqual(cert.gap, cert.upper - cert.lower)
                self.assertGreaterEqual(cert.gap, cert.upper - opt)
                if cert.exact:
                    self.assertEqual(cert.upper, opt)
                reduced = exact_gcd_budget(inst, b)
                assert reduced is not None
                self.assertEqual(brute_force(inst, reduced), opt)
                # Breakpoint exactness (T2).
                if any(s.cost == b for s in greedy_states(inst)):
                    self.assertEqual(greedy_prefix(inst, b), opt)
                if b >= sum(max(c for c, _ in layer) for layer in inst):
                    self.assertEqual(greedy_prefix(inst, b), opt)

    def test_sandwich(self) -> None:
        rng = random.Random(12)
        for _ in range(300):
            inst = random_general(rng)
            for b in budgets(inst):
                opt = brute_force(inst, b)
                for g in (1, 2, 3, 5, 8):
                    lo, up = sandwich_dp(inst, b, g)
                    if opt is None:
                        self.assertIsNone(up)  # the restriction is feasible for the original
                        continue
                    assert lo is not None
                    self.assertLessEqual(lo, opt)
                    if up is not None:
                        self.assertGreaterEqual(up, opt)
                    if g == 1:
                        self.assertEqual((lo, up), (opt, opt))

    def test_sandwich_exact_when_g_divides_costs(self) -> None:
        rng = random.Random(13)
        for _ in range(200):
            g = rng.choice([2, 3, 4])
            inst = [[(g * c, d) for c, d in layer] for layer in random_general(rng)]
            for b in budgets(inst):
                opt = brute_force(inst, b)
                lo, up = sandwich_dp(inst, b, g)
                self.assertEqual(lo, opt)
                self.assertEqual(up, opt)

    def test_coarse_granularity(self) -> None:
        inst = [[(4, F(2)), (8, F(1))], [(4, F(3)), (12, F(0))]]
        self.assertEqual(coarse_granularity(inst, 20, 100), 4)
        self.assertEqual(coarse_granularity(inst, 400, 10), 64)
        with self.assertRaises(ValueError):
            coarse_granularity(inst, 20, 0)

    def test_chain_dp_matches_brute_force(self) -> None:
        rng = random.Random(14)
        for _ in range(600):
            units = [1]
            for _ in range(rng.randint(0, 2)):
                units.append(units[-1] * rng.choice([1, 2, 3]))
            inst = []
            for _ in range(rng.randint(1, 4)):
                u = rng.choice(units)
                lo = rng.randint(0, 5)
                k = rng.randint(0, 3)
                ts = sorted(rng.sample(range(0, 7), k + 1))
                d = sorted((F(rng.randint(0, 50), 2) for _ in range(k + 1)), reverse=True)
                inst.append([(lo + u * t, x) for t, x in zip(ts, d, strict=True)])
            if chain_units(inst) is None:
                continue
            for b in budgets(inst):
                self.assertEqual(chain_dp(inst, b), brute_force(inst, b))

    def test_class_dp_matches_brute_force(self) -> None:
        rng = random.Random(15)
        for _ in range(300):
            inst = []
            for _ in range(rng.randint(1, 4)):
                u = rng.choice([2, 3, 5, 7])
                k = rng.randint(1, 3)
                lo = rng.randint(0, 4)
                d = dists_from_drops(convex_drops(rng, k))
                inst.append([(lo + u * j, d[j]) for j in range(k + 1)])
            for b in budgets(inst):
                self.assertEqual(class_dp(inst, b), brute_force(inst, b))

    def test_uniform_lattice_greedy_exact(self) -> None:
        # T4: equal steps, contiguous bits, convex, collinear kept: the prefix is optimal for every B.
        rng = random.Random(16)
        for _ in range(300):
            u = rng.choice([1, 4])
            inst = []
            for _ in range(rng.randint(1, 4)):
                k = rng.randint(1, 3)
                d = dists_from_drops(convex_drops(rng, k))
                lo = rng.randint(1, 3)
                inst.append([(lo + u * j, d[j]) for j in range(k + 1)])
            c0 = base_cost(inst)
            for b in range(c0, c0 + 4 * u * 4 + 2):
                self.assertEqual(greedy_prefix(inst, b), brute_force(inst, b))


class CoreSolverTests(unittest.TestCase):
    def test_matches_enumeration_with_and_without_tolerance(self) -> None:
        rng = random.Random(21)
        exact = tol = 0
        for _ in range(500):
            inst = random_general(rng)
            if rng.random() < 0.3:  # negative distortions allowed
                inst = [[(c, d - 40) for c, d in layer] for layer in inst]
            for b in budgets(inst):
                eps = rng.choice([0, 0, F(7), F(1, 3)])
                sol = core_solve(inst, b, eps=eps)
                opt = brute_force(inst, b)
                if opt is None:
                    self.assertEqual(sol.status, "infeasible")
                    continue
                assert sol.lower is not None and sol.upper is not None
                self.assertLessEqual(sol.lower, opt)
                self.assertLessEqual(opt, sol.upper)
                self.assertLessEqual(sol.upper - opt, eps)
                chosen = [inst[i][sol.selection[i]] for i in range(len(inst))]
                self.assertLessEqual(sum(c for c, _ in chosen), b)
                self.assertEqual(sum((d for _, d in chosen), F(0)), sol.upper)
                if eps == 0:
                    self.assertEqual((sol.status, sol.upper), ("optimal", opt))
                    exact += 1
                else:
                    tol += 1
        self.assertGreater(exact, 500)
        self.assertGreater(tol, 300)

    def test_state_cap_reports_gap_only_and_counterexamples(self) -> None:
        rng = random.Random(22)
        inst = [
            [(c, F(1000 - 3 * c + rng.randint(0, 40))) for c in rng.sample(range(10, 90), 5)]
            for _ in range(30)
        ]
        b = base_cost(inst) + 500
        capped = core_solve(inst, b, max_states=2)
        self.assertEqual(capped.status, "gap_only")
        full = core_solve(inst, b)
        assert capped.lower is not None and capped.upper is not None and full.upper is not None
        self.assertLessEqual(capped.lower, full.upper)
        self.assertLessEqual(full.upper, capped.upper)
        chain = [
            [(1, F(100)), (2, F(70)), (3, F(41)), (4, F(40))],
            [(2, F(100)), (4, F(50)), (6, F(25))],
        ]
        self.assertEqual(core_solve(chain, 6).upper, F(120))
        self.assertIsNone(core_solve(chain, 2).upper)
        with self.assertRaises(ValueError):
            core_solve(chain, 6, eps=-1)
        self.assertEqual(core_solve([], 0).upper, F(0))

    def test_frontier_certificate_brackets_every_budget(self) -> None:
        rng = random.Random(23)
        for _ in range(60):
            inst = random_general(rng)
            eps = rng.choice([F(0), F(10), F(40)])
            pts, achieved = frontier_certificate(inst, eps)
            self.assertLessEqual(achieved, eps)
            costs = [p.cost for p in pts]
            c0 = base_cost(inst)
            top = sum(max(c for c, _ in layer) for layer in inst)
            for p in pts:
                if p.exact:
                    self.assertEqual(p.distortion, brute_force(inst, p.cost))
            for b in range(c0, top + 2):
                k = max(i for i, c in enumerate(costs) if c <= b)
                opt = brute_force(inst, b)
                assert opt is not None
                self.assertLessEqual(opt, pts[k].distortion)
                self.assertLessEqual(pts[k].distortion, opt + achieved)
        pts, achieved = frontier_certificate(inst, 0, max_solves=0)
        self.assertGreaterEqual(achieved, 0)
        with self.assertRaises(ValueError):
            frontier_certificate(inst, -1)


class MajorantTests(unittest.TestCase):
    def test_envelopes_and_regret_bound(self) -> None:
        rng = random.Random(24)
        for _ in range(60):
            m = rng.randint(1, 3)
            costs = [sorted(rng.sample(range(1, 12), 3)) for _ in range(m)]
            first = [[F(rng.randint(-20, 20), 3) for _ in range(3)] for _ in range(m)]
            sq = [[F(rng.randint(0, 30), 4) for _ in range(3)] for _ in range(m)]
            gamma = [F(rng.randint(0, 5), 2) for _ in range(m)]
            upper, lower = separable_majorant(costs, first, sq, gamma)
            for (cu, du), (cl, dl), g, u, gm in zip(
                (o for layer in upper for o in layer),
                (o for layer in lower for o in layer),
                (x for row in first for x in row),
                (x for row in sq for x in row),
                (gm for gm in gamma for _ in range(3)),
                strict=True,
            ):
                self.assertEqual(cu, cl)
                self.assertEqual(du - dl, gm * u)
                self.assertEqual(du + dl, 2 * g)
            b = rng.randint(base_cost(upper), sum(max(c for c, _ in layer) for layer in upper))
            got = majorant_regret_bound(upper, lower, b)
            assert got is not None
            sol, regret = got
            assert sol.upper is not None
            self.assertEqual(sol.upper, brute_force(upper, b))
            self.assertGreaterEqual(regret, sol.upper - brute_force(lower, b))
            self.assertGreaterEqual(regret, 0)
        self.assertIsNone(majorant_regret_bound([[(5, F(1))]], [[(5, F(0))]], 4))
        with self.assertRaises(ValueError):
            separable_majorant([[1]], [[F(0)]], [[F(1)]], [F(-1)])
        with self.assertRaises(ValueError):
            separable_majorant([[1]], [[F(0)]], [[F(-1)]], [F(1)])
        with self.assertRaises(ValueError):
            separable_majorant([[1, 2]], [[F(0)]], [[F(1)]], [F(1)])

    def test_taylor_majorant_on_a_quadratic_loss(self) -> None:
        """A1/A2 hold exactly for a quadratic loss with constant Hessian H and Gamma = |H| blocks."""
        rng = random.Random(25)
        d = 2
        for _ in range(100):
            m = 2
            h = [[F(0)] * (m * d) for _ in range(m * d)]
            for a in range(m * d):
                for b in range(a, m * d):
                    h[a][b] = h[b][a] = F(rng.randint(-4, 4))
            g = [F(rng.randint(-3, 3)) for _ in range(m * d)]
            deltas = [
                [[F(rng.randint(-3, 3)) for _ in range(d)] for _ in range(3)] for _ in range(m)
            ]

            def nrm(v: list[F]) -> F:
                return sum((x * x for x in v), F(0))

            # operator-norm bound of block ij by its Frobenius norm (a valid upper bound)
            def op_bound_sq(i: int, j: int) -> F:
                return sum((h[i * d + a][j * d + b] ** 2 for a in range(d) for b in range(d)), F(0))

            # Gamma_ij = frob (not rational in general): use squared-root-free envelope with
            # Gamma_ij <= bound b_ij where b_ij**2 >= frob**2; pick integer b_ij.
            def ceil_sqrt(x: F) -> F:
                r = F(math.isqrt(int(x) + 1))
                while r * r < x:
                    r += 1
                return r

            gam_mat = [[ceil_sqrt(op_bound_sq(i, j)) for j in range(m)] for i in range(m)]
            gamma = [sum(gam_mat[i][j] for j in range(m)) for i in range(m)]
            for pick in itertools.product(range(3), repeat=m):
                vec = [x for i in range(m) for x in deltas[i][pick[i]]]
                loss = sum((g[a] * vec[a] for a in range(m * d)), F(0)) + F(1, 2) * sum(
                    (vec[a] * h[a][b] * vec[b] for a in range(m * d) for b in range(m * d)), F(0)
                )
                up = sum(
                    (
                        sum((g[i * d + a] * deltas[i][pick[i]][a] for a in range(d)), F(0))
                        + gamma[i] * nrm(deltas[i][pick[i]]) / 2
                        for i in range(m)
                    ),
                    F(0),
                )
                lo = sum(
                    (
                        sum((g[i * d + a] * deltas[i][pick[i]][a] for a in range(d)), F(0))
                        - gamma[i] * nrm(deltas[i][pick[i]]) / 2
                        for i in range(m)
                    ),
                    F(0),
                )
                self.assertLessEqual(lo, loss)
                self.assertLessEqual(loss, up)


class CrossTermTests(unittest.TestCase):
    def test_exact_moments_by_enumeration_over_sign_perturbations(self) -> None:
        rng = random.Random(26)
        d, m = 2, 3
        for _ in range(10):
            h = [[F(0)] * (m * d) for _ in range(m * d)]
            for a in range(m * d):
                for b in range(a, m * d):
                    h[a][b] = h[b][a] = F(rng.randint(-3, 3))
            scales = [F(rng.randint(1, 4), 2) for _ in range(m)]
            blocks = [
                [[[h[i * d + a][j * d + b] for b in range(d)] for a in range(d)] for j in range(m)]
                for i in range(m)
            ]
            signs = list(itertools.product((-1, 1), repeat=m * d))
            vals = []
            for (
                sg
            ) in signs:  # D_i = s_i * eps_i, eps uniform on {-1,1}^d: zero mean, E[DD^T] = s^2 I
                vec = [scales[a // d] * sg[a] for a in range(m * d)]
                cross = (
                    sum(
                        (
                            vec[a] * h[a][b] * vec[b]
                            for a in range(m * d)
                            for b in range(m * d)
                            if a // d != b // d
                        ),
                        F(0),
                    )
                    / 2
                )
                vals.append(cross)
            mean = sum(vals, F(0)) / len(vals)
            var = sum((v - mean) ** 2 for v in vals) / len(vals)
            self.assertEqual((mean, var), cross_term_moments(blocks, scales))


if __name__ == "__main__":
    unittest.main()
