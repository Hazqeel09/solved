"""Tests for the discrete Transition Path Theory results, with independent oracles.

Oracles: sympy exact linear solves, star-mesh (Schur complement) network reduction,
closed-form series/parallel networks, and exact Fraction identities.
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

import sympy

from solved.mpmath_scope import iv_workdps
from solved.transition_path import (
    committor_flow_exact,
    cutset_conductance_exact,
    dirichlet_energy_exact,
    reaches_boundary,
    remd_gaussian_acceptance_ceiling,
    solve_committor_exact,
    thomson_flow_energy_exact,
    verify_harmonic_committor_exact,
)


def random_network(rng: random.Random, n: int, density: float = 0.6) -> list[list[Fraction]]:
    c = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < density:
                w = Fraction(rng.randint(1, 9), rng.randint(1, 5))
                c[i][j] = c[j][i] = w
    return c


def sympy_committor(c, a_set, b_set):
    """Independent oracle: solve the Laplace system with sympy rationals."""
    n = len(c)
    interior = [i for i in range(n) if i not in a_set and i not in b_set]
    pos = {v: k for k, v in enumerate(interior)}
    m = len(interior)
    M = sympy.zeros(m, m)
    rhs = sympy.zeros(m, 1)
    for v in interior:
        r = pos[v]
        M[r, r] += sympy.Rational(sum(c[v]).numerator, sum(c[v]).denominator)
        for j in range(n):
            w = sympy.Rational(c[v][j].numerator, c[v][j].denominator)
            if j in pos:
                M[r, pos[j]] -= w
            elif j in b_set:
                rhs[r] += w
    sol = M.LUsolve(rhs) if m else sympy.zeros(0, 1)
    q = [sympy.Integer(0)] * n
    for j in b_set:
        q[j] = sympy.Integer(1)
    for v in interior:
        q[v] = sol[pos[v]]
    return [Fraction(int(x.p), int(x.q)) for x in q]


def star_mesh_effective_conductance(c, a_set, b_set):
    """Independent oracle: eliminate interior vertices (star-mesh transform), then merge A, B.

    Returns the effective conductance between the A-cluster and the B-cluster, which equals
    the Dirichlet energy of the committor.
    """
    n = len(c)
    g = {(i, j): Fraction(c[i][j]) for i in range(n) for j in range(n) if i != j}
    alive = set(range(n))
    interior = [i for i in range(n) if i not in a_set and i not in b_set]
    for v in interior:
        total = sum(g[(v, j)] for j in alive if j != v)
        alive.remove(v)
        if total == 0:
            continue
        for i in alive:
            for j in alive:
                if i < j:
                    add = g[(i, v)] * g[(v, j)] / total
                    g[(i, j)] += add
                    g[(j, i)] += add
    return sum(g[(i, j)] for i in a_set for j in b_set)


class CommittorExistenceUniqueness(unittest.TestCase):
    def test_random_networks_match_sympy_and_star_mesh(self) -> None:
        rng = random.Random(20261206)
        checked = 0
        for _ in range(60):
            n = rng.randint(3, 7)
            c = random_network(rng, n)
            verts = list(range(n))
            rng.shuffle(verts)
            a_set = set(verts[: rng.randint(1, 2)])
            b_set = set(verts[2 : 2 + rng.randint(1, 2)]) - a_set
            if not b_set or not reaches_boundary(c, a_set, b_set):
                continue
            q = solve_committor_exact(c, sorted(a_set), sorted(b_set))
            self.assertEqual(q, sympy_committor(c, a_set, b_set))
            self.assertEqual(verify_harmonic_committor_exact(c, q, sorted(a_set), sorted(b_set)), 0)
            # maximum principle (Lean: committor_bounds)
            self.assertTrue(all(0 <= x <= 1 for x in q))
            energy = dirichlet_energy_exact(c, q)
            self.assertEqual(energy, star_mesh_effective_conductance(c, a_set, b_set))
            checked += 1
        self.assertGreater(checked, 25)

    def test_series_chain_closed_form(self) -> None:
        # chain with conductances 2, 6: q1 = 3/4, E = c1 c2 /(c1 + c2) = 3/2
        c = [[0, 2, 0], [2, 0, 6], [0, 6, 0]]
        q = solve_committor_exact(c, [0], [2])
        self.assertEqual(q, [0, Fraction(3, 4), 1])
        self.assertEqual(dirichlet_energy_exact(c, q), Fraction(3, 2))

    def test_uniqueness_via_pythagoras(self) -> None:
        # any other boundary-matched potential has strictly larger energy, E(q) = E(q*) + E(q - q*)
        rng = random.Random(7)
        c = random_network(rng, 6, 0.8)
        a, b = [0], [5]
        if not reaches_boundary(c, a, b):
            self.skipTest("random network not connected")
        qs = solve_committor_exact(c, a, b)
        es = dirichlet_energy_exact(c, qs)
        for _ in range(20):
            q = (
                [Fraction(0)]
                + [Fraction(rng.randint(-5, 15), 10) for _ in range(4)]
                + [Fraction(1)]
            )
            h = [x - y for x, y in zip(q, qs)]
            self.assertEqual(dirichlet_energy_exact(c, q), es + dirichlet_energy_exact(c, h))
            if h != [0] * 6:
                self.assertGreater(dirichlet_energy_exact(c, q), es)

    def test_maximum_principle_fails_without_reachability(self) -> None:
        # vertex 2 is isolated: reachability fails and the Dirichlet problem is singular
        c = [[0, 1, 0, 0], [1, 0, 0, 1], [0, 0, 0, 0], [0, 1, 0, 0]]
        self.assertFalse(reaches_boundary(c, [0], [3]))
        with self.assertRaises(ValueError):
            solve_committor_exact(c, [0], [3])

    def test_boundary_only_graph(self) -> None:
        c = [[0, 5], [5, 0]]
        self.assertEqual(solve_committor_exact(c, [0], [1]), [0, 1])
        self.assertEqual(dirichlet_energy_exact(c, [0, 1]), 5)

    def test_overlapping_boundary_rejected(self) -> None:
        with self.assertRaises(ValueError):
            solve_committor_exact([[0, 1], [1, 0]], [0], [0])


class ThomsonAttainment(unittest.TestCase):
    def test_committor_flow_attains_equality(self) -> None:
        rng = random.Random(11)
        done = 0
        for _ in range(40):
            n = rng.randint(3, 7)
            c = random_network(rng, n)
            if not reaches_boundary(c, [0], [n - 1]):
                continue
            q = solve_committor_exact(c, [0], [n - 1])
            e = dirichlet_energy_exact(c, q)
            if e == 0:
                continue
            f = committor_flow_exact(c, q, [0], [n - 1])
            d, lb = thomson_flow_energy_exact(c, f, [0], [n - 1])
            self.assertEqual(e * d, 1)
            self.assertEqual(lb, e)
            # a perturbed unit flow (add a triangle circulation) has strictly larger energy
            tri = [v for v in range(n) if True][:3]
            i, j, k = tri
            if c[i][j] > 0 and c[j][k] > 0 and c[k][i] > 0:
                g = [row[:] for row in f]
                eps = Fraction(1, 7)
                for u, v in ((i, j), (j, k), (k, i)):
                    g[u][v] += eps
                    g[v][u] -= eps
                d2, lb2 = thomson_flow_energy_exact(c, g, [0], [n - 1])
                self.assertGreater(d2, d)
                self.assertLess(lb2, e)
            done += 1
        self.assertGreater(done, 15)

    def test_disconnected_a_b_has_zero_flux(self) -> None:
        c = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 2], [0, 0, 2, 0]]
        q = [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1)]
        # vertex 1 reaches A, vertex 2 reaches B
        self.assertTrue(reaches_boundary(c, [0], [3]))
        q = solve_committor_exact(c, [0], [3])
        self.assertEqual(dirichlet_energy_exact(c, q), 0)
        with self.assertRaises(ValueError):
            committor_flow_exact(c, q, [0], [3])

    def test_diamond_regression(self) -> None:
        c = [[0, 2, 2, 0], [2, 0, 0, 4], [2, 0, 0, 1], [0, 4, 1, 0]]
        q = solve_committor_exact(c, [0], [3])
        self.assertEqual(q, [0, Fraction(2, 3), Fraction(1, 3), 1])
        self.assertEqual(dirichlet_energy_exact(c, q), 2)
        self.assertLessEqual(dirichlet_energy_exact(c, q), cutset_conductance_exact(c, [0]))


class CutsetAndRemd(unittest.TestCase):
    def test_cutset_bound_all_cuts(self) -> None:
        rng = random.Random(3)
        c = random_network(rng, 6, 0.7)
        if not reaches_boundary(c, [0], [5]):
            self.skipTest("random network not connected")
        e = dirichlet_energy_exact(c, solve_committor_exact(c, [0], [5]))
        for mask in range(1 << 4):
            s = [0] + [i + 1 for i in range(4) if mask >> i & 1]
            self.assertLessEqual(e, cutset_conductance_exact(c, s))

    def test_remd_ceiling_float_sanity(self) -> None:
        # float sanity check, not a certificate
        self.assertAlmostEqual(remd_gaussian_acceptance_ceiling(0.0, 10.0, 4.0), 1.0, places=12)
        db, v = 0.5, 16.0
        ceil = remd_gaussian_acceptance_ceiling(db, db * (v / 2.0), v)
        self.assertAlmostEqual(ceil, math.exp(-(db**2) * v / 8.0), places=12)

    @iv_workdps(30)
    def test_bhattacharyya_inequality_interval(self) -> None:
        from mpmath import iv

        for k in range(-40, 41):
            x = iv.mpf(k) / 4
            lhs = min(iv.mpf(1), iv.exp(x))
            rhs = iv.exp(x / 2)
            self.assertLessEqual(lhs.b, rhs.a)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            dirichlet_energy_exact([[0, 1], [2, 0]], [0, 1])
        with self.assertRaises(ValueError):
            dirichlet_energy_exact([[0, -1], [-1, 0]], [0, 1])
        with self.assertRaises(ValueError):
            thomson_flow_energy_exact([[0, 1], [1, 0]], [[0, 1], [1, 0]], [0], [1])
        with self.assertRaises(ValueError):
            remd_gaussian_acceptance_ceiling(-0.1, 1.0, 1.0)
        with self.assertRaises(ValueError):
            reaches_boundary([[0, 1], [1, 0]], [5], [1])
        with self.assertRaises(TypeError):
            dirichlet_energy_exact([[0.0, 1], [1, 0]], [0, 1])  # type: ignore[list-item]


if __name__ == "__main__":
    unittest.main()
