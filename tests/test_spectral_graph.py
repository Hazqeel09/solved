"""Tests for the Laplacian energy identities and the Cheeger inequalities.

Oracles: the Cheeger constant by brute force over all vertex subsets, and the second eigenvalue of
L x = lambda D x by exact eigenvalue counting (characteristic polynomial, Descartes' rule, Sylvester
inertia), all in rational arithmetic. Known spectra of cycles, complete graphs and paths are used
to validate the oracle itself.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.spectral_graph import (
    cheeger_certificate,
    cheeger_constant,
    count_pencil_eigenvalues,
    cut_conductance_rayleigh,
    degree_vector,
    lambda2_bracket,
    laplacian_energy,
    min_sweep_conductance,
    normalized_rayleigh_quotient,
)

F = Fraction


def _matrix(rows: list[list[int]]) -> list[list[Fraction]]:
    return [[F(v) for v in row] for row in rows]


def _cycle(n: int) -> list[list[Fraction]]:
    return _matrix([[1 if (i - j) % n in (1, n - 1) else 0 for j in range(n)] for i in range(n)])


def _complete(n: int) -> list[list[Fraction]]:
    return _matrix([[0 if i == j else 1 for j in range(n)] for i in range(n)])


def _path(n: int) -> list[list[Fraction]]:
    return _matrix([[1 if abs(i - j) == 1 else 0 for j in range(n)] for i in range(n)])


def _random_graph(rng: random.Random, n: int) -> list[list[Fraction]]:
    while True:
        w = [[F(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                value = F(rng.randint(0, 4), rng.randint(1, 3))
                if i == j and rng.random() < 0.7:
                    value = F(0)
                w[i][j] = w[j][i] = value
        if all(d > 0 for d in degree_vector(w)):
            return w


class EigenvalueOracleTests(unittest.TestCase):
    """The oracle must reproduce spectra known in closed form."""

    def test_cycle_spectrum(self) -> None:
        # normalized Laplacian of C4 has eigenvalues 0, 1, 1, 2
        c4 = _cycle(4)
        self.assertEqual(count_pencil_eigenvalues(c4, F(0), strict=False), 1)
        self.assertEqual(count_pencil_eigenvalues(c4, F(1), strict=True), 1)
        self.assertEqual(count_pencil_eigenvalues(c4, F(1), strict=False), 3)
        self.assertEqual(count_pencil_eigenvalues(c4, F(2), strict=False), 4)
        self.assertEqual(count_pencil_eigenvalues(c4, F(2), strict=True), 3)

    def test_complete_graph_and_path(self) -> None:
        # K4: eigenvalues 0 and 4/3 (x3)
        k4 = _complete(4)
        self.assertEqual(count_pencil_eigenvalues(k4, F(4, 3), strict=True), 1)
        self.assertEqual(count_pencil_eigenvalues(k4, F(4, 3), strict=False), 4)
        # P3: eigenvalues 0, 1, 2
        p3 = _path(3)
        self.assertEqual(count_pencil_eigenvalues(p3, F(1), strict=False), 2)
        self.assertEqual(count_pencil_eigenvalues(p3, F(1), strict=True), 1)
        lo, hi = lambda2_bracket(p3, F(1, 10**12))
        self.assertLessEqual(lo, 1)
        self.assertGreaterEqual(hi, 1)
        self.assertLessEqual(hi - lo, F(1, 10**12))

    def test_all_eigenvalues_in_zero_two(self) -> None:
        rng = random.Random(7)
        for _ in range(15):
            w = _random_graph(rng, rng.randint(2, 5))
            n = len(w)
            self.assertEqual(count_pencil_eigenvalues(w, F(0), strict=True), 0)
            self.assertEqual(count_pencil_eigenvalues(w, F(2), strict=False), n)


class CheegerTests(unittest.TestCase):
    def test_k2_attains_easy_equality(self) -> None:
        # K2: lambda_2 = 2, h = 1, so lambda_2/2 = h (the easy inequality holds with equality)
        k2 = _matrix([[0, 1], [1, 0]])
        h, _ = cheeger_constant(k2)
        self.assertEqual(h, 1)
        self.assertEqual(count_pencil_eigenvalues(k2, F(2), strict=False), 2)
        self.assertEqual(count_pencil_eigenvalues(k2, F(2), strict=True), 1)
        cert = cheeger_certificate(k2)
        self.assertTrue(cert["easy"] and cert["hard"])

    def test_named_graphs(self) -> None:
        graphs = {
            "P4": _path(4),
            "P5": _path(5),
            "C5": _cycle(5),
            "C6": _cycle(6),
            "K4": _complete(4),
            "K5": _complete(5),
            "star": _matrix([[0, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0]]),
            "weighted triangle": _matrix([[0, 3, 1], [3, 0, 2], [1, 2, 0]]),
            "barbell": _matrix(
                [
                    [0, 1, 1, 0, 0, 0],
                    [1, 0, 1, 0, 0, 0],
                    [1, 1, 0, 1, 0, 0],
                    [0, 0, 1, 0, 1, 1],
                    [0, 0, 0, 1, 0, 1],
                    [0, 0, 0, 1, 1, 0],
                ]
            ),
        }
        for name, w in graphs.items():
            with self.subTest(graph=name):
                cert = cheeger_certificate(w)
                self.assertTrue(cert["easy"], name)
                self.assertTrue(cert["hard"], name)

    def test_known_cheeger_constants(self) -> None:
        # C6: best set is a path of 3 vertices: cut 2, vol 6 -> h = 1/3
        self.assertEqual(cheeger_constant(_cycle(6))[0], F(1, 3))
        # K4: S = 2 vertices, cut 4, vol 6 -> 2/3 (smaller sets have larger ratio)
        self.assertEqual(cheeger_constant(_complete(4))[0], F(2, 3))

    def test_disconnected_graph_has_zero_lambda2_and_zero_h(self) -> None:
        two_edges = _matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
        self.assertEqual(cheeger_constant(two_edges)[0], 0)
        lo, hi = lambda2_bracket(two_edges, F(1, 100))
        self.assertEqual(lo, 0)
        self.assertLessEqual(hi, F(1, 100))
        cert = cheeger_certificate(two_edges)
        self.assertTrue(cert["easy"] and cert["hard"])

    def test_random_weighted_graphs(self) -> None:
        rng = random.Random(20261206)
        for _ in range(40):
            w = _random_graph(rng, rng.randint(2, 5))
            cert = cheeger_certificate(w)
            self.assertTrue(cert["easy"])
            self.assertTrue(cert["hard"])

    def test_bracket_is_consistent_with_counts(self) -> None:
        rng = random.Random(3)
        for _ in range(12):
            w = _random_graph(rng, rng.randint(3, 5))
            lo, hi = lambda2_bracket(w, F(1, 10**6))
            self.assertLessEqual(hi - lo, F(1, 10**6))
            self.assertGreaterEqual(count_pencil_eigenvalues(w, hi, strict=False), 2)
            if lo > 0:
                self.assertLess(count_pencil_eigenvalues(w, lo, strict=False), 2)

    def test_variational_lambda2_is_minimum_over_orthogonal_vectors(self) -> None:
        # Every vector x with sum d_i x_i = 0 has Rayleigh quotient >= lambda_2, and the
        # eigenvalue-counting value is therefore a lower bound that random vectors approach.
        rng = random.Random(11)
        for _ in range(25):
            n = rng.randint(3, 5)
            w = _random_graph(rng, n)
            deg = degree_vector(w)
            x = [F(rng.randint(-6, 6), rng.randint(1, 4)) for _ in range(n)]
            mean = sum(d * v for d, v in zip(deg, x, strict=True)) / sum(deg)
            x = [v - mean for v in x]
            self.assertEqual(sum(d * v for d, v in zip(deg, x, strict=True)), 0)
            if all(v == 0 for v in x):
                continue
            rq = normalized_rayleigh_quotient(w, x)
            self.assertGreaterEqual(count_pencil_eigenvalues(w, rq, strict=False), 2)

    def test_cut_indicator_is_orthogonal_and_below_twice_conductance(self) -> None:
        rng = random.Random(5)
        for _ in range(20):
            n = rng.randint(3, 5)
            w = _random_graph(rng, n)
            h, subset = cheeger_constant(w)
            res = cut_conductance_rayleigh(w, set(subset))
            self.assertEqual(res["orth"], 0)
            self.assertEqual(res["rayleigh"], res["exact_formula"])
            self.assertLessEqual(res["rayleigh"], 2 * h)
            self.assertGreaterEqual(count_pencil_eigenvalues(w, res["rayleigh"], strict=False), 2)

    def test_hard_direction_via_sweep_on_sorted_vectors(self) -> None:
        # the sweep lemma: phi_min^2/2 <= R(f) for sorted nonnegative f ending in 0
        rng = random.Random(17)
        for _ in range(25):
            n = rng.randint(3, 5)
            w = _random_graph(rng, n)
            vals = sorted((F(rng.randint(0, 9)) for _ in range(n - 1)), reverse=True)
            f = [*vals, F(0)]
            if all(v == 0 for v in f):
                continue
            phi, rq = min_sweep_conductance(w, f)
            self.assertLessEqual(phi * phi / 2, rq)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            cheeger_constant(_matrix([[0]]))
        with self.assertRaises(ValueError):
            # isolated vertex: degree zero
            count_pencil_eigenvalues(_matrix([[0, 0], [0, 0]]), F(1), strict=True)
        with self.assertRaises(ValueError):
            lambda2_bracket(_matrix([[1]]))
        with self.assertRaises(ValueError):
            cheeger_constant([[F(0), F(1)], [F(2), F(0)]])


class LaplacianIdentityTests(unittest.TestCase):
    def test_energy_identity_random(self) -> None:
        rng = random.Random(1)
        for _ in range(30):
            n = rng.randint(2, 5)
            w = _random_graph(rng, n)
            x = [F(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(n)]
            quad, half = laplacian_energy(w, x)
            self.assertEqual(quad, half)
            self.assertGreaterEqual(half, 0)
            # normalized ceiling E <= 2 sum d x^2
            deg = degree_vector(w)
            self.assertLessEqual(half, 2 * sum(d * v * v for d, v in zip(deg, x, strict=True)))

    def test_bipartite_ceiling_attained_and_non_bipartite_strict(self) -> None:
        c4 = _cycle(4)
        x_bip = [F(1), F(-1), F(1), F(-1)]
        self.assertEqual(normalized_rayleigh_quotient(c4, x_bip), 2)
        k3 = _complete(3)
        self.assertLess(normalized_rayleigh_quotient(k3, [F(1), F(-1), F(0)]), 2)

    def test_zero_energy_iff_constant_on_edges(self) -> None:
        two = _matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
        self.assertEqual(laplacian_energy(two, [F(1), F(1), F(5), F(5)])[1], 0)
        self.assertGreater(laplacian_energy(two, [F(1), F(2), F(5), F(5)])[1], 0)

    def test_edge_monotonicity(self) -> None:
        rng = random.Random(9)
        for _ in range(20):
            n = rng.randint(2, 5)
            w = _random_graph(rng, n)
            w2 = [row[:] for row in w]
            for i in range(n):
                for j in range(i, n):
                    bump = F(rng.randint(0, 3))
                    w2[i][j] += bump
                    if i != j:
                        w2[j][i] += bump
            x = [F(rng.randint(-5, 5)) for _ in range(n)]
            self.assertLessEqual(laplacian_energy(w, x)[1], laplacian_energy(w2, x)[1])

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            laplacian_energy([[F(0), F(-1)], [F(-1), F(0)]], [F(1), F(0)])
        with self.assertRaises(ValueError):
            cut_conductance_rayleigh(_matrix([[0, 1], [1, 0]]), set())
        with self.assertRaises(ValueError):
            min_sweep_conductance(_matrix([[0, 1], [1, 0]]), [F(1), F(1)])


if __name__ == "__main__":
    unittest.main()
