"""Tests for solved.quantum_bounds, with independent exact oracles.

* Robertson / Schrodinger: exact Gaussian-rational Hermitian matrices and exact unit vectors
  (inverse stereographic projection); variance is computed two ways; the Schrodinger identity
  ``|<u,v>|^2 = cov^2 + |<[A,B]>|^2/4`` is verified with the covariance taken from the
  anticommutator.
* QFI bound: exhaustive enumeration over all ``2^n`` computational strings.
* No-cloning: exact tensor-product inner products and the exact CNOT cloner.
* Fuchs-van de Graaf (classical): TV by brute-force maximisation over all events.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction
from itertools import combinations

from mpmath import iv

from solved.quantum_bounds import (
    Cx,
    cloner_overlap_feasible,
    cnot_clone_fidelity_on_plus,
    commutator_expectation,
    cx,
    depolarizing_output_fidelity,
    expectation,
    fuchs_van_de_graaf_bounds,
    ghz_distribution,
    inner,
    jz_eigenvalues,
    law_variance,
    mat_mul,
    mat_vec,
    qfi,
    rational_unit_vector,
    reference_overlap_after_depolarizing,
    tensor,
    uncertainty_terms,
    uniform_distribution,
    variance,
    variance_moments,
)

F = Fraction

X = [[cx(0), cx(1)], [cx(1), cx(0)]]
Y = [[cx(0), cx(0, -1)], [cx(0, 1), cx(0)]]
Z = [[cx(1), cx(0)], [cx(0), cx(-1)]]


def rand_hermitian(rng: random.Random, n: int) -> list[list[Cx]]:
    m = [[cx(0)] * n for _ in range(n)]
    for i in range(n):
        m[i][i] = cx(rng.randint(-4, 4))
        for j in range(i + 1, n):
            z = cx(rng.randint(-4, 4), rng.randint(-4, 4))
            m[i][j], m[j][i] = z, z.conj()
    return m


def rand_unit(rng: random.Random, n: int) -> list[Cx]:
    return rational_unit_vector(
        [F(rng.randint(-6, 6), rng.randint(1, 4)) for _ in range(2 * n - 1)]
    )


class RobertsonTests(unittest.TestCase):
    def test_pauli_equality_case(self) -> None:
        zero = [cx(1), cx(0)]
        prod, rob, sch = uncertainty_terms(X, Y, zero)
        self.assertEqual((prod, rob, sch), (F(1), F(1), F(1)))  # saturates both bounds
        self.assertEqual(commutator_expectation(X, Y, zero), cx(0, 2))  # [X,Y] = 2iZ

    def test_pauli_slack_case(self) -> None:
        # Bloch vector (8/9, 4/9, 1/9) has n_x n_y != 0, so Robertson is strict for X, Y
        psi = rational_unit_vector([F(1), F(2), F(0)])
        prod, rob, sch = uncertainty_terms(X, Y, psi)
        self.assertEqual(rob, F(1, 81))  # <Z>^2 with <Z> = 1/9
        self.assertEqual(prod, (1 - F(64, 81)) * (1 - F(16, 81)))
        self.assertLess(rob, prod)
        self.assertLessEqual(sch, prod)
        # real amplitudes lie in the x-z plane (n_y = 0): equality again
        real = [cx(F(3, 5)), cx(F(4, 5))]
        prod2, rob2, _ = uncertainty_terms(X, Y, real)
        self.assertEqual(prod2, rob2)

    def test_random_matrices_and_states(self) -> None:
        rng = random.Random(1929)
        for n in (2, 2, 3, 3, 4):
            for _ in range(15):
                a, b = rand_hermitian(rng, n), rand_hermitian(rng, n)
                psi = rand_unit(rng, n)
                prod, rob, sch = uncertainty_terms(a, b, psi)
                self.assertLessEqual(rob, prod)  # Robertson
                self.assertLessEqual(sch, prod)  # Schrodinger
                self.assertLessEqual(rob, sch)
                # independent route to the variance
                self.assertEqual(variance(a, psi), variance_moments(a, psi))
                # textbook identity: |<u,v>|^2 = cov^2 + |<[A,B]>|^2 / 4, cov from {A,B}
                ab = mat_mul(a, b)
                ba = mat_mul(b, a)
                anti = inner(
                    psi, mat_vec([[x + y for x, y in zip(r, s)] for r, s in zip(ab, ba)], psi)
                )
                cov = anti.re / 2 - expectation(a, psi) * expectation(b, psi)
                self.assertEqual(sch, cov * cov + rob)

    def test_eigenstate_forces_zero_commutator(self) -> None:
        zero = [cx(1), cx(0)]  # eigenstate of Z
        prod, rob, sch = uncertainty_terms(Z, X, zero)
        self.assertEqual(prod, 0)
        self.assertEqual(rob, 0)
        self.assertEqual(sch, 0)

    def test_commuting_observables(self) -> None:
        rng = random.Random(3)
        a = rand_hermitian(rng, 3)
        psi = rand_unit(rng, 3)
        _, rob, sch = uncertainty_terms(a, a, psi)
        self.assertEqual(rob, 0)
        self.assertEqual(sch, variance(a, psi) ** 2)  # Cauchy-Schwarz equality for A = B

    def test_validation(self) -> None:
        psi = [cx(1), cx(0)]
        with self.assertRaises(ValueError):
            variance([[cx(0), cx(1)], [cx(0), cx(0)]], psi)  # not Hermitian
        with self.assertRaises(ValueError):
            variance(X, [cx(1), cx(1)])  # not normalised
        with self.assertRaises(ValueError):
            variance(X, [cx(1), cx(0), cx(0)])
        with self.assertRaises(ValueError):
            rational_unit_vector([F(1), F(2)])  # even number of coordinates


class QfiTests(unittest.TestCase):
    def test_ghz_attains_and_product_state_is_sql(self) -> None:
        for n in range(1, 11):
            self.assertEqual(qfi(n, ghz_distribution(n)), n * n)  # Heisenberg scaling, attained
            self.assertEqual(qfi(n, uniform_distribution(n)), n)  # |+>^n: standard quantum limit
        self.assertEqual(qfi(0, [F(1)]), 0)

    def test_bound_holds_for_random_laws(self) -> None:
        rng = random.Random(7)
        for n in range(1, 7):
            for _ in range(30):
                w = [rng.randint(0, 5) for _ in range(2**n)]
                if sum(w) == 0:
                    w[0] = 1
                p = [F(x, sum(w)) for x in w]
                self.assertLessEqual(qfi(n, p), n * n)

    def test_two_point_laws_are_below_bound_unless_balanced(self) -> None:
        for n in (1, 3, 5):
            for num in range(1, 8):
                w = F(num, 8)
                p = [F(0)] * (2**n)
                p[0], p[-1] = w, 1 - w
                self.assertEqual(qfi(n, p), 4 * w * (1 - w) * n * n)
                self.assertEqual(qfi(n, p) == n * n, w == F(1, 2))

    def test_variance_bound_general_intervals(self) -> None:
        rng = random.Random(17)
        for _ in range(100):
            k = rng.randint(1, 6)
            d = [F(rng.randint(-9, 9), rng.randint(1, 3)) for _ in range(k)]
            w = [rng.randint(0, 4) for _ in range(k)]
            if sum(w) == 0:
                w[0] = 1
            p = [F(x, sum(w)) for x in w]
            self.assertLessEqual(law_variance(p, d), (max(d) - min(d)) ** 2 / 4)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            ghz_distribution(0)
        with self.assertRaises(ValueError):
            law_variance([F(1, 2)], [F(1)])
        with self.assertRaises(ValueError):
            law_variance([F(1, 2), F(1, 3)], [F(0), F(1)])
        self.assertEqual(len(jz_eigenvalues(3)), 8)


class NoCloningTests(unittest.TestCase):
    def test_tensor_overlap_identity(self) -> None:
        rng = random.Random(1982)
        for n in (2, 3):
            for _ in range(20):
                psi, phi = rand_unit(rng, n), rand_unit(rng, n)
                c = inner(psi, phi)
                self.assertEqual(inner(tensor(psi, psi), tensor(phi, phi)), c * c)

    def test_overlap_constraint(self) -> None:
        self.assertFalse(cloner_overlap_feasible(cx(F(3, 5))))  # the Lean witness
        self.assertFalse(cloner_overlap_feasible(cx(F(3, 5), F(4, 5)) * cx(F(1, 2))))
        self.assertTrue(cloner_overlap_feasible(cx(0)))  # orthogonal states clone
        self.assertTrue(cloner_overlap_feasible(cx(0, 1)))  # |c| = 1 (same ray)
        self.assertTrue(cloner_overlap_feasible(cx(1)))
        with self.assertRaises(ValueError):
            cloner_overlap_feasible(cx(2))

    def test_no_admissible_junk_overlap_by_search(self) -> None:
        # c = c^2 k has the unique solution k = 1/c, whose modulus exceeds 1 when 0 < |c| < 1
        rng = random.Random(5)
        for _ in range(50):
            psi, phi = rand_unit(rng, 2), rand_unit(rng, 2)
            c = inner(psi, phi)
            if c == cx(0) or c.abs2() == 1:
                continue
            for _ in range(20):
                k = cx(F(rng.randint(-8, 8), 8), F(rng.randint(-8, 8), 8))
                if k.abs2() <= 1:
                    self.assertNotEqual(c, c * c * k)

    def test_cnot_cloner_fails_on_superposition(self) -> None:
        self.assertEqual(cnot_clone_fidelity_on_plus(), F(1, 2))


class FuchsVanDeGraafTests(unittest.TestCase):
    @staticmethod
    def tv_bruteforce(p: list[Fraction], q: list[Fraction]) -> Fraction:
        n = len(p)
        best = Fraction(0)
        for r in range(n + 1):
            for s in combinations(range(n), r):
                best = max(best, sum((p[i] - q[i] for i in s), Fraction(0)))
        return best

    def test_random_distributions(self) -> None:
        rng = random.Random(1999)
        strict = 0
        for _ in range(60):
            n = rng.randint(1, 5)
            ps, qs = [rng.randint(0, 5) for _ in range(n)], [rng.randint(0, 5) for _ in range(n)]
            if sum(ps) == 0:
                ps[0] = 1
            if sum(qs) == 0:
                qs[-1] = 1
            p, q = [F(x, sum(ps)) for x in ps], [F(x, sum(qs)) for x in qs]
            lo, tv, hi = fuchs_van_de_graaf_bounds(p, q)
            self.assertEqual(tv, self.tv_bruteforce(p, q))  # exact Fraction vs brute force
            tvi = iv.mpf(tv.numerator) / tv.denominator  # interval around the exact TV
            self.assertLessEqual(lo.a, tvi.b)  # no interval refutes the bounds
            self.assertLessEqual(tvi.a, hi.b)
            if tvi.a - lo.b > 1e-9 and hi.a - tvi.b > 1e-9:
                strict += 1  # certified strict on both sides (interval endpoints vs exact TV)
        self.assertGreater(strict, 10)

    def test_boundary_cases(self) -> None:
        lo, tv, hi = fuchs_van_de_graaf_bounds([F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)])
        self.assertLessEqual(abs(float(lo.mid)), 1e-12)  # identical laws: all three are 0
        self.assertEqual(tv, 0)
        self.assertLessEqual(float(hi.mid), 1e-6)
        lo, tv, hi = fuchs_van_de_graaf_bounds([F(1), F(0)], [F(0), F(1)])  # disjoint supports
        self.assertAlmostEqual(float(lo.mid), 1.0, places=12)
        self.assertEqual(tv, 1)
        self.assertAlmostEqual(float(hi.mid), 1.0, places=12)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            fuchs_van_de_graaf_bounds([F(1, 2), F(1, 3)], [F(1, 2), F(1, 2)])
        with self.assertRaises(ValueError):
            fuchs_van_de_graaf_bounds([F(1)], [F(1, 2), F(1, 2)])


class AffineFormulaTests(unittest.TestCase):
    def test_matrix_computation_matches_formula(self) -> None:
        rng = random.Random(8)
        for _ in range(60):
            d = rng.randint(2, 6)
            p = F(rng.randint(1, 9), 10)
            f_in = F(1, d) + (1 - F(1, d)) * F(rng.randint(1, 10), 10)
            out = depolarizing_output_fidelity(p, d, f_in)
            self.assertEqual(out, reference_overlap_after_depolarizing(p, d, f_in))
            self.assertLess(F(1, d), out)
            self.assertLess(out, f_in if f_in > F(1, d) else out + 1)

    def test_boundaries_and_validation(self) -> None:
        self.assertEqual(reference_overlap_after_depolarizing(F(1, 3), 4, F(1, 4)), F(1, 4))
        with self.assertRaises(ValueError):
            depolarizing_output_fidelity(F(0), 2, F(3, 4))
        with self.assertRaises(ValueError):
            depolarizing_output_fidelity(F(1, 2), 2, F(1, 2))  # F_in must exceed 1/d
        with self.assertRaises(ValueError):
            reference_overlap_after_depolarizing(F(1, 2), 1, F(1, 2))


if __name__ == "__main__":
    unittest.main()
