"""Tests for solved.markov_mixing.

Oracles: exact Fraction chains (powers, TV, Dirichlet form, brute-force bottleneck ratio),
exact spectra from sympy for chains with rational spectrum, and (clearly labelled
non-certificate) mpmath eigenvalues for random chains.
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction as F

import mpmath
import sympy

from solved.markov_mixing import (
    apply_chain,
    bottleneck_ratio,
    cheeger_relaxation_sandwich,
    dirichlet_form,
    inner_pi,
    mat_pow,
    spectral_mixing_time_ceiling,
    total_variation,
    tv_and_chi_square,
    validate_chain,
)


def two_state(p: F):
    return [[1 - p, p], [p, 1 - p]], [F(1, 2), F(1, 2)]


def cycle3():
    return [
        [F(1, 2), F(1, 4), F(1, 4)],
        [F(1, 4), F(1, 2), F(1, 4)],
        [F(1, 4), F(1, 4), F(1, 2)],
    ], [F(1, 3)] * 3


def cycle4():
    h, q = F(1, 2), F(1, 4)
    return [[h, q, 0 * q, q], [q, h, q, 0 * q], [0 * q, q, h, q], [q, 0 * q, q, h]], [F(1, 4)] * 4


def birth_death3():
    h = F(1, 2)
    return [[h, h, F(0)], [F(1, 4), h, F(1, 4)], [F(0), h, h]], [F(1, 4), F(1, 2), F(1, 4)]


# (name, chain, exact spectrum other than the eigenvalue 1)
RATIONAL_CHAINS = [
    ("two_state_lazy", two_state(F(1, 5)), [F(3, 5)]),
    ("two_state_nonlazy", two_state(F(3, 4)), [F(-1, 2)]),
    ("cycle3", cycle3(), [F(1, 4), F(1, 4)]),
    ("cycle4", cycle4(), [F(1, 2), F(1, 2), F(0)]),
    ("birth_death3", birth_death3(), [F(1, 2), F(0)]),
]


def random_reversible(rng: random.Random, n: int, lazy: bool):
    """Random reversible chain from symmetric integer weights (rational, exact)."""
    W = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            W[i][j] = W[j][i] = rng.randint(0, 4)
    for i in range(n):
        W[i][(i + 1) % n] = W[(i + 1) % n][i] = max(1, W[i][(i + 1) % n])  # connected
    d = [sum(r) for r in W]
    tot = sum(d)
    P = [[F(W[i][j], d[i]) for j in range(n)] for i in range(n)]
    pi = [F(d[i], tot) for i in range(n)]
    if lazy:
        P = [[(P[i][j] + (1 if i == j else 0)) / 2 for j in range(n)] for i in range(n)]
    return P, pi, W, d


@mpmath.workdps(30)
def float_spectrum(P, pi):
    """NON-CERTIFICATE: eigenvalues of the symmetrisation D^{1/2} P D^{-1/2} via mpmath."""
    n = len(pi)
    S = mpmath.matrix(n, n)
    for i in range(n):
        for j in range(n):
            S[i, j] = (
                mpmath.mpf(P[i][j].numerator)
                / P[i][j].denominator
                * mpmath.sqrt(mpmath.mpf(pi[i].numerator) / pi[i].denominator)
                / mpmath.sqrt(mpmath.mpf(pi[j].numerator) / pi[j].denominator)
            )
    ev = sorted(float(x) for x in mpmath.eigsy(S, eigvals_only=True))
    return ev  # ascending; largest is 1


class ChainValidation(unittest.TestCase):
    def test_all_fixture_chains_are_valid_and_spectrum_matches_sympy(self):
        for name, (P, pi), others in RATIONAL_CHAINS:
            with self.subTest(name):
                validate_chain(P, pi)
                ev = sympy.Matrix(
                    [[sympy.Rational(x.numerator, x.denominator) for x in r] for r in P]
                ).eigenvals()
                spec = sorted(
                    [sympy.Rational(k) for k, mult in ev.items() for _ in range(mult)], key=float
                )
                claimed = sorted(
                    [sympy.Integer(1)]
                    + [sympy.Rational(x.numerator, x.denominator) for x in others],
                    key=float,
                )
                self.assertEqual(spec, claimed)

    def test_invalid_chains(self):
        P, pi = two_state(F(1, 5))
        with self.assertRaises(ValueError):
            validate_chain(P, [F(1, 3), F(2, 3)])  # not stationary / detailed balance
        with self.assertRaises(ValueError):
            validate_chain([[F(1, 2), F(1, 3)], [F(1, 2), F(1, 2)]], pi)  # row sum
        with self.assertRaises(ValueError):
            validate_chain(P, [F(1), F(0)])  # pi not positive
        with self.assertRaises(ValueError):
            validate_chain([[F(1, 2), F(1, 2), F(0)]], pi)  # shape
        with self.assertRaises(ValueError):
            validate_chain([[F(3, 2), F(-1, 2)], [F(-1, 2), F(3, 2)]], pi)  # negative entry
        with self.assertRaises(ValueError):
            # irreversible 3-cycle (uniform pi is stationary but detailed balance fails)
            validate_chain(
                [[F(0), F(1), F(0)], [F(0), F(0), F(1)], [F(1), F(0), F(0)]], [F(1, 3)] * 3
            )
        with self.assertRaises(ValueError):
            total_variation(P, pi, 5, 1)
        with self.assertRaises(ValueError):
            mat_pow(P, -1)


class ContractionAndTV(unittest.TestCase):
    def test_l2_contraction_exact(self):
        """||P^t f - pi f||^2 <= (lam*^2)^t ||f - pi f||^2 with lam* the exact |second| eigenvalue."""
        rng = random.Random(2026)
        for name, (P, pi), others in RATIONAL_CHAINS:
            lam = max(abs(x) for x in others)
            n = len(pi)
            for _ in range(15):
                f = [F(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(n)]
                m = inner_pi(pi, [F(1)] * n, f)
                var0 = inner_pi(pi, [x - m for x in f], [x - m for x in f])
                Pt = f
                for t in range(7):
                    mt = inner_pi(pi, [F(1)] * n, Pt)
                    self.assertEqual(mt, m)  # mean preserved
                    vt = inner_pi(pi, [x - m for x in Pt], [x - m for x in Pt])
                    self.assertLessEqual(vt, (lam * lam) ** t * var0, msg=(name, t))
                    Pt = apply_chain(P, Pt)

    def test_tv_bound_exact_and_sharp_two_state(self):
        for name, (P, pi), others in RATIONAL_CHAINS:
            lam = max(abs(x) for x in others)
            n = len(pi)
            for x in range(n):
                for t in range(0, 9):
                    two_tv = 2 * total_variation(P, pi, x, t)
                    bound = (lam * lam) ** t * (1 / pi[x] - 1)
                    self.assertLessEqual(two_tv**2, bound, msg=(name, x, t))
        # symmetric 2-state chain: equality (2TV)^2 = lam^{2t} (1/pi_x - 1)
        P, pi = two_state(F(1, 5))
        for t in range(8):
            self.assertEqual((2 * total_variation(P, pi, 0, t)) ** 2, F(3, 5) ** (2 * t))

    def test_tv_cauchy_schwarz_random(self):
        rng = random.Random(7)
        for _ in range(200):
            n = rng.randint(1, 6)
            w = [rng.randint(1, 9) for _ in range(n)]
            pi = [F(a, sum(w)) for a in w]
            v = [rng.randint(0, 9) for _ in range(n)]
            if sum(v) == 0:
                v[0] = 1
            mu = [F(a, sum(v)) for a in v]
            two_tv, chi2 = tv_and_chi_square(pi, mu)
            self.assertLessEqual(two_tv**2, chi2)
        # equality when mu = pi, and a case where the inequality is strict
        pi = [F(1, 4), F(1, 4), F(1, 2)]
        self.assertEqual(tv_and_chi_square(pi, pi), (F(0), F(0)))
        two_tv, chi2 = tv_and_chi_square(pi, [F(1, 2), F(1, 4), F(1, 4)])
        self.assertLess(two_tv**2, chi2)
        with self.assertRaises(ValueError):
            tv_and_chi_square([], [])
        with self.assertRaises(ValueError):
            tv_and_chi_square([F(1, 2), F(1, 2)], [F(1)])
        with self.assertRaises(ValueError):
            tv_and_chi_square([F(0), F(1)], [F(1, 2), F(1, 2)])

    def test_random_lazy_chains_float_spectrum_non_certificate(self):
        """NON-CERTIFICATE (floats): TV bound with lam* from mpmath eigenvalues, 1e-12 slack."""
        rng = random.Random(11)
        for _ in range(6):
            n = rng.randint(2, 5)
            P, pi, _, _ = random_reversible(rng, n, lazy=True)
            validate_chain(P, pi)
            ev = float_spectrum(P, pi)
            lam = max(abs(ev[0]), abs(ev[-2]))  # all eigenvalues of a lazy chain are >= 0
            for x in range(n):
                for t in range(5):
                    two_tv = float(2 * total_variation(P, pi, x, t))
                    bound = lam ** (2 * t) * (1 / float(pi[x]) - 1)
                    self.assertLessEqual(two_tv**2, bound + 1e-12)


class DirichletAndGap(unittest.TestCase):
    def test_dirichlet_identity_exact(self):
        rng = random.Random(5)
        for _ in range(20):
            n = rng.randint(2, 5)
            P, pi, _, _ = random_reversible(rng, n, lazy=rng.random() < 0.5)
            f = [F(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(n)]
            lhs = dirichlet_form(P, pi, f)
            rhs = inner_pi(pi, f, f) - inner_pi(pi, f, apply_chain(P, f))
            self.assertEqual(lhs, rhs)
            self.assertGreaterEqual(lhs, 0)

    def test_self_adjoint_and_stationary(self):
        rng = random.Random(6)
        P, pi, _, _ = random_reversible(rng, 4, lazy=False)
        f = [F(rng.randint(-5, 5)) for _ in range(4)]
        g = [F(rng.randint(-5, 5)) for _ in range(4)]
        self.assertEqual(inner_pi(pi, apply_chain(P, f), g), inner_pi(pi, f, apply_chain(P, g)))
        ones = [F(1)] * 4
        self.assertEqual(inner_pi(pi, ones, apply_chain(P, f)), inner_pi(pi, ones, f))

    def test_variational_gap_equals_one_minus_second_eigenvalue(self):
        """Rayleigh quotient of mean-zero f is >= 1 - lam_2, with equality at an eigenvector."""
        rng = random.Random(8)
        for name, (P, pi), others in RATIONAL_CHAINS:
            n = len(pi)
            gap = 1 - max(others)
            for _ in range(40):
                f = [F(rng.randint(-7, 7)) for _ in range(n)]
                m = inner_pi(pi, [F(1)] * n, f)
                g = [x - m for x in f]
                norm = inner_pi(pi, g, g)
                if norm == 0:
                    continue
                self.assertGreaterEqual(dirichlet_form(P, pi, g) / norm, gap, msg=name)
        # equality at the eigenvector (1,-1) of the two-state chain
        P, pi = two_state(F(1, 5))
        f = [F(1), F(-1)]
        self.assertEqual(dirichlet_form(P, pi, f) / inner_pi(pi, f, f), F(2, 5))


class Cheeger(unittest.TestCase):
    def test_bottleneck_known_values(self):
        P, pi = two_state(F(1, 5))
        self.assertEqual(bottleneck_ratio(P, pi), F(1, 5))  # S={0}: (1/2)(1/5)/(1/2) = p
        P, pi = cycle4()
        # S={0,1}: Q = (1/4)(1/4) + (1/4)(1/4) = 1/8, pi(S)=1/2 -> 1/4 (brute force minimum)
        self.assertEqual(bottleneck_ratio(P, pi), F(1, 4))

    def test_cheeger_sandwich_rational_spectrum_exact(self):
        for name, (P, pi), others in RATIONAL_CHAINS:
            gap = 1 - max(others)
            phi = bottleneck_ratio(P, pi)
            self.assertLessEqual(gap / 2, phi, msg=name)
            self.assertLessEqual(phi * phi, 2 * gap, msg=name)  # Phi <= sqrt(2 gamma)
            lo, hi = cheeger_relaxation_sandwich(phi)
            self.assertLessEqual(lo, 1 / gap, msg=name)
            self.assertLessEqual(1 / gap, hi, msg=name)

    def test_cheeger_random_float_non_certificate(self):
        """NON-CERTIFICATE: gamma from mpmath eigenvalues, exact Phi*, 1e-12 slack."""
        rng = random.Random(21)
        for _ in range(10):
            n = rng.randint(2, 6)
            P, pi, _, _ = random_reversible(rng, n, lazy=False)
            gap = 1 - float_spectrum(P, pi)[-2]
            phi = float(bottleneck_ratio(P, pi))
            self.assertLessEqual(gap / 2, phi + 1e-12)
            self.assertLessEqual(phi, math.sqrt(2 * gap) + 1e-12)

    def test_cheeger_invalid_and_degenerate(self):
        with self.assertRaises(ValueError):
            cheeger_relaxation_sandwich(F(0))
        with self.assertRaises(ValueError):
            cheeger_relaxation_sandwich(F(3, 2))
        with self.assertRaises(ValueError):
            bottleneck_ratio([[F(1)]], [F(1)])  # single state: no admissible set
        # disconnected chain: Phi* = 0 and gap = 0 (the inequalities hold with equality)
        P = [[F(1), F(0)], [F(0), F(1)]]
        self.assertEqual(bottleneck_ratio(P, [F(1, 2), F(1, 2)]), 0)


class MixingTimeCeiling(unittest.TestCase):
    def test_ceiling_implies_tv_below_eps(self):
        p = F(1, 5)
        P, pi = two_state(p)
        gamma = float(2 * p)
        for eps in (0.25, 0.05, 0.001):
            t = math.ceil(spectral_mixing_time_ceiling(gamma, 0.5, eps))
            self.assertLessEqual(total_variation(P, pi, 0, t), F(eps))

    def test_ceiling_matches_closed_form_and_validation(self):
        t = spectral_mixing_time_ceiling(0.25, 0.04, 0.05)
        self.assertAlmostEqual(math.exp(-t * 0.25) / (2.0 * math.sqrt(0.04)), 0.05, places=12)
        with self.assertRaises(ValueError):
            spectral_mixing_time_ceiling(0.0, 0.1, 0.05)
        with self.assertRaises(ValueError):
            spectral_mixing_time_ceiling(0.5, 0.0, 0.05)
        with self.assertRaises(ValueError):
            spectral_mixing_time_ceiling(0.5, 0.1, 0.0)


if __name__ == "__main__":
    unittest.main()
