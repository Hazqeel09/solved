"""Tests for aliasing, jitter attenuation, Poisson clutter, and Wald's identity / SPRT bound."""

from __future__ import annotations

import cmath
import math
import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.event_spectral import (
    alias_class,
    are_aliased,
    brute_force_expectation,
    jitter_phasor_attenuation,
    max_jitter_for_attenuation,
    nyquist_folded_alias,
    poisson_kl_rate,
    tree_expectation,
    wald_identity_residual,
    wald_stopping_lower_bounds,
)

F = Fraction


def threshold_stop(a: int, b: int):
    """SPRT-type rule on a binary alphabet: stop when (#ones - #zeros) hits +a or -b."""

    def stop(hist: tuple[int, ...]) -> bool:
        d = sum(1 if x == 1 else -1 for x in hist)
        return d >= a or d <= -b

    return stop


class AliasingTests(unittest.TestCase):
    def test_nyquist_aliasing_exact_collision(self) -> None:
        fs, f_true = F(1000), F(650)
        f_alias = nyquist_folded_alias(f_true, fs)
        self.assertEqual(f_alias, F(350))
        for n in range(-10, 11):
            c1 = math.cos(2.0 * math.pi * float(f_true) * n / float(fs))
            c2 = math.cos(2.0 * math.pi * float(f_alias) * n / float(fs))
            self.assertAlmostEqual(c1, c2, places=12)

    def test_dft_alias_iff_against_complex_exponentials(self) -> None:
        # Independent oracle: evaluate the complex exponentials numerically.
        for n_samp in (1, 2, 3, 5, 8):
            for k1 in range(-9, 10):
                for k2 in range(-9, 10):
                    same = all(
                        abs(
                            cmath.exp(2j * math.pi * k1 * n / n_samp)
                            - cmath.exp(2j * math.pi * k2 * n / n_samp)
                        )
                        < 1e-9
                        for n in range(-n_samp, 2 * n_samp)
                    )
                    self.assertEqual(same, are_aliased(k1, k2, n_samp), (n_samp, k1, k2))

    def test_alias_classes_count_and_validation(self) -> None:
        for n_samp in (1, 4, 7):
            self.assertEqual({alias_class(k, n_samp) for k in range(-50, 50)}, set(range(n_samp)))
        with self.assertRaises(ValueError):
            alias_class(3, 0)
        with self.assertRaises(ValueError):
            nyquist_folded_alias(F(400), F(1000))


class JitterClutterTests(unittest.TestCase):
    def test_jitter_attenuation(self) -> None:
        f0, delta = 600.0, 0.05
        sigma_max = max_jitter_for_attenuation(f0, delta)
        self.assertAlmostEqual(jitter_phasor_attenuation(f0, sigma_max), 1.0 - delta, places=12)
        # Independent check of the Gaussian characteristic function by numerical quadrature.
        sigma, f = 3e-4, 500.0
        m = 4000
        lo, hi = -8 * sigma, 8 * sigma
        h = (hi - lo) / m
        acc = 0.0
        for i in range(m + 1):
            x = lo + i * h
            w = 0.5 if i in (0, m) else 1.0
            dens = math.exp(-x * x / (2 * sigma * sigma)) / (sigma * math.sqrt(2 * math.pi))
            acc += w * dens * math.cos(2 * math.pi * f * x)
        self.assertAlmostEqual(acc * h, jitter_phasor_attenuation(f, sigma), places=8)

    def test_poisson_kl_clutter_degradation(self) -> None:
        self.assertAlmostEqual(poisson_kl_rate(500.0, 500.0), 0.0, places=15)
        d0 = poisson_kl_rate(800.0, 400.0)
        d_clut = poisson_kl_rate(1000.0, 600.0)
        self.assertGreater(d0, d_clut)
        self.assertGreater(d_clut, 0.0)
        with self.assertRaises(ValueError):
            poisson_kl_rate(0.0, 1.0)


class WaldTests(unittest.TestCase):
    def test_tree_equals_product_space_enumeration(self) -> None:
        q = (F(1, 3), F(2, 3))
        for a, b, t in [(2, 2, 6), (1, 3, 5), (3, 1, 7), (2, 2, 0), (2, 2, 1)]:
            stop = threshold_stop(a, b)
            for f in (lambda h: F(len(h)), lambda h: F(sum(h)), lambda h: F(int(len(h) % 2 == 0))):
                self.assertEqual(
                    tree_expectation(q, stop, t, f), brute_force_expectation(q, stop, t, f)
                )

    def test_wald_identity_exact_random(self) -> None:
        rng = random.Random(20261206)
        for _ in range(25):
            k = rng.choice([2, 3])
            raw = [rng.randint(1, 5) for _ in range(k)]
            q = tuple(F(r, sum(raw)) for r in raw)
            z = [F(rng.randint(-6, 6), rng.randint(1, 4)) for _ in range(k)]
            cut = rng.randint(-3, 5)
            t = rng.randint(0, 5)

            def stop(hist: tuple[int, ...], z=z, cut=cut) -> bool:
                return sum((z[x] for x in hist), F(0)) >= cut or len(hist) == 3 and cut > 4

            self.assertEqual(wald_identity_residual(q, z, stop, t), 0)
            # same quantity from the brute-force oracle
            mu = sum(q[x] * z[x] for x in range(k))
            e_s = brute_force_expectation(q, stop, t, lambda h: sum((z[x] for x in h), F(0)))
            e_n = brute_force_expectation(q, stop, t, lambda h: F(len(h)))
            self.assertEqual(e_s, mu * e_n)

    def test_wald_identity_fails_for_clairvoyant_rule(self) -> None:
        # A rule that peeks at the next draw is not a stopping time: identity breaks.
        z = [F(0), F(1)]
        # tau = 1 if X_2 = 1 else 2  (depends on the future)  -> E[S_tau] != mu E[tau]
        e_s = F(0)
        e_n = F(0)
        for x1 in (0, 1):
            for x2 in (0, 1):
                p = F(1, 4)
                tau = 1 if x2 == 1 else 2
                s = z[x1] if tau == 1 else z[x1] + z[x2]
                e_s += p * s
                e_n += p * tau
        self.assertNotEqual(e_s, F(1, 2) * e_n)

    def test_sprt_lower_bound_exact_enumeration(self) -> None:
        # H1: P(1)=2/3, H0: P(1)=1/3 ;  LLR = (n1 - n0) log 2 ; accept H1 when the walk hits +a.
        q1, q0 = (F(1, 3), F(2, 3)), (F(2, 3), F(1, 3))
        checked = 0
        kl = iv.mpf(2) / 3 * iv.log(2) + iv.mpf(1) / 3 * iv.log(iv.mpf(1) / 2)  # KL(q1||q0)
        for a, b, t in [(1, 1, 3), (2, 2, 6), (3, 2, 7), (2, 4, 8)]:
            stop = threshold_stop(a, b)

            def accept(h: tuple[int, ...]) -> F:
                return F(int(sum(1 if x == 1 else -1 for x in h) >= a))

            e_tau = tree_expectation(q1, stop, t, lambda h: F(len(h)))
            p1 = brute_force_expectation(q1, stop, t, accept)
            p0 = brute_force_expectation(q0, stop, t, accept)
            self.assertEqual(p1, tree_expectation(q1, stop, t, accept))
            if not (0 < p0 < 1 and 0 < p1 < 1):
                continue
            a1, a0 = iv.mpf(p1.numerator) / p1.denominator, iv.mpf(p0.numerator) / p0.denominator
            binkl = a1 * iv.log(a1 / a0) + (1 - a1) * iv.log((1 - a1) / (1 - a0))
            rhs = kl * (iv.mpf(e_tau.numerator) / e_tau.denominator)
            if e_tau == 1:  # tau = 1 surely: the bound is an exact equality, intervals must overlap
                self.assertLessEqual(binkl.a, rhs.b, (a, b, t))
                self.assertLessEqual(rhs.a, binkl.b, (a, b, t))
            else:  # rigorous strict separation (non-equality cases)
                self.assertLess(binkl.b, rhs.a, (a, b, t))
            checked += 1
        self.assertGreaterEqual(checked, 3)

    def test_sprt_floor_function_validation(self) -> None:
        ln2_floor, exact_lb = wald_stopping_lower_bounds(alpha=0.001, beta=0.05, d_kl=0.3)
        self.assertGreater(exact_lb, ln2_floor)
        with self.assertRaises(ValueError):
            wald_stopping_lower_bounds(0.5, 0.5, 1.0)
        with self.assertRaises(ValueError):
            tree_expectation((F(1, 2), F(1, 3)), lambda h: False, 2, len)
        with self.assertRaises(ValueError):
            tree_expectation((F(1, 2), F(1, 2)), lambda h: False, -1, len)


if __name__ == "__main__":
    unittest.main()
