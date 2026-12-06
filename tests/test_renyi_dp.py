"""Tests for solved.renyi_dp using exact discrete mechanisms and numerical integration."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved.renyi_dp import (
    adaptive_joint,
    gaussian_rdp,
    gaussian_renyi_numeric,
    iid_law,
    leq_budget,
    min_noise_variance_for_rdp,
    optimal_rdp_to_dp,
    product_law,
    push_kernel,
    randomized_response,
    renyi_divergence_float,
    renyi_sum,
)

F = Fraction


def rand_pmf(rng: random.Random, n: int, zeros: bool = False) -> list[Fraction]:
    ws = [rng.randint(0 if zeros else 1, 6) for _ in range(n)]
    if sum(ws) == 0:
        ws[0] = 1
    t = sum(ws)
    return [F(w, t) for w in ws]


def rand_kernel(rng: random.Random, rows: int, cols: int) -> list[list[Fraction]]:
    return [rand_pmf(rng, cols, zeros=True) for _ in range(rows)]


class RenyiSumTests(unittest.TestCase):
    def test_identical_laws_have_zero_divergence_and_sum_one(self) -> None:
        p = [F(1, 3), F(2, 3)]
        for a in (2, 3, 7):
            self.assertEqual(renyi_sum(a, p, p), 1)

    def test_renyi_two_is_chi_square_plus_one(self) -> None:
        # alpha = 2: S = 1 + chi^2(p||q), an independent formula
        rng = random.Random(3)
        for _ in range(30):
            n = rng.randint(2, 5)
            p, q = rand_pmf(rng, n, zeros=True), rand_pmf(rng, n)
            chi2 = sum((a - b) ** 2 / b for a, b in zip(p, q, strict=True))
            self.assertEqual(renyi_sum(2, p, q), 1 + chi2)

    def test_matches_float_definition_and_nonnegativity(self) -> None:
        p, q = [F(1, 2), F(1, 2)], [F(1, 4), F(3, 4)]
        d = renyi_divergence_float(3, p, q)
        direct = math.log(sum(float(a) ** 3 / float(b) ** 2 for a, b in zip(p, q))) / 2
        self.assertAlmostEqual(d, direct, places=12)
        self.assertGreater(d, 0)

    def test_support_mismatch_allowed_only_when_q_positive(self) -> None:
        self.assertEqual(renyi_sum(2, [F(1), F(0)], [F(1, 2), F(1, 2)]), 2)
        with self.assertRaises(ValueError):
            renyi_sum(2, [F(1, 2), F(1, 2)], [F(1), F(0)])


class CompositionTests(unittest.TestCase):
    def test_product_is_multiplicative_exactly(self) -> None:
        rng = random.Random(5)
        for _ in range(25):
            p1, q1 = rand_pmf(rng, 3, zeros=True), rand_pmf(rng, 3)
            p2, q2 = rand_pmf(rng, 2, zeros=True), rand_pmf(rng, 2)
            for a in (2, 3, 4):
                lhs = renyi_sum(a, product_law(p1, p2), product_law(q1, q2))
                self.assertEqual(lhs, renyi_sum(a, p1, q1) * renyi_sum(a, p2, q2))

    def test_iid_enumeration_gives_power(self) -> None:
        rr = randomized_response(F(1, 5))
        p, q = rr[0], rr[1]
        for n in (0, 1, 2, 3, 4):
            for a in (2, 3):
                self.assertEqual(
                    renyi_sum(a, iid_law(p, n), iid_law(q, n)), renyi_sum(a, p, q) ** n
                )

    def test_adaptive_composition_bound_exact(self) -> None:
        rng = random.Random(9)
        for _ in range(25):
            p1, q1 = rand_pmf(rng, 3, zeros=True), rand_pmf(rng, 3)
            p2 = [rand_pmf(rng, 2, zeros=True) for _ in range(3)]
            q2 = [rand_pmf(rng, 2) for _ in range(3)]
            for a in (2, 3):
                joint = renyi_sum(a, adaptive_joint(p1, p2), adaptive_joint(q1, q2))
                worst = max(renyi_sum(a, p2[x], q2[x]) for x in range(3))
                self.assertLessEqual(joint, renyi_sum(a, p1, q1) * worst)

    def test_adaptive_budget_adds_via_interval_check(self) -> None:
        # D_a(joint) <= eps1 + eps2 when each stage satisfies its budget (log comparison)
        p1, q1 = [F(2, 3), F(1, 3)], [F(1, 3), F(2, 3)]
        p2 = [[F(3, 4), F(1, 4)], [F(1, 4), F(3, 4)]]
        q2 = [[F(1, 4), F(3, 4)], [F(3, 4), F(1, 4)]]
        a = 3
        eps1 = Fraction(math.ceil(renyi_divergence_float(a, p1, q1) * 1000 + 1), 1000)
        eps2 = max(
            Fraction(math.ceil(renyi_divergence_float(a, p2[x], q2[x]) * 1000 + 1), 1000)
            for x in range(2)
        )
        self.assertTrue(leq_budget(a, renyi_sum(a, p1, q1), eps1))
        joint = renyi_sum(a, adaptive_joint(p1, p2), adaptive_joint(q1, q2))
        self.assertTrue(leq_budget(a, joint, eps1 + eps2))
        self.assertFalse(leq_budget(a, joint, F(1, 100)))


class PostProcessingTests(unittest.TestCase):
    def test_data_processing_exact_random_kernels(self) -> None:
        rng = random.Random(13)
        for _ in range(60):
            n, m = rng.randint(2, 5), rng.randint(1, 4)
            p, q = rand_pmf(rng, n, zeros=True), rand_pmf(rng, n)
            kern = rand_kernel(rng, n, m)
            pp, qq = push_kernel(p, kern), push_kernel(q, kern)
            for a in (2, 3, 5):
                if all(x > 0 for x in qq):
                    self.assertLessEqual(renyi_sum(a, pp, qq), renyi_sum(a, p, q))
                else:
                    # an output with q'=0 forces p'=0 (kernel columns vanish): drop it
                    keep = [i for i, x in enumerate(qq) if x > 0]
                    self.assertTrue(all(pp[i] == 0 for i in range(m) if i not in keep))
                    ps, qs = [pp[i] for i in keep], [qq[i] for i in keep]
                    self.assertLessEqual(renyi_sum(a, ps, qs), renyi_sum(a, p, q))

    def test_identity_kernel_and_constant_kernel(self) -> None:
        p, q = [F(1, 2), F(1, 2)], [F(1, 5), F(4, 5)]
        ident = [[F(1), F(0)], [F(0), F(1)]]
        self.assertEqual(push_kernel(p, ident), p)
        const = [[F(1, 3), F(2, 3)], [F(1, 3), F(2, 3)]]
        self.assertEqual(renyi_sum(3, push_kernel(p, const), push_kernel(q, const)), 1)

    def test_merge_of_proportional_cells_is_lossless_and_other_merge_strict(self) -> None:
        # cells 0 and 1 have the same likelihood ratio, so merging them loses nothing
        p, q = [F(1, 2), F(1, 2), F(0)], [F(1, 4), F(1, 4), F(1, 2)]
        merge = [[F(1), F(0)], [F(1), F(0)], [F(0), F(1)]]
        self.assertEqual(
            renyi_sum(2, push_kernel(p, merge), push_kernel(q, merge)), renyi_sum(2, p, q)
        )
        # merging cells with different ratios strictly decreases the divergence
        p2, q2 = [F(1, 2), F(1, 2)], [F(1, 4), F(3, 4)]
        one = [[F(1)], [F(1)]]
        self.assertLess(
            renyi_sum(2, push_kernel(p2, one), push_kernel(q2, one)), renyi_sum(2, p2, q2)
        )

    def test_invalid_kernel(self) -> None:
        with self.assertRaises(ValueError):
            push_kernel([F(1, 2), F(1, 2)], [[F(1, 2), F(1, 3)], [F(1), F(0)]])
        with self.assertRaises(ValueError):
            push_kernel([F(1, 2), F(1, 2)], [[F(1)]])


class OrderMonotoneTests(unittest.TestCase):
    def test_divergence_nondecreasing_in_order_exact(self) -> None:
        # D_a1 <= D_a2  <=>  S_a1^(a2-1) <= S_a2^(a1-1) for integer orders (exact)
        rng = random.Random(21)
        for _ in range(60):
            n = rng.randint(2, 5)
            p, q = rand_pmf(rng, n, zeros=True), rand_pmf(rng, n)
            for a1, a2 in [(2, 3), (2, 5), (3, 4), (4, 9)]:
                self.assertLessEqual(
                    renyi_sum(a1, p, q) ** (a2 - 1), renyi_sum(a2, p, q) ** (a1 - 1)
                )


class GaussianTests(unittest.TestCase):
    def test_closed_form_matches_numerical_integration(self) -> None:
        for alpha, mu1, mu2, var in [
            (2.0, 0.0, 1.0, 1.0),
            (3.5, 0.3, -0.4, 0.5),
            (1.5, 2.0, 0.0, 4.0),
        ]:
            closed = alpha * (mu1 - mu2) ** 2 / (2 * var)
            self.assertAlmostEqual(gaussian_renyi_numeric(alpha, mu1, mu2, var), closed, places=9)

    def test_formula_and_scaling(self) -> None:
        d1 = gaussian_rdp(F(4), F(1), F(2))
        d2 = gaussian_rdp(F(4), F(1), F(4))
        self.assertEqual(d1, F(1, 2))
        self.assertLess(d2, d1)
        self.assertGreater(d2, 0)

    def test_zero_shift_gives_zero_divergence(self) -> None:
        self.assertAlmostEqual(gaussian_renyi_numeric(2.0, 1.0, 1.0, 1.0), 0.0, places=12)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            gaussian_rdp(F(1), F(1), F(1))
        with self.assertRaises(ValueError):
            gaussian_renyi_numeric(1.0, 0.0, 1.0, 1.0)


class ConversionAndFloorTests(unittest.TestCase):
    def test_optimal_alpha_is_minimum_on_grid(self) -> None:
        b_coeff, delta = 0.2, 1e-5
        a_star, eps_star = optimal_rdp_to_dp(b_coeff, delta)
        self.assertGreater(a_star, 1.0)
        log_d = math.log(1.0 / delta)
        self.assertAlmostEqual(a_star * b_coeff + log_d / (a_star - 1.0), eps_star, places=10)
        for k in range(1, 400):
            alpha = 1.0 + k / 20.0
            self.assertGreaterEqual(alpha * b_coeff + log_d / (alpha - 1.0), eps_star - 1e-9)

    def test_variance_floor_equivalence(self) -> None:
        v_min = min_noise_variance_for_rdp(F(10), F(4), F(1), F(2))
        self.assertEqual(v_min, 10)
        # sigma^2 = v_min meets the budget exactly; below it fails
        t, a, d, eps = F(10), F(4), F(1), F(2)
        self.assertEqual(t * a * d * d / (2 * v_min), eps)
        self.assertGreater(t * a * d * d / (2 * (v_min - 1)), eps)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            optimal_rdp_to_dp(0.0, 1e-5)
        with self.assertRaises(ValueError):
            min_noise_variance_for_rdp(F(1), F(1), F(1), F(1))
        with self.assertRaises(ValueError):
            renyi_sum(1, [F(1)], [F(1)])
        with self.assertRaises(ValueError):
            randomized_response(F(0))
        with self.assertRaises(ValueError):
            iid_law([F(1)], -1)


if __name__ == "__main__":
    unittest.main()
