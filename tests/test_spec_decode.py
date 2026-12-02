"""Tests for lossless speculative decoding, acceptance-TV duality, and speedup crossover."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.spec_decode import expected_tokens_and_speedup, speculative_acceptance_and_marginal


class SpecDecodeTests(unittest.TestCase):
    def test_lossless_rejection_and_tv_duality(self) -> None:
        p = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]
        q = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)]
        alpha, tv, marginal = speculative_acceptance_and_marginal(p, q)
        self.assertEqual(marginal, p)
        self.assertEqual(alpha, Fraction(1) - tv)
        self.assertEqual(alpha, Fraction(3, 4))

    def test_expected_tokens_and_speedup_crossover(self) -> None:
        # At gamma = 1: S(1) > 1 iff c < alpha
        _, s_win = expected_tokens_and_speedup(Fraction(3, 4), Fraction(1, 2), 1)
        _, s_tie = expected_tokens_and_speedup(Fraction(3, 4), Fraction(3, 4), 1)
        _, s_lose = expected_tokens_and_speedup(Fraction(3, 4), Fraction(4, 5), 1)
        self.assertGreater(s_win, Fraction(1))
        self.assertEqual(s_tie, Fraction(1))
        self.assertLess(s_lose, Fraction(1))

        e4, s4 = expected_tokens_and_speedup(Fraction(4, 5), Fraction(1, 10), 4)
        self.assertLess(e4, Fraction(5))
        self.assertGreater(s4, Fraction(2))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            speculative_acceptance_and_marginal([Fraction(1)], [Fraction(0)])
        with self.assertRaises(ValueError):
            expected_tokens_and_speedup(Fraction(1), Fraction(1, 10), 2)
        with self.assertRaises(ValueError):
            expected_tokens_and_speedup(Fraction(1, 2), Fraction(0), 2)


if __name__ == "__main__":
    unittest.main()
