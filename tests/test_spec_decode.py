"""Tests for lossless speculative sampling, acceptance-TV duality, tokens per round, speedup."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.spec_decode import (
    expected_tokens_and_speedup,
    expected_tokens_by_enumeration,
    speculative_acceptance_and_marginal,
    speculative_step_output_distribution,
)


def _random_dist(rng: random.Random, n: int, zeros: bool) -> list[Fraction]:
    w = [rng.randint(0, 6) if zeros else rng.randint(1, 6) for _ in range(n)]
    if sum(w) == 0:
        w[0] = 1
    s = sum(w)
    return [Fraction(x, s) for x in w]


class SpecDecodeTests(unittest.TestCase):
    def test_lossless_rejection_and_tv_duality(self) -> None:
        p = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]
        q = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)]
        alpha, tv, marginal = speculative_acceptance_and_marginal(p, q)
        self.assertEqual(marginal, p)
        self.assertEqual(alpha, Fraction(1) - tv)
        self.assertEqual(alpha, Fraction(3, 4))

    def test_output_law_equals_target_by_path_enumeration(self) -> None:
        # Independent oracle: the output law obtained by enumerating all sampler paths.
        rng = random.Random(20261206)
        for n in (1, 2, 3, 4, 5):
            for _ in range(40):
                p = _random_dist(rng, n, zeros=True)
                q = _random_dist(rng, n, zeros=True)  # q may vanish where p > 0
                self.assertEqual(speculative_step_output_distribution(p, q), p)

    def test_edge_cases_of_lossless_step(self) -> None:
        one = Fraction(1)
        zero = Fraction(0)
        # identical distributions: never reject
        p = [Fraction(1, 3)] * 3
        self.assertEqual(speculative_step_output_distribution(p, p), p)
        # disjoint supports: always reject, resample equals p
        self.assertEqual(
            speculative_step_output_distribution([one, zero], [zero, one]), [one, zero]
        )
        # draft puts zero mass where target has mass
        p = [Fraction(1, 2), Fraction(1, 2), zero]
        q = [one, zero, zero]
        self.assertEqual(speculative_step_output_distribution(p, q), p)
        # single token vocabulary
        self.assertEqual(speculative_step_output_distribution([one], [one]), [one])

    def test_acceptance_equals_one_minus_tv(self) -> None:
        rng = random.Random(7)
        for _ in range(60):
            p = _random_dist(rng, 4, zeros=True)
            q = _random_dist(rng, 4, zeros=False)
            alpha, tv, _ = speculative_acceptance_and_marginal(p, q)
            # acceptance probability computed from the sampler: sum q * min(1, p/q)
            acc = sum(
                (qq * min(Fraction(1), pp / qq) for pp, qq in zip(p, q, strict=True)),
                Fraction(0),
            )
            self.assertEqual(acc, alpha)
            self.assertEqual(alpha, 1 - tv)

    def test_expected_tokens_by_enumeration_matches_geometric_sum(self) -> None:
        for alpha in (Fraction(0), Fraction(1, 3), Fraction(4, 5), Fraction(1)):
            for gamma in range(0, 9):
                enum = expected_tokens_by_enumeration(alpha, gamma)
                self.assertEqual(enum, sum((alpha**k for k in range(gamma + 1)), Fraction(0)))
                if alpha < 1:
                    closed, _ = expected_tokens_and_speedup(alpha, Fraction(1, 10), gamma)
                    self.assertEqual(enum, closed)
                    self.assertLessEqual(enum, 1 / (1 - alpha))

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

    def test_draft_gain_rule(self) -> None:
        rng = random.Random(11)
        for _ in range(200):
            alpha = Fraction(rng.randint(1, 19), 20)
            c = Fraction(rng.randint(1, 30), 40)
            g = rng.randint(0, 8)
            _, s0 = expected_tokens_and_speedup(alpha, c, g)
            _, s1 = expected_tokens_and_speedup(alpha, c, g + 1)
            lhs = c * (1 - alpha ** (g + 1))
            rhs = (1 - alpha) * alpha ** (g + 1) * (g * c + 1)
            self.assertEqual(s1 > s0, lhs < rhs)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            speculative_acceptance_and_marginal([Fraction(1)], [Fraction(0)])
        with self.assertRaises(ValueError):
            expected_tokens_and_speedup(Fraction(1), Fraction(1, 10), 2)
        with self.assertRaises(ValueError):
            expected_tokens_and_speedup(Fraction(1, 2), Fraction(0), 2)
        with self.assertRaises(ValueError):
            speculative_step_output_distribution([Fraction(1, 2)], [Fraction(1)])
        with self.assertRaises(ValueError):
            speculative_step_output_distribution(
                [Fraction(1, 2), Fraction(1, 2)], [Fraction(-1), Fraction(2)]
            )
        with self.assertRaises(ValueError):
            expected_tokens_by_enumeration(Fraction(3, 2), 2)


if __name__ == "__main__":
    unittest.main()
