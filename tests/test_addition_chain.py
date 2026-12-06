"""Tests for solved.addition_chain with an exhaustive optimal-chain oracle."""

from __future__ import annotations

import random
import unittest

from solved.addition_chain import (
    binary_addition_chain,
    binary_method_length,
    ceil_log2,
    optimal_chain_length,
    poly_degree,
    slp_polynomials,
    verify_addition_chain,
)

# OEIS A003313 (shortest addition chain length), n = 1..32, as published (Knuth 4.6.3 table).
A003313 = [
    0,
    1,
    2,
    2,
    3,
    3,
    4,
    3,
    4,
    4,
    5,
    4,
    5,
    5,
    5,
    4,
    5,
    5,
    6,
    5,
    6,
    6,
    6,
    5,
    6,
    6,
    6,
    6,
    7,
    6,
    7,
    5,
]


class ChainTests(unittest.TestCase):
    def test_optimal_matches_published_table(self) -> None:
        self.assertEqual([optimal_chain_length(n) for n in range(1, 33)], A003313)

    def test_bounds_sandwich_exhaustive(self) -> None:
        for n in range(1, 71):
            opt = optimal_chain_length(n)
            self.assertLessEqual(ceil_log2(n), opt)
            self.assertLessEqual(opt, binary_method_length(n))

    def test_binary_chain_is_valid_and_has_stated_length(self) -> None:
        for n in range(1, 2049):
            c = binary_addition_chain(n)
            self.assertTrue(verify_addition_chain(c), n)
            self.assertEqual(c[-1], n)
            self.assertEqual(len(c) - 1, binary_method_length(n))
            self.assertEqual(len(c) - 1, n.bit_length() - 1 + bin(n).count("1") - 1)

    def test_doubling_cap_and_floor(self) -> None:
        rng = random.Random(11)
        for _ in range(200):
            chain = [1]
            for _ in range(rng.randint(0, 12)):
                i, j = rng.randrange(len(chain)), rng.randrange(len(chain))
                chain.append(chain[i] + chain[j])
            self.assertTrue(verify_addition_chain(chain))
            for k, a in enumerate(chain):
                self.assertLessEqual(a, 2**k)
            self.assertLessEqual(ceil_log2(chain[-1]), len(chain) - 1)

    def test_tightness_cases(self) -> None:
        # powers of two meet the floor with equality; 15 needs strictly more than ceil(log2)
        for m in range(0, 9):
            self.assertEqual(optimal_chain_length(2**m), m)
        self.assertEqual(optimal_chain_length(15), 5)
        self.assertEqual(ceil_log2(15), 4)
        # non-power of two: 2^m < N implies l(N) >= m + 1
        for n in range(3, 65):
            m = n.bit_length() - 1
            if n != 2**m:
                self.assertGreaterEqual(optimal_chain_length(n), m + 1)
        # binary method is not optimal in general: 15 -> 6 vs optimum 5
        self.assertEqual(binary_method_length(15), 6)

    def test_invalid_chains_rejected(self) -> None:
        self.assertFalse(verify_addition_chain([]))
        self.assertFalse(verify_addition_chain([2]))
        self.assertFalse(verify_addition_chain([1, 3]))
        self.assertTrue(verify_addition_chain([1]))

    def test_validation(self) -> None:
        for f in (ceil_log2, binary_addition_chain, binary_method_length, optimal_chain_length):
            with self.assertRaises(ValueError):
                f(0)

    def test_slp_degree_cap_actual_polynomials(self) -> None:
        rng = random.Random(2)
        for _ in range(100):
            prog = []
            for k in range(rng.randint(1, 7)):
                op = rng.choice(["add", "sub", "mul"])
                prog.append((op, rng.randrange(k + 1), rng.randrange(k + 1)))
            nodes = slp_polynomials(prog)
            for k, p in enumerate(nodes):
                self.assertLessEqual(poly_degree(p), 2**k)
        # repeated squaring attains the cap
        nodes = slp_polynomials([("mul", k, k) for k in range(5)])
        self.assertEqual([poly_degree(p) for p in nodes], [1, 2, 4, 8, 16, 32])
        with self.assertRaises(ValueError):
            slp_polynomials([("add", 0, 3)])
        with self.assertRaises(ValueError):
            slp_polynomials([("div", 0, 0)])


if __name__ == "__main__":
    unittest.main()
