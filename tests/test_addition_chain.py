"""Unit tests for solved.addition_chain."""

from __future__ import annotations

import unittest

from solved.addition_chain import (
    binary_addition_chain,
    log2_real_bound,
    min_addition_chain_lower_bound,
    verify_addition_chain,
)


class AdditionChainTests(unittest.TestCase):
    def test_chains_and_bounds(self) -> None:
        for n in (1, 2, 7, 15, 16, 17, 31, 45):
            chain = binary_addition_chain(n)
            self.assertTrue(verify_addition_chain(chain))
            self.assertEqual(chain[-1], n)
            steps = len(chain) - 1
            for k, val in enumerate(chain):
                self.assertLessEqual(val, 2**k)
            self.assertGreaterEqual(steps, min_addition_chain_lower_bound(n))
            self.assertGreaterEqual(float(steps), log2_real_bound(n) - 1e-12)
            m = n.bit_length() - 1
            self.assertLessEqual(steps, 2 * m)

        # Non-power-of-two 17 > 2^4 requires >= 5 steps
        self.assertEqual(min_addition_chain_lower_bound(17), 5)
        self.assertFalse(verify_addition_chain([2, 4]))
        self.assertFalse(verify_addition_chain([1, 3]))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            min_addition_chain_lower_bound(0)
        with self.assertRaises(ValueError):
            binary_addition_chain(0)
        with self.assertRaises(ValueError):
            log2_real_bound(0)


if __name__ == "__main__":
    unittest.main()
