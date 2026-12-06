"""Tests for solved.tape_pebble.

Independent oracle: breadth-first search of the black pebble game with sliding over all pebble
configurations (``pebble_number_bruteforce``), compared with the closed-form Ershov/Strahler
recursion on every binary tree with up to eight leaves and on larger structured trees.
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved.tape_pebble import (
    all_trees,
    can_pebble_root,
    checkpoint_cost_above_amgm_floor,
    checkpoint_cost_exact,
    complete_tree,
    copy_discard_occupancy,
    cut_memory_lower_bound,
    left_comb,
    pebble_number_bruteforce,
    strahler_complete_binary,
    strahler_label,
)


class PebbleNumberTests(unittest.TestCase):
    def test_all_small_trees_bruteforce_equals_label(self) -> None:
        sizes = [len(all_trees(n)) for n in range(1, 9)]
        self.assertEqual(sizes, [1, 1, 2, 5, 14, 42, 132, 429])  # Catalan numbers
        for n in range(1, 9):
            for tree in all_trees(n):
                self.assertEqual(pebble_number_bruteforce(tree), strahler_label(tree), tree)

    def test_complete_trees(self) -> None:
        for h in range(4):
            tree = complete_tree(h)
            self.assertEqual(strahler_label(tree), h + 1)
            self.assertEqual(strahler_complete_binary(h), h + 1)
            self.assertEqual(pebble_number_bruteforce(tree), h + 1)
        # one pebble fewer does not suffice, one more does (monotone in k)
        tree = complete_tree(3)
        self.assertFalse(can_pebble_root(tree, 3))
        self.assertTrue(can_pebble_root(tree, 4))
        self.assertTrue(can_pebble_root(tree, 5))

    def test_combs_need_two(self) -> None:
        for k in range(1, 9):
            tree = left_comb(k)
            self.assertEqual(strahler_label(tree), 2)
            self.assertEqual(pebble_number_bruteforce(tree), 2)
        self.assertEqual(strahler_label("L"), 1)
        self.assertEqual(pebble_number_bruteforce("L"), 1)

    def test_random_larger_trees(self) -> None:
        rng = random.Random(2024)

        def random_tree(leaves: int):
            if leaves == 1:
                return "L"
            k = rng.randint(1, leaves - 1)
            return (random_tree(k), random_tree(leaves - k))

        for _ in range(12):
            tree = random_tree(rng.randint(9, 11))
            self.assertEqual(pebble_number_bruteforce(tree), strahler_label(tree), tree)

    def test_label_is_at_most_log_of_leaves(self) -> None:
        # standard bound: a tree with n leaves has Strahler number at most floor(log2 n) + 1
        for n in range(1, 7):
            for tree in all_trees(n):
                self.assertLessEqual(strahler_label(tree), int(math.log2(n)) + 1)

    def test_tree_validation(self) -> None:
        with self.assertRaises(ValueError):
            strahler_label(("L",))
        with self.assertRaises(ValueError):
            strahler_label("x")
        with self.assertRaises(ValueError):
            complete_tree(-1)
        with self.assertRaises(ValueError):
            left_comb(-1)
        with self.assertRaises(ValueError):
            all_trees(0)
        with self.assertRaises(ValueError):
            can_pebble_root("L", -1)
        self.assertFalse(can_pebble_root("L", 0))


class ElementaryLemmaTests(unittest.TestCase):
    def test_cut_floor(self) -> None:
        lb, total = cut_memory_lower_bound([Fraction(8), Fraction(12), Fraction(16)])
        self.assertEqual(lb, Fraction(24))
        self.assertEqual(total, Fraction(36))
        lb, total = cut_memory_lower_bound([Fraction(5)] * 4)
        self.assertEqual(lb, total)  # equality when all sizes equal
        with self.assertRaises(ValueError):
            cut_memory_lower_bound([])
        with self.assertRaises(ValueError):
            cut_memory_lower_bound([Fraction(1), Fraction(0)])

    def test_checkpoint_cost_amgm(self) -> None:
        # exact integer certificate of M + T/M >= 2 sqrt(T); equality iff M^2 = T
        for t in (1, 2, 9, 64, 100, 101):
            for m in range(1, 2 * t + 2):
                self.assertTrue(checkpoint_cost_above_amgm_floor(t, m))
                cost = checkpoint_cost_exact(t, m)
                self.assertEqual(cost * cost >= 4 * t, True)
                self.assertEqual(cost * cost == 4 * t, m * m == t)
        with self.assertRaises(ValueError):
            checkpoint_cost_exact(0, 1)
        with self.assertRaises(ValueError):
            checkpoint_cost_above_amgm_floor(4, 0)

    def test_copy_discard(self) -> None:
        self.assertEqual(copy_discard_occupancy(5, 3, 2, 5), 5)
        self.assertEqual(copy_discard_occupancy(5, 3, 0, 2), 6)
        rng = random.Random(5)
        for _ in range(200):
            l0, a, c, d = (rng.randint(0, 9) for _ in range(4))
            self.assertEqual(copy_discard_occupancy(l0, a, c, d) <= l0, a + c <= d)
        with self.assertRaises(ValueError):
            copy_discard_occupancy(-1, 0, 0, 0)


if __name__ == "__main__":
    unittest.main()
