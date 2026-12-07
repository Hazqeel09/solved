"""Tests of the Result 3 certificate emitter (solved/lean_elond_cert.py)."""

import unittest
from fractions import Fraction

from scripts.lean_elond_cert import TARGET
from solved.elond_reuse import extract_attack, harmonic_gamma, level, worst_case_fdr
from solved.lean_elond_cert import (
    ALPHA,
    KS,
    W,
    bellman,
    caps,
    check_packed,
    pack_row,
    policy_term,
    render,
    unpack_row,
)

EXPECTED = {
    1: Fraction(3, 64),
    2: Fraction(1, 16),
    3: Fraction(9, 128),
    4: Fraction(19, 256),
    5: Fraction(79, 1024),
    6: Fraction(231, 2560),
    7: Fraction(3313, 26880),
    8: Fraction(4177, 21504),
}


def top(k, n_out=256):
    table, _, scale = bellman(k, n_out)
    return Fraction(table[(0, 0, 0)][n_out], scale * n_out)


class BellmanTable(unittest.TestCase):
    def test_exact_values_of_result_3(self):
        for k, value in EXPECTED.items():
            self.assertEqual(top(k), value, k)

    def test_below_alpha_exactly_for_k_up_to_6(self):
        for k, value in EXPECTED.items():
            self.assertEqual(value < ALPHA, k <= 6, k)

    def test_agrees_with_the_reference_dynamic_program(self):
        for n_log, k in [(2, 3), (3, 5), (4, 8), (5, 6), (8, 5)]:
            self.assertEqual(
                top(k, 2**n_log), worst_case_fdr(n_log, k, ALPHA, harmonic_gamma), (n_log, k)
            )

    def test_caps_are_the_levels_of_the_reference_module(self):
        for t in range(9):
            for r in range(t + 1):
                lv = level(ALPHA, harmonic_gamma(t + 1), r)
                cap_null, cap_any = caps(t, r, 256)
                self.assertEqual(cap_null, int(lv * 256))
                self.assertEqual(cap_any, 256)

    def test_terminal_layer_and_integrality(self):
        table, _, scale = bellman(6, 256)
        for (t, r, v), row in table.items():
            self.assertEqual(row[0], 0)
            self.assertEqual(sorted(row), row)  # a larger cell is worth at least as much
            if t == 6:
                self.assertEqual(row[256], 256 * v * (scale // max(r, 1)))
            self.assertLess(max(row), 2**20)  # the Lean validity bound is 2^22

    def test_value_is_nondecreasing_in_the_null_count(self):
        table, _, _ = bellman(5, 256)
        for (t, r, v), row in table.items():
            if v < r:
                nxt = table[(t, r, v + 1)]
                self.assertTrue(all(a <= b for a, b in zip(row, nxt)))


class Packing(unittest.TestCase):
    def test_round_trip(self):
        row = [0, 1, 2**W - 1, 12345, 0]
        self.assertEqual(unpack_row(pack_row(row), len(row)), row)

    def test_rejects_overflow(self):
        with self.assertRaises(ValueError):
            pack_row([1 << W])
        with self.assertRaises(ValueError):
            pack_row([-1])

    def test_packed_checker_accepts_the_table(self):
        for k, n_out in [(3, 16), (5, 64), (6, 64)]:
            table, _, _ = bellman(k, n_out)
            self.assertTrue(check_packed(k, table, n_out), k)

    def test_packed_checker_rejects_a_lowered_entry(self):
        table, _, _ = bellman(5, 64)
        for key in [(0, 0, 0), (2, 1, 0), (4, 3, 2)]:
            bad = dict(table)
            row = list(table[key])
            row[len(row) // 2] -= 1
            bad[key] = row
            self.assertFalse(check_packed(5, bad, 64), key)

    def test_packed_checker_rejects_a_lowered_top_cell(self):
        table, _, _ = bellman(5, 256)
        bad = dict(table)
        row = list(table[(0, 0, 0)])
        row[256] -= 1
        bad[(0, 0, 0)] = row
        self.assertFalse(check_packed(5, bad, 256))


class Policy(unittest.TestCase):
    def test_policy_tree_sizes(self):
        sizes = {}
        for k in KS:
            _, policy, _ = bellman(k, 256, keep_policy=True)
            sizes[k] = policy_term(k, policy, 256).count("Pol.node")
        self.assertEqual(sizes[7], 115)  # the 115-node analyst of PROOF.md
        self.assertEqual(sizes[5], 19)

    def test_policy_value_matches_the_table_and_the_caps(self):
        for k in (5, 6, 7):
            table, policy, scale = bellman(k, 256, keep_policy=True)

            def value(t, r, v, c):
                if c == 0:
                    return 0
                if t == k:
                    return c * v * (scale // max(r, 1))
                is_null, size = policy[(t, r, v)][c]
                cap_null, cap_any = caps(t, r, 256)
                self.assertLessEqual(size, cap_null if is_null else cap_any)
                self.assertLessEqual(size, c)
                return value(t + 1, r + 1, v + (1 if is_null else 0), size) + value(
                    t + 1, r, v, c - size
                )

            self.assertEqual(value(0, 0, 0, 256), table[(0, 0, 0)][256], k)

    def test_node_count_matches_the_reference_attack(self):
        for k in (5, 6, 7):
            _, nodes = extract_attack(8, k, ALPHA)
            _, policy, _ = bellman(k, 256, keep_policy=True)
            self.assertEqual(
                policy_term(k, policy, 256).count("Pol.node"),
                len(nodes),
            )


class GeneratedFile(unittest.TestCase):
    def test_lean_data_is_current(self):
        self.assertTrue(TARGET.exists())
        self.assertEqual(TARGET.read_text(), render())


if __name__ == "__main__":
    unittest.main()
