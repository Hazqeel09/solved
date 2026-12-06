"""Exact tests for e-LOND on a reused panel (adaptive analyst, one-bit feedback)."""

import itertools
import json
import unittest
from fractions import Fraction
from math import floor
from pathlib import Path

from solved.elond_reuse import (
    budgeted_level,
    capped_weight,
    extract_attack,
    fresh_panel_attack_fdr,
    fresh_panel_bruteforce_fdr,
    harmonic_gamma,
    level,
    plain_level,
    replay_attack,
    tree_weight_sum,
    universal_tree_weight,
    universal_weight,
    worst_case_fdr,
)

F = Fraction
CERTIFICATE = Path(__file__).resolve().parents[1] / "checks" / "expected" / "elond-reuse.json"


def _half(t):
    return F(1, 2)


def _oracle_worst_case(n, horizon, alpha, gamma):
    """Independent oracle: try every analyst on a tiny panel.

    An analyst assigns to every transcript of length < horizon a commit set and a null flag.
    A null node may commit on at most floor(level * N) outcomes; a node that is not null on any
    set. Each assignment is simulated on every outcome with an e-LOND controller.
    """
    big_n = 2**n
    transcripts = [u for k in range(horizon) for u in itertools.product((0, 1), repeat=k)]
    subsets = [
        frozenset(s) for k in range(big_n + 1) for s in itertools.combinations(range(big_n), k)
    ]
    choices = [(s, flag) for s in subsets for flag in (True, False)]
    best = F(0)
    for assignment in itertools.product(choices, repeat=len(transcripts)):
        table = dict(zip(transcripts, assignment, strict=True))
        valid = True
        for u, (s, is_null) in table.items():
            lv = min(F(1), alpha * (sum(u) + 1) * gamma(len(u) + 1))
            if (is_null and len(s) > floor(lv * big_n)) or (not is_null and lv == 0 and s):
                valid = False
                break
        if not valid:
            continue
        total = F(0)
        for point in range(big_n):
            u = ()
            r = v = 0
            for _ in range(horizon):
                s, is_null = table[u]
                lv = min(F(1), alpha * (r + 1) * gamma(len(u) + 1))
                commit = point in s and lv > 0
                if commit:
                    r += 1
                    v += 1 if is_null else 0
                u += (1 if commit else 0,)
            if r:
                total += F(v, r)
        best = max(best, total / big_n)
    return best


class SinglePanelTests(unittest.TestCase):
    def test_single_query_is_one_markov_bound(self) -> None:
        # K = 1: the only decision commits on at most floor(alpha gamma_1 N) outcomes.
        for n, alpha in ((4, F(1, 10)), (6, F(1, 3)), (3, F(99, 100))):
            expected = F(floor(alpha * harmonic_gamma(1) * 2**n), 2**n)
            self.assertEqual(worst_case_fdr(n, 1, alpha), expected)

    def test_matches_exhaustive_oracle_on_tiny_panels(self) -> None:
        for n, horizon, alpha in ((2, 2, F(3, 4)), (2, 2, F(1, 2))):
            self.assertEqual(
                worst_case_fdr(n, horizon, alpha, _half),
                _oracle_worst_case(n, horizon, alpha, _half),
            )

    def test_known_exact_values(self) -> None:
        alpha = F(1, 10)
        self.assertEqual(worst_case_fdr(8, 6, alpha), F(231, 2560))
        self.assertLess(worst_case_fdr(8, 6, alpha), alpha)

    def test_plain_reuse_exceeds_alpha_and_attack_replays_exactly(self) -> None:
        alpha = F(1, 10)
        value, nodes = extract_attack(8, 7, alpha)
        replay = replay_attack(8, 7, alpha, nodes)
        self.assertEqual(value, F(3313, 26880))
        self.assertEqual(replay["fdr"], value)
        self.assertGreater(value, alpha)
        self.assertTrue(replay["null_nodes_valid"])
        self.assertEqual(replay["nodes"], 115)

    def test_worst_case_is_monotone_in_horizon(self) -> None:
        alpha = F(1, 10)
        values = [worst_case_fdr(6, k, alpha) for k in range(1, 8)]
        self.assertEqual(values, sorted(values))

    def test_commit_cap_one_respects_alpha_sum_gamma(self) -> None:
        # Corollary 2: one panel retired at its first commit, plain levels.
        for n, k, alpha in ((5, 7, F(1, 10)), (6, 6, F(1, 2)), (4, 8, F(9, 10))):
            bound = alpha * sum(harmonic_gamma(t) for t in range(1, k + 1))
            self.assertLessEqual(worst_case_fdr(n, k, alpha, max_commits=1), bound)

    def test_theorem_one_bound_for_discount_weights(self) -> None:
        for alpha in (F(1, 2), F(1, 10)):
            for weight in (universal_tree_weight, capped_weight(2)):
                bound = alpha * tree_weight_sum(harmonic_gamma, 6, weight)
                self.assertLessEqual(bound, alpha)
                self.assertLessEqual(worst_case_fdr(6, 6, alpha, harmonic_gamma, weight), bound)

    def test_undiscounted_levels_violate_the_same_bound(self) -> None:
        alpha = F(1, 2)
        plain = worst_case_fdr(6, 6, alpha)
        self.assertEqual(plain, F(671, 1280))
        self.assertGreater(plain, alpha * sum(harmonic_gamma(t) for t in range(1, 7)))


class WeightTests(unittest.TestCase):
    def test_universal_weight_sums_to_one_minus_tail_at_every_depth(self) -> None:
        from math import comb

        for d in range(0, 12):
            total = sum(comb(d, r) * universal_weight(d, r) for r in range(d + 1))
            self.assertEqual(total, 1 - F(1, d + 2))

    def test_tree_weight_sums_stay_below_sum_gamma(self) -> None:
        for k in (1, 2, 6, 24, 40):
            cap = sum(harmonic_gamma(t) for t in range(1, k + 1))
            self.assertLessEqual(tree_weight_sum(harmonic_gamma, k, universal_tree_weight), cap)
            self.assertEqual(tree_weight_sum(harmonic_gamma, k, capped_weight(2)), cap)

    def test_unit_weight_is_not_summable(self) -> None:
        self.assertGreater(tree_weight_sum(harmonic_gamma, 6), 1)
        self.assertGreater(tree_weight_sum(harmonic_gamma, 3), F(23, 12) - 1)

    def test_capped_weight_vanishes_at_the_cap(self) -> None:
        w = capped_weight(1)
        self.assertEqual(w(5, 0), 1)
        self.assertEqual(w(5, 1), 0)

    def test_level_caps_at_one(self) -> None:
        self.assertEqual(level(F(1, 2), F(1, 2), 10), 1)
        self.assertEqual(level(F(1, 2), F(1, 2), 0), F(1, 4))
        self.assertEqual(level(F(1, 2), 0, 3), 0)


class FreshPanelTests(unittest.TestCase):
    def test_closed_form_matches_enumeration_of_all_outcomes(self) -> None:
        for n, k, alpha in (
            (3, 4, F(3, 4)),
            (2, 3, F(9, 10)),
            (3, 3, F(9, 10)),
            (2, 5, F(99, 100)),
        ):
            self.assertEqual(
                fresh_panel_attack_fdr(n, k, alpha), fresh_panel_bruteforce_fdr(n, k, alpha)
            )
        self.assertEqual(fresh_panel_attack_fdr(3, 4, F(3, 4)), F(23, 128))

    def test_enumeration_matches_with_a_budgeted_level(self) -> None:
        lvl = budgeted_level(F(9, 10), lambda j: F(1, j * (j + 1)), harmonic_gamma)
        self.assertEqual(
            fresh_panel_attack_fdr(3, 4, F(9, 10), lvl),
            fresh_panel_bruteforce_fdr(3, 4, F(9, 10), lvl),
        )

    def test_retiring_at_first_commit_is_not_enough_with_fresh_panels(self) -> None:
        alpha = F(1, 10)
        value = fresh_panel_attack_fdr(10, 12, alpha)
        self.assertGreater(value, alpha)
        self.assertLess(value, 2 * alpha)

    def test_panel_budget_restores_the_bound(self) -> None:
        alpha = F(1, 10)
        lvl = budgeted_level(alpha, lambda j: F(1, j * (j + 1)), harmonic_gamma)
        for n, k in ((10, 12), (12, 24)):
            self.assertLessEqual(fresh_panel_attack_fdr(n, k, alpha, lvl), alpha)

    def test_attack_is_inactive_when_masses_round_to_zero(self) -> None:
        self.assertEqual(fresh_panel_attack_fdr(2, 6, F(1, 100)), 0)

    def test_plain_level_matches_level_helper(self) -> None:
        lvl = plain_level(F(1, 10))
        self.assertEqual(lvl(2, 5, 3, 1), level(F(1, 10), harmonic_gamma(5), 2))


class InvalidInputTests(unittest.TestCase):
    def test_alpha_must_be_an_open_unit_fraction(self) -> None:
        for bad in (0, 1, F(3, 2), F(-1, 10)):
            with self.assertRaises(ValueError):
                worst_case_fdr(3, 2, bad)
        for bad in (0.1, True, "1/10"):
            with self.assertRaises(TypeError):
                worst_case_fdr(3, 2, bad)

    def test_sizes_must_be_valid_integers(self) -> None:
        with self.assertRaises(ValueError):
            worst_case_fdr(3, 0, F(1, 10))
        with self.assertRaises(ValueError):
            worst_case_fdr(-1, 2, F(1, 10))
        with self.assertRaises(TypeError):
            worst_case_fdr(3, 2.0, F(1, 10))
        with self.assertRaises(ValueError):
            worst_case_fdr(3, 2, F(1, 10), max_commits=0)
        with self.assertRaises(ValueError):
            tree_weight_sum(harmonic_gamma, 0)

    def test_weights_reject_impossible_arguments(self) -> None:
        with self.assertRaises(ValueError):
            universal_weight(2, 3)
        with self.assertRaises(ValueError):
            universal_weight(-1, 0)
        with self.assertRaises(ValueError):
            level(F(1, 10), F(-1, 2), 0)

    def test_attack_needs_a_positive_first_level(self) -> None:
        lvl = budgeted_level(F(1, 10), lambda j: F(0), harmonic_gamma)
        with self.assertRaises(ValueError):
            fresh_panel_attack_fdr(4, 3, F(1, 10), lvl)


class CertificateTests(unittest.TestCase):
    def test_stored_certificate_is_consistent(self) -> None:
        cert = json.loads(CERTIFICATE.read_text())
        attack = cert["single_panel_attack_n8_K7"]
        self.assertEqual(attack["dp_worst_case_fdr"], attack["replayed_fdr"])
        self.assertTrue(attack["exceeds_alpha"])
        alpha = F(cert["alpha"])
        self.assertGreater(F(attack["replayed_fdr"]), alpha)
        self.assertLess(F(cert["single_panel_worst_case_n8_by_K"]["6"]), alpha)
        self.assertGreater(F(cert["single_panel_worst_case_n8_by_K"]["7"]), alpha)
        for entry in cert["fresh_panels"].values():
            if "plain_exceeds_alpha" in entry:
                self.assertTrue(entry["plain_exceeds_alpha"])
                self.assertFalse(entry["panel_budget_exceeds_alpha"])
        agree = cert["fresh_panels"]["bruteforce_agreement_n3_K4_alpha3/4"]
        self.assertEqual(agree["closed_form"], agree["enumeration_over_all_outcomes"])


if __name__ == "__main__":
    unittest.main()
