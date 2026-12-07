"""Tests for the certified continuum worst case of plain e-LOND on a reused panel."""

import itertools
import json
import os
import random
import unittest
from fractions import Fraction
from math import ceil, floor
from pathlib import Path

from solved.elond_continuum import (
    ARAH_CONSTANT,
    arah_gamma_bounds,
    arah_gamma_hi,
    arah_gamma_lo,
    caps,
    extract_policy,
    grid_bellman,
    harmonic_gamma,
    plain_levels,
    replay_policy,
    sqrt_bracket,
    worst_case_bounds,
)
from solved.elond_reuse import worst_case_fdr

F = Fraction
EXPECTED = Path(__file__).resolve().parents[1] / "checks" / "expected" / "elond-continuum.json"


def _grid_value(n_atoms, horizon, null_caps):
    top, scale, _, _ = grid_bellman(n_atoms, horizon, null_caps)
    return F(top, scale * n_atoms)


def _oracle(n_atoms, horizon, null_caps):
    """Independent oracle: enumerate every analyst (a commit set and a null flag per transcript)
    on `n_atoms` equally likely outcomes and simulate each outcome with an e-LOND-style count."""
    transcripts = [u for k in range(horizon) for u in itertools.product((0, 1), repeat=k)]
    subsets = [
        frozenset(s) for k in range(n_atoms + 1) for s in itertools.combinations(range(n_atoms), k)
    ]
    choices = [(s, flag) for s in subsets for flag in (True, False)]
    best = F(0)
    for assignment in itertools.product(choices, repeat=len(transcripts)):
        table = dict(zip(transcripts, assignment, strict=True))
        if any(flag and len(s) > null_caps[(len(u) + 1, sum(u))] for u, (s, flag) in table.items()):
            continue
        total = F(0)
        for point in range(n_atoms):
            u = ()
            r = v = 0
            for _ in range(horizon):
                s, flag = table[u]
                commit = point in s
                if commit:
                    r += 1
                    v += 1 if flag else 0
                u += (1 if commit else 0,)
            if r:
                total += F(v, r)
        best = max(best, total / n_atoms)
    return best


class GammaTests(unittest.TestCase):
    def test_bracket_contains_gamma_exactly(self) -> None:
        # gamma = c / t^1.5 <=> gamma^2 t^3 = c^2, checked with exact rationals.
        for t in list(range(1, 40)) + [100, 1000]:
            lo, hi = arah_gamma_bounds(t)
            self.assertLessEqual(lo * lo * t**3, ARAH_CONSTANT**2)
            self.assertGreaterEqual(hi * hi * t**3, ARAH_CONSTANT**2)
            self.assertLess(hi - lo, F(1, 10**13))
            self.assertEqual(lo, arah_gamma_lo(t))
            self.assertEqual(hi, arah_gamma_hi(t))

    def test_exact_squares_are_exact(self) -> None:
        for t in (1, 4, 9, 16):
            lo, hi = sqrt_bracket(t)
            self.assertEqual(lo, hi)
        lo, hi = sqrt_bracket(2)
        self.assertLess(lo, hi)
        self.assertLessEqual(lo * lo, 2)
        self.assertGreaterEqual(hi * hi, 2)

    def test_inputs_are_validated(self) -> None:
        with self.assertRaises(ValueError):
            sqrt_bracket(0)
        with self.assertRaises(TypeError):
            sqrt_bracket(True)
        with self.assertRaises(TypeError):
            sqrt_bracket(2.0)  # type: ignore[arg-type]


class GridTests(unittest.TestCase):
    def test_single_query_is_one_markov_bound(self) -> None:
        for alpha, n in ((F(1, 10), 64), (F(1, 20), 100), (F(1, 3), 30)):
            level = plain_levels(alpha, harmonic_gamma)
            a = level(1, 0)
            lo, hi = worst_case_bounds(n, 1, alpha, harmonic_gamma)
            self.assertEqual(lo, F(floor(a * n), n))
            self.assertEqual(hi, F(ceil(a * n), n))

    def test_matches_exhaustive_oracle_for_floor_and_ceil_caps(self) -> None:
        for n, horizon, alpha, gamma in (
            (3, 2, F(3, 4), lambda t: F(1, 2)),
            (4, 2, F(1, 2), lambda t: F(2, 3)),
            (2, 3, F(3, 4), lambda t: F(1, 2)),
        ):
            level = plain_levels(alpha, gamma)
            for mode in ("floor", "ceil"):
                c = caps(level, n, horizon, mode)
                self.assertEqual(_grid_value(n, horizon, c), _oracle(n, horizon, c), (n, mode))

    def test_floor_matches_the_existing_exact_dp(self) -> None:
        for n, horizon, alpha in ((4, 4, F(1, 5)), (5, 5, F(1, 10)), (6, 3, F(1, 3))):
            c = caps(plain_levels(alpha, harmonic_gamma), 2**n, horizon, "floor")
            self.assertEqual(
                _grid_value(2**n, horizon, c), worst_case_fdr(n, horizon, alpha, harmonic_gamma)
            )

    def test_known_value_from_result_3(self) -> None:
        lo, hi = worst_case_bounds(256, 6, F(1, 10), harmonic_gamma)
        self.assertEqual(lo, F(231, 2560))
        self.assertGreater(hi, lo)

    def test_integrality_of_the_mass_flow_problem(self) -> None:
        # Caps that are multiples of 1/N: refining the grid (N -> kN, caps -> k caps) does not
        # change the value. This is the rounding theorem behind the ceil bound.
        rng = random.Random(7)
        for _ in range(12):
            n = rng.choice([3, 4, 5, 6])
            horizon = rng.choice([2, 3, 4])
            cap_table = {
                (t, r): rng.randint(0, max(1, n // 2)) for t in range(1, 5) for r in range(t)
            }
            base = _grid_value(n, horizon, cap_table)
            for k in (2, 3):
                refined = {key: k * val for key, val in cap_table.items()}
                self.assertEqual(_grid_value(k * n, horizon, refined), base)

    def test_sandwich_is_monotone_under_refinement(self) -> None:
        level = plain_levels(F(1, 10), harmonic_gamma)
        horizon = 5
        floors, ceils = [], []
        for n in (16, 32, 64, 128):
            floors.append(_grid_value(n, horizon, caps(level, n, horizon, "floor")))
            ceils.append(_grid_value(n, horizon, caps(level, n, horizon, "ceil")))
        self.assertEqual(floors, sorted(floors))
        self.assertEqual(ceils, sorted(ceils, reverse=True))
        for lo, hi in zip(floors, ceils, strict=True):
            self.assertLessEqual(lo, hi)

    def test_monotone_in_horizon(self) -> None:
        level = plain_levels(F(1, 10), harmonic_gamma)
        for mode in ("floor", "ceil"):
            values = [_grid_value(64, k, caps(level, 64, k, mode)) for k in range(1, 8)]
            self.assertEqual(values, sorted(values))

    def test_only_alpha_times_n_matters(self) -> None:
        a = worst_case_bounds(128, 5, F(1, 10), harmonic_gamma)
        b = worst_case_bounds(64, 5, F(1, 5), harmonic_gamma)
        # Grid values are masses: the atom counts (value times N) agree.
        self.assertEqual([x * 128 for x in a], [x * 64 for x in b])

    def test_bad_inputs(self) -> None:
        with self.assertRaises(ValueError):
            plain_levels(F(1), harmonic_gamma)
        with self.assertRaises(ValueError):
            plain_levels(0, harmonic_gamma)
        with self.assertRaises(TypeError):
            plain_levels(0.1, harmonic_gamma)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            caps(plain_levels(F(1, 10), harmonic_gamma), 8, 2, "round")
        with self.assertRaises(ValueError):
            grid_bellman(8, 0, {})
        with self.assertRaises(TypeError):
            grid_bellman(8.0, 2, {})  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            plain_levels(F(1, 10), lambda t: F(-1))(1, 0)


class ReplayTests(unittest.TestCase):
    def test_extracted_policy_replays_exactly(self) -> None:
        for alpha, gamma_lo in ((F(1, 10), harmonic_gamma), (F(1, 20), arah_gamma_lo)):
            level = plain_levels(alpha, gamma_lo)
            for horizon in (4, 6):
                n = 128
                c = caps(level, n, horizon, "floor")
                nodes = extract_policy(n, horizon, c)
                value = _grid_value(n, horizon, c)
                replay = replay_policy(n, horizon, level, nodes)
                self.assertEqual(replay["fdr"], value)
                self.assertTrue(replay["null_nodes_valid"])


class CertifiedValueTests(unittest.TestCase):
    def test_arah_gamma_threshold_at_n1024(self) -> None:
        alpha = F(1, 20)
        lo5, hi5 = worst_case_bounds(1024, 5, alpha, arah_gamma_lo, arah_gamma_hi)
        lo6, hi6 = worst_case_bounds(1024, 6, alpha, arah_gamma_lo, arah_gamma_hi)
        self.assertLess(hi5, alpha)
        self.assertGreater(lo6, alpha)
        self.assertEqual((lo5, hi5), (F(281, 7680), F(459, 10240)))
        self.assertLessEqual(lo5, hi5)
        self.assertLessEqual(lo6, hi6)

    def test_harmonic_threshold_at_n1024(self) -> None:
        alpha = F(1, 10)
        _, hi5 = worst_case_bounds(1024, 5, alpha, harmonic_gamma)
        lo6, _ = worst_case_bounds(1024, 6, alpha, harmonic_gamma)
        self.assertLess(hi5, alpha)
        self.assertGreater(lo6, alpha)

    def test_recorded_certificate_is_consistent(self) -> None:
        data = json.loads(EXPECTED.read_text())
        self.assertEqual(len(data), 3)
        for entry in data.values():
            alpha = F(entry["alpha"])
            self.assertTrue(all(entry["certified_K_star_n1024"].values()))
            lowers = []
            for k in range(1, 11):
                row = entry["table_n256"][str(k)]
                self.assertLessEqual(F(row["lower"]), F(row["upper"]))
                lowers.append(F(row["lower"]))
            self.assertEqual(lowers, sorted(lowers))
            five, six = entry["decisive_n1024"]["5"], entry["decisive_n1024"]["6"]
            self.assertLess(F(five["upper"]), alpha)
            self.assertGreater(F(six["lower"]), alpha)

    @unittest.skipUnless(os.environ.get("ELOND_CONTINUUM_FULL"), "slow: K = 1..10 at N = 1024")
    def test_full_table(self) -> None:
        alpha = F(1, 20)
        prev = F(0)
        for k in range(1, 11):
            lo, hi = worst_case_bounds(1024, k, alpha, arah_gamma_lo, arah_gamma_hi)
            self.assertLessEqual(prev, lo)
            self.assertLessEqual(lo, hi)
            prev = lo
        self.assertGreater(prev, 7 * alpha)


if __name__ == "__main__":
    unittest.main()
