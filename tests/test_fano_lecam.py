"""Tests for solved.fano_lecam against brute-force and exact oracles."""

from __future__ import annotations

import itertools
import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.fano_lecam import (
    assouad_floor,
    average_error,
    bayes_error,
    brute_force_bayes_error,
    fano_error_floor,
    hypercube_risk,
    iid_tv_bernoulli,
    kl_divergence,
    lecam_pinsker_floor,
    lecam_tv_lower_bound,
    minimax_hamming_risk,
    mixture,
    mutual_information,
    optimal_testing_error_sum,
    product_bernoulli_laws,
    sample_wall_lower_bound,
    testing_error_sum,
    total_variation,
)


def _rand_pmf(rng: random.Random, n: int, zero_prob: float = 0.0) -> list[Fraction]:
    w = [0 if rng.random() < zero_prob else rng.randint(1, 9) for _ in range(n)]
    if sum(w) == 0:
        w[0] = 1
    s = sum(w)
    return [Fraction(x, s) for x in w]


def _le(x, frac: Fraction) -> bool:
    """Rigorous ``x <= frac`` for an interval ``x`` (upper end of x vs the rational)."""
    return x.b <= iv.mpf(frac.numerator) / iv.mpf(frac.denominator)


class LeCamTests(unittest.TestCase):
    def test_two_point_example(self) -> None:
        p = [Fraction(3, 5), Fraction(2, 5)]
        q = [Fraction(2, 5), Fraction(3, 5)]
        tv, floor = lecam_tv_lower_bound(p, q, Fraction(10))
        self.assertEqual(tv, Fraction(1, 5))
        self.assertEqual(floor, Fraction(4))

    def test_brute_force_over_all_deterministic_tests(self) -> None:
        rng = random.Random(1)
        for _ in range(30):
            n = rng.randint(1, 6)
            p, q = _rand_pmf(rng, n, 0.2), _rand_pmf(rng, n, 0.2)
            best = min(
                testing_error_sum(p, q, [Fraction(b) for b in phi])
                for phi in itertools.product((0, 1), repeat=n)
            )
            # Le Cam: min over tests of the error sum is exactly 1 - TV.
            self.assertEqual(best, 1 - total_variation(p, q))
            self.assertEqual(best, optimal_testing_error_sum(p, q))

    def test_randomized_tests_respect_the_bound(self) -> None:
        rng = random.Random(2)
        for _ in range(50):
            n = rng.randint(1, 5)
            p, q = _rand_pmf(rng, n, 0.2), _rand_pmf(rng, n, 0.2)
            phi = [Fraction(rng.randint(0, 8), 8) for _ in range(n)]
            self.assertGreaterEqual(testing_error_sum(p, q, phi), 1 - total_variation(p, q))

    def test_degenerate(self) -> None:
        p = [Fraction(1), Fraction(0)]
        q = [Fraction(0), Fraction(1)]
        self.assertEqual(total_variation(p, q), 1)  # disjoint supports: floor 0
        self.assertEqual(lecam_tv_lower_bound(p, q, Fraction(3))[1], 0)
        self.assertEqual(lecam_tv_lower_bound(p, p, Fraction(3))[1], Fraction(3, 2))

    def test_pinsker_floor_below_exact_optimum(self) -> None:
        rng = random.Random(3)
        for _ in range(40):
            n = rng.randint(2, 5)
            p, q = _rand_pmf(rng, n, 0.2), _rand_pmf(rng, n)  # q > 0 so KL(p||q) finite
            floor = lecam_pinsker_floor(p, q)
            exact = optimal_testing_error_sum(p, q)
            self.assertTrue(
                floor.b <= iv.mpf(exact.numerator) / iv.mpf(exact.denominator),
                (p, q),
            )

    def test_kl_infinite_rejected(self) -> None:
        with self.assertRaises(ValueError):
            kl_divergence([Fraction(1, 2), Fraction(1, 2)], [Fraction(1), Fraction(0)])


class FanoTests(unittest.TestCase):
    def test_map_matches_brute_force(self) -> None:
        rng = random.Random(4)
        for _ in range(25):
            m = rng.randint(2, 4)
            n_obs = rng.randint(1, 4)
            chan = [_rand_pmf(rng, n_obs, 0.25) for _ in range(m)]
            self.assertEqual(bayes_error(chan), brute_force_bayes_error(chan))

    def test_fano_floor_below_every_decision_rule(self) -> None:
        rng = random.Random(5)
        for _ in range(40):
            m = rng.randint(2, 4)
            n_obs = rng.randint(1, 4)
            chan = [_rand_pmf(rng, n_obs, 0.25) for _ in range(m)]
            floor = fano_error_floor(chan)
            for rule in itertools.product(range(m), repeat=n_obs):
                err = average_error(chan, rule)
                self.assertTrue(
                    floor.b <= iv.mpf(err.numerator) / iv.mpf(err.denominator),
                    (chan, rule),
                )

    def test_uninformative_channel(self) -> None:
        # identical rows: I = 0, error of every rule is 1 - 1/M for MAP, floor 1 - ln2/lnM.
        for m in (2, 3, 8):
            row = [Fraction(1, 2), Fraction(1, 2)]
            chan = [row] * m
            self.assertEqual(mutual_information(chan).b < 1e-30, True)
            self.assertEqual(bayes_error(chan), Fraction(m - 1, m))
            floor = fano_error_floor(chan)
            self.assertTrue(_le(floor, Fraction(m - 1, m)))

    def test_noiseless_channel_has_trivial_floor(self) -> None:
        m = 4
        chan = [[Fraction(int(i == y)) for y in range(m)] for i in range(m)]
        self.assertEqual(bayes_error(chan), 0)
        # I = ln M so the Fano floor 1 - (ln M + ln 2)/ln M is negative.
        self.assertTrue(fano_error_floor(chan).b < 0)

    def test_fano_floor_is_not_always_vacuous(self) -> None:
        # M = 16, nearly uninformative output: the floor is close to 1 - ln 2 / ln 16 = 3/4.
        m = 16
        chan = [
            [
                Fraction(1, 2) + (Fraction(1, 100) if i % 2 else -Fraction(1, 100)),
                Fraction(1, 2) - (Fraction(1, 100) if i % 2 else -Fraction(1, 100)),
            ]
            for i in range(m)
        ]
        floor = fano_error_floor(chan)
        self.assertTrue(floor.a > 0.7)
        self.assertTrue(_le(floor, bayes_error(chan)))

    def test_mixture_is_pmf(self) -> None:
        rng = random.Random(6)
        chan = [_rand_pmf(rng, 4) for _ in range(3)]
        self.assertEqual(sum(mixture(chan), Fraction(0)), 1)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            fano_error_floor([[Fraction(1)]])  # single hypothesis
        with self.assertRaises(ValueError):
            bayes_error([[Fraction(1, 2), Fraction(1, 2)], [Fraction(1)]])
        with self.assertRaises(ValueError):
            average_error([[Fraction(1)], [Fraction(1)]], [5])
        with self.assertRaises(ValueError):
            total_variation([Fraction(1, 2)], [Fraction(1, 2)])
        with self.assertRaises(ValueError):
            lecam_tv_lower_bound([Fraction(1)], [Fraction(1)], Fraction(0))
        with self.assertRaises(ValueError):
            testing_error_sum([Fraction(1)], [Fraction(1)], [Fraction(2)])


class AssouadTests(unittest.TestCase):
    def _delta(self, laws) -> Fraction:
        d = len(next(iter(laws)))
        out = None
        for om in laws:
            for j in range(d):
                nb = tuple(1 - b if k == j else b for k, b in enumerate(om))
                val = 1 - total_variation(laws[om], laws[nb])
                out = val if out is None else min(out, val)
        assert out is not None
        return out

    def test_minimax_above_assouad_floor(self) -> None:
        for d, eps in (
            (1, Fraction(1, 8)),
            (1, Fraction(1, 4)),
            (2, Fraction(1, 8)),
            (2, Fraction(3, 10)),
        ):
            laws = product_bernoulli_laws(d, eps)
            delta = self._delta(laws)
            self.assertEqual(delta, 1 - 2 * eps)
            self.assertGreaterEqual(minimax_hamming_risk(laws, d), assouad_floor(d, delta))

    def test_one_dimensional_floor_is_attained(self) -> None:
        # for d = 1 the exact minimax risk equals the Assouad floor (1/2)(1 - TV).
        eps = Fraction(1, 8)
        laws = product_bernoulli_laws(1, eps)
        self.assertEqual(minimax_hamming_risk(laws, 1), assouad_floor(1, 1 - 2 * eps))

    def test_every_estimator_has_a_bad_vertex(self) -> None:
        d, eps = 2, Fraction(1, 8)
        laws = product_bernoulli_laws(d, eps)
        floor = assouad_floor(d, 1 - 2 * eps)
        cube = list(itertools.product((0, 1), repeat=d))
        for est in itertools.product(cube, repeat=len(cube)):
            self.assertTrue(any(hypercube_risk(laws, est, om) >= floor for om in cube))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            product_bernoulli_laws(0, Fraction(1, 8))
        with self.assertRaises(ValueError):
            product_bernoulli_laws(2, Fraction(1, 2))
        with self.assertRaises(ValueError):
            assouad_floor(0, Fraction(1))


class SampleWallTests(unittest.TestCase):
    def test_wall_below_true_sample_complexity(self) -> None:
        q = Fraction(1, 2)
        for delta in (Fraction(1, 4), Fraction(1, 8), Fraction(1, 10)):
            p = q + delta
            kl = kl_divergence([p, 1 - p], [q, 1 - q])
            # KL <= chi^2 = delta^2 / (q (1 - q)) = 4 delta^2, so kappa = 4.
            self.assertTrue(_le(kl, 4 * delta * delta))
            n_min = next(n for n in range(1, 400) if iid_tv_bernoulli(p, q, n) >= Fraction(1, 2))
            self.assertGreaterEqual(n_min, sample_wall_lower_bound(Fraction(4), delta))

    def test_tv_tensorization_edge_cases(self) -> None:
        self.assertEqual(iid_tv_bernoulli(Fraction(1, 3), Fraction(1, 3), 5), 0)
        self.assertEqual(iid_tv_bernoulli(Fraction(1), Fraction(0), 1), 1)
        self.assertEqual(iid_tv_bernoulli(Fraction(1, 3), Fraction(2, 3), 0), 0)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            sample_wall_lower_bound(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            iid_tv_bernoulli(Fraction(2), Fraction(0), 1)


if __name__ == "__main__":
    unittest.main()
