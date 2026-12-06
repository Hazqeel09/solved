"""Tests for SSM discretization stability, BIBO envelope, memory horizon, and state-dimension bounds."""

from __future__ import annotations

import cmath
import itertools
import random
import unittest
from fractions import Fraction

from solved.ssm_stability import (
    controllability_matrix,
    discretize_scalar_decay,
    euler_is_stable,
    exact_rank,
    hankel_matrix,
    markov_parameters,
    mat_mul,
    mat_pow,
    nullspace_vector,
    simulate_scalar_ssm,
    ssm_bibo_gain_bound,
    ssm_memory_horizon_ceiling,
)


def _rand_matrix(
    rng: random.Random, n: int, m: int, zero_prob: float = 0.3
) -> list[list[Fraction]]:
    return [
        [
            Fraction(0)
            if rng.random() < zero_prob
            else Fraction(rng.randint(-3, 3), rng.randint(1, 3))
            for _ in range(m)
        ]
        for _ in range(n)
    ]


class SSMStabilityTests(unittest.TestCase):
    def test_discretization_stability_and_euler_blowup(self) -> None:
        zoh, euler, tustin = discretize_scalar_decay(3.0, 1.0)
        self.assertTrue(0.0 < zoh < 1.0)
        self.assertGreaterEqual(abs(euler), 1.0)  # lam * dt = 3 >= 2 destabilizes Euler
        self.assertLess(abs(tustin), 1.0)  # Tustin unconditionally A-stable

    def test_euler_stability_region_exact(self) -> None:
        for num in range(1, 400):
            x = Fraction(num, 100)
            self.assertEqual(euler_is_stable(x), x < 2)
        self.assertFalse(euler_is_stable(Fraction(2)))  # |1 - 2| = 1: marginal
        with self.assertRaises(ValueError):
            euler_is_stable(Fraction(0))

    def test_complex_zoh_and_tustin_stability_sampled(self) -> None:
        # Float sanity check (not a certificate): Re(lam) < 0 implies both factors have modulus < 1.
        rng = random.Random(3)
        for _ in range(500):
            lam = complex(-rng.uniform(1e-3, 50.0), rng.uniform(-100.0, 100.0))
            dt = rng.uniform(1e-3, 10.0)
            self.assertLess(abs(cmath.exp(dt * lam)), 1.0)
            self.assertLess(abs((1 + dt * lam / 2) / (1 - dt * lam / 2)), 1.0)
        # Re(lam) > 0 breaks Tustin stability: the hypothesis matters.
        lam = complex(0.5, 3.0)
        self.assertGreater(abs((1 + lam / 2) / (1 - lam / 2)), 1.0)

    def test_bibo_gain_and_memory_horizon(self) -> None:
        fin, inf = ssm_bibo_gain_bound(Fraction(1, 2), Fraction(3), Fraction(2), 4)
        self.assertEqual(inf, Fraction(12))
        self.assertEqual(fin, Fraction(45, 4))
        self.assertLess(fin, inf)

        exact, linear = ssm_memory_horizon_ceiling(0.99, 0.1)
        self.assertLessEqual(exact, linear)
        self.assertGreater(exact, 220.0)

    def test_bibo_envelope_exhaustive_over_sign_inputs_and_attainment(self) -> None:
        # Exhaustive over all inputs u_t in {-U, +U}, T <= 8: envelope holds; for a, b >= 0,
        # h0 >= 0 the constant input +U attains it (attainment condition).
        U = Fraction(2)
        for a in (Fraction(-3, 4), Fraction(0), Fraction(1, 2), Fraction(9, 10)):
            for b in (Fraction(-2), Fraction(3, 2)):
                h0 = Fraction(1, 3)
                for T in range(0, 9):
                    fin, _ = ssm_bibo_gain_bound(a, b, U, T)
                    bound = abs(a) ** T * abs(h0) + fin
                    best = max(
                        abs(simulate_scalar_ssm(a, b, h0, [s * U for s in signs]))
                        for signs in itertools.product((-1, 1), repeat=T)
                    )
                    self.assertLessEqual(best, bound)
                    if a >= 0 and b >= 0:
                        self.assertEqual(best, bound)
                    if a >= 0 and b >= 0:
                        const = simulate_scalar_ssm(a, b, h0, [U] * T)
                        self.assertEqual(const, bound)

    def test_memory_horizon_against_brute_force(self) -> None:
        rng = random.Random(5)
        for _ in range(100):
            a = Fraction(rng.randint(1, 99), 100)
            eps = Fraction(rng.randint(1, 99), 100)
            longest = 0
            while a ** (longest + 1) >= eps:
                longest += 1
            exact, linear = ssm_memory_horizon_ceiling(float(a), float(eps))
            self.assertLessEqual(longest, exact + 1e-9)  # float sanity check
            self.assertLessEqual(exact, linear + 1e-9)
            # sharpness of the floor: the first lag with a^L < eps exceeds the ceiling
            self.assertGreater(longest + 1, exact - 1e-9)

    def test_hankel_rank_at_most_state_dimension(self) -> None:
        rng = random.Random(17)
        for n in (1, 2, 3, 4):
            for _ in range(25):
                a = _rand_matrix(rng, n, n)
                b = [x[0] for x in _rand_matrix(rng, n, 1)]
                c = [x[0] for x in _rand_matrix(rng, n, 1)]
                for size in (1, 3, 6):
                    h = markov_parameters(a, b, c, 2 * size)
                    self.assertLessEqual(exact_rank(hankel_matrix(h, size, size)), n)
                # the Hankel matrix equals (observability) x (controllability)
                size = 5
                h = markov_parameters(a, b, c, 2 * size)
                obs = [
                    [
                        sum((c[q] * mat_pow(a, i)[q][m] for q in range(n)), Fraction(0))
                        for m in range(n)
                    ]
                    for i in range(size)
                ]
                ctrl = controllability_matrix(a, b, size)
                self.assertEqual(mat_mul(obs, ctrl), hankel_matrix(h, size, size))

    def test_delay_kernel_needs_k0_plus_one_states_and_shift_register_attains(self) -> None:
        for k0 in range(0, 6):
            n = k0 + 1
            # shift register: A = nilpotent shift, b = e_0, c = e_{k0}; h_k = [k == k0]
            a = [[Fraction(int(i == j + 1)) for j in range(n)] for i in range(n)]
            b = [Fraction(int(i == 0)) for i in range(n)]
            c = [Fraction(int(i == k0)) for i in range(n)]
            h = markov_parameters(a, b, c, 2 * k0 + 1)
            self.assertEqual(h, [Fraction(int(k == k0)) for k in range(2 * k0 + 1)])
            self.assertEqual(exact_rank(hankel_matrix(h, k0 + 1, k0 + 1)), k0 + 1)
        # No smaller random system reproduces a delay kernel of lag 3 (rank argument spot-check).
        rng = random.Random(23)
        target = [Fraction(int(k == 3)) for k in range(7)]
        for _ in range(300):
            n = rng.randint(1, 3)
            a = _rand_matrix(rng, n, n)
            b = [x[0] for x in _rand_matrix(rng, n, 1)]
            c = [x[0] for x in _rand_matrix(rng, n, 1)]
            self.assertNotEqual(markov_parameters(a, b, c, 7), target)

    def test_recall_not_injective_when_window_exceeds_state(self) -> None:
        rng = random.Random(29)
        for n in (1, 2, 3):
            for _ in range(20):
                a = _rand_matrix(rng, n, n)
                b = [x[0] for x in _rand_matrix(rng, n, 1)]
                length = n + 1 + rng.randint(0, 3)
                ctrl = controllability_matrix(a, b, length)
                v = nullspace_vector(ctrl)
                self.assertIsNotNone(v)
                assert v is not None
                self.assertTrue(any(x != 0 for x in v))
                state = [
                    sum((ctrl[i][j] * v[j] for j in range(length)), Fraction(0)) for i in range(n)
                ]
                self.assertEqual(state, [Fraction(0)] * n)
        # window <= state dimension with a controllable pair: injective (boundary case)
        a = [[Fraction(int(i == j + 1)) for j in range(3)] for i in range(3)]
        b = [Fraction(1), Fraction(0), Fraction(0)]
        self.assertIsNone(nullspace_vector(controllability_matrix(a, b, 3)))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            discretize_scalar_decay(0.0, 1.0)
        with self.assertRaises(ValueError):
            ssm_bibo_gain_bound(Fraction(1), Fraction(1), Fraction(1), 5)
        with self.assertRaises(ValueError):
            ssm_memory_horizon_ceiling(1.0, 0.1)
        with self.assertRaises(ValueError):
            hankel_matrix([Fraction(1)], 2, 2)
        with self.assertRaises(ValueError):
            markov_parameters([[Fraction(1)]], [Fraction(1), Fraction(2)], [Fraction(1)], 3)
        with self.assertRaises(ValueError):
            mat_pow([[Fraction(1), Fraction(0)]], 2)


if __name__ == "__main__":
    unittest.main()
