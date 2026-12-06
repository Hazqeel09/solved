"""Tests for dynamic geofence standoff radius, discrete-time CBF invariance, and QP filter."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.geofence_cbf import (
    agent_position,
    cbf_qp_optimal_value_sq,
    cbf_qp_safety_filter,
    discrete_cbf_lower_bound,
    integrator_one_step_safe,
    intersample_safety_margin,
    minimum_standoff_radius,
    sampled_data_margin_safe,
    simulate_worst_case_cbf,
    stopping_time,
    tent_barrier,
    worst_case_min_clearance,
)


class GeofenceCBFTests(unittest.TestCase):
    def test_minimum_standoff_radius_and_degradation(self) -> None:
        r_nom = minimum_standoff_radius(
            v_agent=Fraction(3),
            v_obstacle=Fraction(3, 2),
            a_brake=Fraction(15),
            degradation=Fraction(1),
            delay=Fraction(1, 20),
            loc_error=Fraction(1, 10),
        )
        r_deg = minimum_standoff_radius(
            v_agent=Fraction(3),
            v_obstacle=Fraction(3, 2),
            a_brake=Fraction(15),
            degradation=Fraction(7, 10),
            delay=Fraction(1, 20),
            loc_error=Fraction(1, 10),
        )
        self.assertGreater(r_deg, r_nom)
        # Verify exact decomposition: braking + reaction + obstacle advance + loc_error
        self.assertEqual(
            r_nom,
            Fraction(9, 30)
            + Fraction(3, 20)
            + Fraction(3, 2) * (Fraction(1, 20) + Fraction(1, 5))
            + Fraction(1, 10),
        )

    def test_discrete_cbf_and_intersample_margin(self) -> None:
        h0 = Fraction(5)
        for k in range(6):
            self.assertGreaterEqual(discrete_cbf_lower_bound(h0, Fraction(1, 4), k), 0)
        self.assertEqual(discrete_cbf_lower_bound(h0, Fraction(1), 1), Fraction(0))
        self.assertEqual(intersample_safety_margin(Fraction(6), Fraction(1, 50)), Fraction(3, 50))

    def test_cbf_qp_filter_feasibility_and_pythagorean_optimality(self) -> None:
        a = [Fraction(3), Fraction(4)]
        b = Fraction(-10)
        u_nom = [Fraction(0), Fraction(0)]  # g = -10 < 0 -> projects to (6/5, 8/5)
        u_star = cbf_qp_safety_filter(a, b, u_nom)
        self.assertEqual(u_star, [Fraction(6, 5), Fraction(8, 5)])
        self.assertEqual(sum(ai * ui for ai, ui in zip(a, u_star, strict=True)) + b, 0)

        # Any feasible u obeys ||u - u_nom||^2 >= ||u_star - u_nom||^2 + ||u - u_star||^2
        for u in ([Fraction(4), Fraction(0)], [Fraction(2), Fraction(2)], u_star):
            self.assertGreaterEqual(sum(ai * ui for ai, ui in zip(a, u, strict=True)) + b, 0)
            lhs = sum((ui - ni) ** 2 for ui, ni in zip(u, u_nom, strict=True))
            rhs = sum((si - ni) ** 2 for si, ni in zip(u_star, u_nom, strict=True)) + sum(
                (ui - si) ** 2 for ui, si in zip(u, u_star, strict=True)
            )
            self.assertGreaterEqual(lhs, rhs)

        # Already feasible nominal control passes through untouched
        u_safe = [Fraction(4), Fraction(1)]
        self.assertEqual(cbf_qp_safety_filter(a, b, u_safe), u_safe)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            minimum_standoff_radius(
                Fraction(1), Fraction(1), Fraction(10), Fraction(0), Fraction(0), Fraction(0)
            )
        with self.assertRaises(ValueError):
            discrete_cbf_lower_bound(Fraction(1), Fraction(3, 2), 1)
        with self.assertRaises(ValueError):
            cbf_qp_safety_filter(
                [Fraction(0), Fraction(0)], Fraction(0), [Fraction(1), Fraction(1)]
            )


class GeofencePartIITests(unittest.TestCase):
    """Independent oracles for the Lean theorems 6-16 (exact Fraction arithmetic)."""

    def test_cbf_rate_attained_and_alpha_threshold(self) -> None:
        # Worst admissible input of x+ = x + u: trajectory equals (1-alpha)^k x0 exactly.
        for alpha in (Fraction(0), Fraction(1, 3), Fraction(1)):
            traj = simulate_worst_case_cbf(Fraction(7), alpha, 6)
            for k, x in enumerate(traj):
                self.assertEqual(x, discrete_cbf_lower_bound(Fraction(7), alpha, k))
                self.assertGreaterEqual(x, 0)
        # alpha > 1: the same admissible input leaves the safe set at step 1.
        for alpha in (Fraction(11, 10), Fraction(2), Fraction(5)):
            self.assertLess(simulate_worst_case_cbf(Fraction(1), alpha, 1)[1], 0)
            self.assertFalse(integrator_one_step_safe(alpha, Fraction(1)))
        self.assertTrue(integrator_one_step_safe(Fraction(1), Fraction(1)))
        # brute force over admissible inputs: threshold is exactly alpha <= 1
        for alpha in (Fraction(1, 2), Fraction(1), Fraction(9, 8), Fraction(3)):
            ok = all(
                x + u >= 0
                for x in (Fraction(i, 4) for i in range(0, 9))
                for u in (Fraction(j, 8) for j in range(-80, 81))
                if (1 - alpha) * x <= x + u
            )
            self.assertEqual(ok, alpha <= 1)

    def test_standoff_radius_against_time_grid_oracle(self) -> None:
        params = dict(
            v_agent=Fraction(3),
            v_obstacle=Fraction(3, 2),
            a_brake=Fraction(15),
            degradation=Fraction(7, 10),
            delay=Fraction(1, 20),
            loc_error=Fraction(1, 10),
        )
        radius = minimum_standoff_radius(**params)
        # at d = R the minimal clearance over the horizon is exactly 0; below R it is negative.
        self.assertEqual(worst_case_min_clearance(radius, grid=200, **params), 0)
        self.assertLess(worst_case_min_clearance(radius - Fraction(1, 1000), grid=200, **params), 0)
        self.assertGreater(
            worst_case_min_clearance(radius + Fraction(1, 1000), grid=200, **params), 0
        )
        rng = random.Random(7)
        for _ in range(30):
            p = dict(
                v_agent=Fraction(rng.randint(0, 12)),
                v_obstacle=Fraction(rng.randint(0, 6)),
                a_brake=Fraction(rng.randint(1, 20)),
                degradation=Fraction(rng.randint(1, 10), 10),
                delay=Fraction(rng.randint(0, 10), 10),
                loc_error=Fraction(rng.randint(0, 5), 5),
            )
            r = minimum_standoff_radius(**p)
            self.assertEqual(worst_case_min_clearance(r, grid=40, **p), 0)
            self.assertLess(worst_case_min_clearance(r - Fraction(1, 100), grid=40, **p), 0)

    def test_standoff_degenerate_and_position(self) -> None:
        # stationary agent, no delay: R = loc_error
        self.assertEqual(
            minimum_standoff_radius(
                Fraction(0), Fraction(5), Fraction(1), Fraction(1), Fraction(0), Fraction(1, 4)
            ),
            Fraction(1, 4),
        )
        decel, delay, v = Fraction(6), Fraction(1, 2), Fraction(3)
        t_stop = stopping_time(v, decel, delay)
        self.assertEqual(agent_position(v, decel, delay, t_stop), v * delay + v * v / (2 * decel))
        # position never exceeds the stopping distance and is nondecreasing on [0, T]
        prev = Fraction(0)
        for i in range(101):
            pos = agent_position(v, decel, delay, t_stop * i / 100)
            self.assertGreaterEqual(pos, prev)
            self.assertLessEqual(pos, v * delay + v * v / (2 * decel))
            prev = pos
        with self.assertRaises(ValueError):
            agent_position(v, Fraction(0), delay, Fraction(1))

    def test_sampling_margin_sharp_tent(self) -> None:
        m, dt, t0 = Fraction(6), Fraction(1, 5), Fraction(2)
        margin = intersample_safety_margin(m, dt)
        mid = t0 + dt / 2
        # extremal barrier at margin M dt / 2: endpoints = margin, touches zero at the midpoint
        self.assertEqual(tent_barrier(m, t0, dt, margin, t0), margin)
        self.assertEqual(tent_barrier(m, t0, dt, margin, t0 + dt), margin)
        self.assertEqual(tent_barrier(m, t0, dt, margin, mid), 0)
        # any smaller margin is violated between samples
        smaller = margin - Fraction(1, 100)
        self.assertLess(tent_barrier(m, t0, dt, smaller, mid), 0)
        # grid oracle: Lipschitz tent with margin >= M dt/2 never negative
        for i in range(101):
            self.assertGreaterEqual(tent_barrier(m, t0, dt, margin, t0 + dt * i / 100), 0)
        self.assertTrue(sampled_data_margin_safe([margin, margin + 1], m, dt))
        self.assertFalse(sampled_data_margin_safe([margin, smaller], m, dt))
        with self.assertRaises(ValueError):
            intersample_safety_margin(m, Fraction(0))

    def test_sampled_data_margin_against_actual_trajectory(self) -> None:
        m, dt, t0 = Fraction(5), Fraction(1, 4), Fraction(1, 3)

        def sample_and_scan(h) -> tuple[list[Fraction], Fraction]:
            samples = [h(t0 + k * dt) for k in range(6)]
            scan = min(h(t0 + Fraction(i, 400)) for i in range(0, 1201))
            return samples, scan

        # Shifted tent barrier: margin condition holds iff the true minimum is >= 0 (sharp).
        for c in (
            Fraction(-3, 10),
            Fraction(-1, 100),
            Fraction(0),
            Fraction(1, 100),
            Fraction(1, 2),
        ):

            def tent(t: Fraction, c: Fraction = c) -> Fraction:
                return m * abs((t - t0) % dt - dt / 2) + c

            samples, scan = sample_and_scan(tent)
            self.assertEqual(sampled_data_margin_safe(samples, m, dt), c >= 0)
            self.assertEqual(scan >= 0, c >= 0)
        # Random piecewise-linear M-Lipschitz barriers: whenever every sample passes the margin
        # test, the actual barrier is nonnegative on the whole scan (soundness).
        rng = random.Random(21)
        passed = 0
        for _ in range(60):
            knots = [Fraction(rng.randint(2, 8), 4) for _ in range(8)]

            def pl(t: Fraction, knots: list[Fraction] = knots) -> Fraction:
                x = (t - t0) / dt
                i = min(int(x), len(knots) - 2)
                w = x - i
                val = knots[i] + w * (knots[i + 1] - knots[i])
                return val

            slope = max(abs(knots[i + 1] - knots[i]) for i in range(7)) / dt
            if slope > m:
                continue  # not M-Lipschitz; hypothesis of the theorem fails
            samples = [pl(t0 + k * dt) for k in range(7)]
            if sampled_data_margin_safe(samples, m, dt):
                passed += 1
                self.assertGreaterEqual(min(pl(t0 + Fraction(i, 400)) for i in range(0, 701)), 0)
        self.assertGreater(passed, 0)

    def test_qp_filter_against_grid_bruteforce(self) -> None:
        a = [Fraction(3), Fraction(4)]
        b = Fraction(-10)
        u_nom = [Fraction(1, 2), Fraction(-1, 3)]
        u_star = cbf_qp_safety_filter(a, b, u_nom)
        value_sq = sum((x - y) ** 2 for x, y in zip(u_star, u_nom, strict=True))
        self.assertEqual(value_sq, cbf_qp_optimal_value_sq(a, b, u_nom))
        best = None
        step = Fraction(1, 10)
        for i in range(-30, 51):
            for j in range(-30, 51):
                u = [step * i, step * j]
                if a[0] * u[0] + a[1] * u[1] + b < 0:
                    continue
                dist = (u[0] - u_nom[0]) ** 2 + (u[1] - u_nom[1]) ** 2
                best = dist if best is None or dist < best else best
                # Pythagorean inequality from the proof
                self.assertGreaterEqual(
                    dist, value_sq + (u[0] - u_star[0]) ** 2 + (u[1] - u_star[1]) ** 2
                )
        assert best is not None
        self.assertGreaterEqual(best, value_sq)
        # grid spacing 1/10: the best grid point is within (|a|_1 step) of the optimum
        self.assertLess(best - value_sq, Fraction(1, 2))

    def test_qp_filter_nonexpansive_and_idempotent_randomized(self) -> None:
        rng = random.Random(11)
        for _ in range(200):
            a = [Fraction(rng.randint(-5, 5)) for _ in range(3)]
            if not any(a):
                continue
            b = Fraction(rng.randint(-9, 9))
            x = [Fraction(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(3)]
            y = [Fraction(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(3)]
            fx, fy = cbf_qp_safety_filter(a, b, x), cbf_qp_safety_filter(a, b, y)
            self.assertLessEqual(
                sum((p - q) ** 2 for p, q in zip(fx, fy, strict=True)),
                sum((p - q) ** 2 for p, q in zip(x, y, strict=True)),
            )
            self.assertEqual(cbf_qp_safety_filter(a, b, fx), fx)  # projection is idempotent
            self.assertGreaterEqual(sum(p * q for p, q in zip(a, fx, strict=True)) + b, 0)

    def test_closed_loop_filtered_cbf_never_unsafe(self) -> None:
        # h(k+1) = <a_k, u_k> + c_k with random a_k, c_k and arbitrary nominal inputs.
        rng = random.Random(3)
        alpha = Fraction(1, 4)
        h = Fraction(2)
        h0 = h
        for k in range(40):
            a = [Fraction(rng.randint(-4, 4)) for _ in range(2)]
            if not any(a):
                a = [Fraction(1), Fraction(0)]
            c = Fraction(rng.randint(-6, 6), 2)
            u_nom = [Fraction(rng.randint(-9, 9)), Fraction(rng.randint(-9, 9))]
            u = cbf_qp_safety_filter(a, c - (1 - alpha) * h, u_nom)
            h = a[0] * u[0] + a[1] * u[1] + c
            self.assertGreaterEqual(h, (1 - alpha) ** (k + 1) * h0)
            self.assertGreaterEqual(h, 0)


if __name__ == "__main__":
    unittest.main()
