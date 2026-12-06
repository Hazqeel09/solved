"""Tests for solved.info_thermo with independent oracles.

Oracles: the protocols' work is computed phase by phase (energies, partition functions, free
energies) in interval arithmetic and compared with (a) the log-ratio closed form, (b) the
bounds proved in Lean, and (c) exact Fraction identities for the Carnot and Curzon-Ahlborn parts.
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.info_thermo import (
    carnot_and_curzon_ahlborn,
    clausius_efficiency,
    entropy_iv,
    exact_sqrt_ratio,
    feedback_mean_work,
    feedback_work_bound,
    gibbs_iv,
    kl_iv,
    landauer_bit_closed_form,
    landauer_heat_floor,
    landauer_protocol_work,
    marginals,
    mutual_information_iv,
    neq_free_energy_iv,
    reduced_power,
    to_iv,
)

F = Fraction


def certainly_le(a, b) -> bool:
    return a.b <= b.a


def overlap(a, b) -> bool:
    return max(a.a, b.a) <= min(a.b, b.b)


def rand_dist(rng: random.Random, n: int, zeros: bool = False) -> list[Fraction]:
    w = [rng.randint(0 if zeros else 1, 6) for _ in range(n)]
    if sum(w) == 0:
        w[0] = 1
    t = sum(w)
    return [F(x, t) for x in w]


def rand_joint(rng: random.Random, nx: int, ny: int, zeros: bool = False) -> list[list[Fraction]]:
    w = [[rng.randint(0 if zeros else 1, 5) for _ in range(ny)] for _ in range(nx)]
    if sum(map(sum, w)) == 0:
        w[0][0] = 1
    t = sum(map(sum, w))
    return [[F(v, t) for v in r] for r in w]


def rand_h(rng: random.Random, n: int) -> list[Fraction]:
    return [F(rng.randint(-8, 8), rng.randint(1, 4)) for _ in range(n)]


class CarnotTests(unittest.TestCase):
    def test_clausius_implies_carnot_exact(self) -> None:
        rng = random.Random(11)
        for _ in range(200):
            tc = F(rng.randint(1, 50), rng.randint(1, 5))
            th = tc + F(rng.randint(1, 50), rng.randint(1, 5))
            qh = F(rng.randint(1, 50), rng.randint(1, 5))
            qc = qh * tc / th + F(rng.randint(0, 20), rng.randint(1, 5))
            eta, carnot, eq = clausius_efficiency(tc, th, qh, qc)
            self.assertLessEqual(eta, carnot)
            self.assertEqual(eq, eta == carnot)
            self.assertEqual(eq, qc == qh * tc / th)
            self.assertTrue(0 < carnot < 1)

    def test_boundaries_and_violations(self) -> None:
        eta, carnot, eq = clausius_efficiency(F(300), F(600), F(10), F(5))
        self.assertEqual((eta, carnot, eq), (F(1, 2), F(1, 2), True))
        with self.assertRaises(ValueError):
            clausius_efficiency(F(300), F(600), F(10), F(4))  # violates Clausius
        with self.assertRaises(ValueError):
            clausius_efficiency(F(600), F(300), F(10), F(5))
        with self.assertRaises(ValueError):
            clausius_efficiency(F(300), F(600), F(0), F(5))


class CurzonAhlbornTests(unittest.TestCase):
    def test_unique_maximiser_exact(self) -> None:
        tc, th, k = F(9), F(16), F(4)
        xs = exact_sqrt_ratio(tc, th)
        self.assertEqual(xs, F(3, 4))
        pmax = reduced_power(tc, th, k, xs)
        self.assertEqual(pmax, k / 2 * (4 - 3) ** 2)  # (k/2)(sqrt th - sqrt tc)^2 = 2
        rng = random.Random(5)
        for _ in range(500):
            x = F(rng.randint(1, 400), rng.randint(1, 400))
            if x == xs:
                continue
            self.assertLess(reduced_power(tc, th, k, x), pmax)
        # efficiency of the reduced model, strictly below Carnot
        self.assertEqual(1 - xs, F(1, 4))
        self.assertLess(1 - xs, 1 - tc / th)

    def test_float_helper_and_validation(self) -> None:
        eta_c, eta_ca, p_max = carnot_and_curzon_ahlborn(300.0, 1200.0, 4.0)
        self.assertAlmostEqual(eta_c, 0.75, places=12)  # sanity only (float)
        self.assertAlmostEqual(eta_ca, 0.5, places=12)
        self.assertAlmostEqual(p_max, 2.0 * (math.sqrt(1200.0) - math.sqrt(300.0)) ** 2, places=9)
        with self.assertRaises(ValueError):
            exact_sqrt_ratio(F(2), F(3))
        with self.assertRaises(ValueError):
            exact_sqrt_ratio(F(3), F(2))
        with self.assertRaises(ValueError):
            reduced_power(F(1), F(2), F(1), F(0))
        with self.assertRaises(ValueError):
            carnot_and_curzon_ahlborn(400.0, 300.0)


class LandauerProtocolTests(unittest.TestCase):
    def test_bit_protocol_matches_closed_form_and_bound(self) -> None:
        kt = F(3, 2)
        for eps in (F(1, 100), F(1, 10), F(1, 3), F(2, 5), F(1, 2), F(3, 5), F(9, 10)):
            p = [F(1, 2), F(1, 2)]
            target = [eps, 1 - eps]  # basis order (true, false); symmetric source
            w, relaxed = landauer_protocol_work(kt, [F(0), F(0)], p, target)
            closed, bound = landauer_bit_closed_form(kt, eps)
            self.assertTrue(overlap(w, closed), eps)
            self.assertTrue(overlap(relaxed[0], to_iv(eps)) and overlap(relaxed[1], to_iv(1 - eps)))
            # Lean: bound <= work (consistent as interval; strict for eps != 1/2)
            self.assertLessEqual(bound.a, w.b)
            if eps != F(1, 2):
                self.assertTrue(certainly_le(bound, w), eps)
                self.assertGreater(w.a, 0)
            else:
                self.assertLess(abs(w.mid), 1e-12)

    def test_erasure_floor_limit_is_log2(self) -> None:
        # bound kT(ln2 - h(eps)) increases to kT ln 2 as eps -> 0, never beyond
        kt = F(1)
        ln2 = iv.log(iv.mpf(2))
        previous = None
        for k in range(1, 8):
            eps = F(1, 10**k)
            _, bound = landauer_bit_closed_form(kt, eps)
            self.assertTrue(certainly_le(bound, ln2))
            if previous is not None:
                self.assertTrue(certainly_le(previous, bound))
            previous = bound

    def test_general_identity_and_inequality_random(self) -> None:
        rng = random.Random(2024)
        for _ in range(60):
            n = rng.randint(2, 5)
            kt = F(rng.randint(1, 5), rng.randint(1, 3))
            h = rand_h(rng, n)
            p = rand_dist(rng, n, zeros=True)
            q = rand_dist(rng, n)  # strictly positive
            w, relaxed = landauer_protocol_work(kt, h, p, q)
            for r, qi in zip(relaxed, q):
                self.assertTrue(overlap(r, to_iv(qi)))
            dF = neq_free_energy_iv(h, kt, q) - neq_free_energy_iv(h, kt, p)
            kl = kl_iv(p, q)
            self.assertTrue(overlap(w, dF + to_iv(kt) * kl))  # identity
            self.assertGreaterEqual(kl.b, 0)
            self.assertLessEqual(dF.a, w.b)  # W >= dF (Gibbs inequality)

    def test_equality_when_target_equals_source(self) -> None:
        kt, h, p = F(1), [F(0), F(1), F(2)], [F(1, 2), F(1, 3), F(1, 6)]
        w, _ = landauer_protocol_work(kt, h, p, p)
        self.assertLess(abs(w.mid), 1e-12)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            landauer_protocol_work(F(1), [F(0), F(0)], [F(1, 2), F(1, 2)], [F(1), F(0)])
        with self.assertRaises(ValueError):
            landauer_protocol_work(F(0), [F(0), F(0)], [F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)])
        with self.assertRaises(ValueError):
            landauer_protocol_work(F(1), [F(0)], [F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)])
        with self.assertRaises(ValueError):
            landauer_bit_closed_form(F(1), F(0))
        with self.assertRaises(ValueError):
            landauer_heat_floor(1.0, 300.0, 0)

    def test_textbook_floor_scales_linearly(self) -> None:
        q1 = landauer_heat_floor(1.380649e-23, 300.0, 1)
        self.assertAlmostEqual(landauer_heat_floor(1.380649e-23, 300.0, 3) / q1, 3.0, places=12)


class FeedbackTests(unittest.TestCase):
    def test_equilibrium_start_bound_random(self) -> None:
        rng = random.Random(77)
        for _ in range(60):
            nx, ny = rng.randint(2, 4), rng.randint(1, 3)
            kt = F(rng.randint(1, 4), rng.randint(1, 3))
            q = [rand_dist(rng, ny, zeros=True) for _ in range(nx)]
            joint = [[F(1, nx) * v for v in row] for row in q]  # P_X uniform = Gibbs of H0 = 0
            h0 = [F(0)] * nx
            hy = [rand_h(rng, nx) for _ in range(ny)]
            work = feedback_mean_work(kt, h0, hy, joint)
            info = to_iv(kt) * mutual_information_iv(joint)
            self.assertLessEqual(work.a, info.b)
            self.assertTrue(certainly_le(work, info) or overlap(work, info))
            bound = feedback_work_bound(kt, h0, joint)
            self.assertTrue(overlap(bound, info))  # KL(P_X || pi_0) = 0 here

    def test_work_equals_log_ratio_form(self) -> None:
        # second derivation: w(x, y) = kT ln(pi_y(x) / pi_0(x))
        rng = random.Random(3)
        for _ in range(30):
            nx, ny = rng.randint(2, 4), rng.randint(1, 3)
            kt = F(rng.randint(1, 3), 2)
            joint = rand_joint(rng, nx, ny, zeros=True)
            h0, hy = rand_h(rng, nx), [rand_h(rng, nx) for _ in range(ny)]
            pi0, _ = gibbs_iv(h0, kt)
            acc = iv.mpf(0)
            for y in range(ny):
                piy, _ = gibbs_iv(hy[y], kt)
                for x in range(nx):
                    if joint[x][y] != 0:
                        acc += to_iv(joint[x][y]) * to_iv(kt) * (iv.log(piy[x]) - iv.log(pi0[x]))
            self.assertTrue(overlap(feedback_mean_work(kt, h0, hy, joint), acc))

    def test_general_initial_state_bound(self) -> None:
        rng = random.Random(9)
        for _ in range(60):
            nx, ny = rng.randint(2, 4), rng.randint(1, 3)
            kt = F(rng.randint(1, 3), rng.randint(1, 2))
            joint = rand_joint(rng, nx, ny, zeros=True)
            h0, hy = rand_h(rng, nx), [rand_h(rng, nx) for _ in range(ny)]
            work = feedback_mean_work(kt, h0, hy, joint)
            self.assertLessEqual(work.a, feedback_work_bound(kt, h0, joint).b)

    def test_matched_feedback_attains_kt_times_information(self) -> None:
        rng = random.Random(21)
        for _ in range(25):
            nx, ny = rng.randint(2, 4), rng.randint(2, 3)
            kt = F(rng.randint(1, 3), rng.randint(1, 2))
            q = [rand_dist(rng, ny) for _ in range(nx)]
            joint = [[F(1, nx) * v for v in row] for row in q]
            _, py = marginals(joint)
            hy = []
            for y in range(ny):
                post = [joint[x][y] / py[y] for x in range(nx)]
                hy.append([-to_iv(kt) * iv.log(to_iv(c)) for c in post])  # Gibbs state = posterior
            work = feedback_mean_work(kt, [F(0)] * nx, hy, joint)
            info = to_iv(kt) * mutual_information_iv(joint)
            self.assertTrue(overlap(work, info))
            self.assertLess((work - info).delta, 1e-9)

    def test_unmatched_feedback_is_strictly_below(self) -> None:
        kt = F(1)
        joint = [[F(3, 8), F(1, 8)], [F(1, 8), F(3, 8)]]  # correlated bit, uniform X
        h0 = [F(0), F(0)]
        good = [
            [-iv.log(iv.mpf(3) / 4), -iv.log(iv.mpf(1) / 4)],
            [-iv.log(iv.mpf(1) / 4), -iv.log(iv.mpf(3) / 4)],
        ]
        info = mutual_information_iv(joint)
        self.assertTrue(overlap(feedback_mean_work(kt, h0, good, joint), info))
        worse = [[F(0), F(1)], [F(1), F(0)]]  # mis-tuned feedback
        self.assertTrue(certainly_le(feedback_mean_work(kt, h0, worse, joint), info))
        self.assertLess(info.mid, iv.log(iv.mpf(2)).mid)  # I(X;Y) < ln 2 here

    def test_degenerate_cases(self) -> None:
        kt = F(1)
        # independent X, Y: I = 0, so mean work <= 0 for every feedback Hamiltonian
        joint = [[F(1, 6), F(1, 6)], [F(1, 6), F(1, 6)], [F(1, 6), F(1, 6)]]
        self.assertLess(abs(mutual_information_iv(joint).mid), 1e-12)
        h0 = [F(0)] * 3
        hy = [[F(1), F(0), F(2)], [F(0), F(0), F(0)]]
        self.assertLessEqual(feedback_mean_work(kt, h0, hy, joint).a, 0)
        # Hy = H0 gives zero work on every trajectory
        self.assertLess(abs(feedback_mean_work(kt, h0, [h0, h0], joint).mid), 1e-12)
        # a single outcome carries no information
        one = [[F(1, 3)], [F(1, 3)], [F(1, 3)]]
        self.assertLess(abs(mutual_information_iv(one).mid), 1e-12)
        self.assertLessEqual(feedback_mean_work(kt, h0, [[F(2), F(0), F(1)]], one).a, 0)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            marginals([[F(1, 2), F(1, 3)]])
        with self.assertRaises(ValueError):
            marginals([[F(1, 2)], [F(1, 2), F(0)]])
        with self.assertRaises(ValueError):
            feedback_mean_work(F(-1), [F(0), F(0)], [[F(0), F(0)]], [[F(1, 2)], [F(1, 2)]])
        with self.assertRaises(ValueError):
            feedback_mean_work(F(1), [F(0)], [[F(0), F(0)]], [[F(1, 2)], [F(1, 2)]])
        with self.assertRaises(ValueError):
            entropy_iv([F(1, 2), F(1, 3)])


if __name__ == "__main__":
    unittest.main()
