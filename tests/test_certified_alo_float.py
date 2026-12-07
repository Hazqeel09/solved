import math
import unittest
from fractions import Fraction

import numpy as np
from mpmath import mp, mpf

from solved import certified_alo_float as caf
from solved.certified_alo import (
    build_design,
    certify,
    exact_loo_logits,
    num_params,
    penalty_diagonal,
)


def newton_fit(x, y, k, lam, intercept, iters=60):
    """Plain float64 Newton for the penalised multinomial objective (untrusted, like arah)."""
    n, p = len(x), len(x[0])
    m = num_params(p, k, intercept)
    a_all = [np.array(build_design(r, k, intercept), dtype=float) for r in x]
    lam_d = np.array(penalty_diagonal(p, k, lam, intercept), dtype=float)
    phi = np.zeros(m)
    for _ in range(iters):
        g = lam_d * phi
        h = np.diag(lam_d)
        for j in range(n):
            z = a_all[j] @ phi
            pi = np.exp(z - z.max())
            pi /= pi.sum()
            e = pi.copy()
            e[y[j]] -= 1
            g = g + a_all[j].T @ e
            h = h + a_all[j].T @ (np.diag(pi) - np.outer(pi, pi)) @ a_all[j]
        step = np.linalg.solve(h, g)
        phi = phi - step
        if np.max(np.abs(step)) < 1e-14:
            break
    return phi.tolist()


def make_problem(seed, n, p, k, scale_row=None):
    rng = np.random.default_rng(seed)
    x = rng.normal(size=(n, p))
    if scale_row is not None:
        x[scale_row] *= 8.0
    y = [i % k for i in range(n)]
    return x.tolist(), y


def true_error(x, y, k, lam, intercept, phi_hat, i, alo_logits):
    """Distance of the exact leave-i-out logits (40-digit Newton) from ``alo_logits``."""
    with mp.workdps(40):
        xm = [[mpf(v) for v in row] for row in x]
        z, _loss, ok = exact_loo_logits(
            xm, y, k, lam, intercept, i, phi0=[mpf(v) for v in phi_hat], tol=mpf(10) ** -28
        )
        if not ok:
            return None
        return mp.sqrt(sum((z[c] - mpf(alo_logits[c])) ** 2 for c in range(k)))


class SoundnessMixin:
    def assert_sound(self, x, y, k, lam, intercept, phi_hat, results, limit=None):
        checked = 0
        for r in results:
            if not r["certified"]:
                continue
            if limit is not None and checked >= limit:
                break
            err = true_error(x, y, k, lam, intercept, phi_hat, r["i"], r["alo_logits"])
            self.assertIsNotNone(err, "certified sample has no leave-one-out minimiser")
            self.assertLessEqual(err, mpf(r["logit_bound"]), f"sample {r['i']} bound violated")
            checked += 1
        return checked


class ExactHelperTests(unittest.TestCase):
    def test_rounding_directions(self):
        for q in (
            Fraction(1, 3),
            Fraction(-7, 5),
            Fraction(22, 7),
            Fraction(0),
            Fraction(-1, 10**9),
        ):
            for bits in (4, 20, 96):
                up, down = caf._round_up(q, bits), caf._round_down(q, bits)
                self.assertGreaterEqual(up, q)
                self.assertLessEqual(down, q)
                self.assertLessEqual(up - down, Fraction(1, 1 << bits))
                self.assertEqual(up.denominator & (up.denominator - 1), 0)

    def test_sqrt_up_is_upper_bound_and_tight(self):
        for q in (
            Fraction(2),
            Fraction(1, 3),
            Fraction(10**30 + 7),
            Fraction(1, 10**20),
            Fraction(9),
        ):
            s = caf._sqrt_up(q)
            self.assertGreaterEqual(s * s, q)
            self.assertLessEqual(max(s - Fraction(1, 1 << 63), Fraction(0)) ** 2, q)
        self.assertEqual(caf._sqrt_up(Fraction(0)), 0)
        with self.assertRaises(caf.CheckFailure):
            caf._sqrt_up(Fraction(-1))

    def test_exp_enclosure_contains_exp_and_is_tight(self):
        points = [
            Fraction(v) for v in ("0", "1", "-1", "2.5", "-3.7", "20", "-60", "100", "-199.5")
        ]
        points += [Fraction(1, 3), Fraction(-22, 7), Fraction(5, 1000)]
        with mp.workdps(80):
            for x in points:
                lo, hi = caf.exp_enclosure(x)
                true = mp.exp(mpf(x.numerator) / mpf(x.denominator))
                self.assertLessEqual(mpf(lo.numerator) / lo.denominator, true)
                self.assertGreaterEqual(mpf(hi.numerator) / hi.denominator, true)
                if abs(x) <= 20:
                    self.assertLess((hi - lo) / hi, Fraction(1, 10**20))

    def test_exp_enclosure_below_clamp_and_above_max(self):
        lo, hi = caf.exp_enclosure(Fraction(-(10**6)))
        self.assertEqual(lo, 0)
        self.assertGreater(hi, 0)
        self.assertLess(hi, Fraction(1, 10**28))
        with self.assertRaises(caf.CheckFailure):
            caf.exp_enclosure(Fraction(701))

    def test_softmax_enclosure_contains_softmax(self):
        zc = [Fraction(1, 3), Fraction(-2), Fraction(5, 2)]
        zeta = [Fraction(1, 100), Fraction(0), Fraction(1, 7)]
        _shift, elo, ehi = caf.softmax_exp_data(zc, zeta)
        plo, phi = caf.sm_bounds(elo, ehi)
        with mp.workdps(50):
            for delta in ([0, 0, 0], [1, 0, -1], [-1, 0, 1]):
                z = [
                    mpf(a.numerator) / a.denominator + d * mpf(b.numerator) / b.denominator
                    for a, b, d in zip(zc, zeta, delta)
                ]
                top = max(z)
                e = [mp.exp(v - top) for v in z]
                sm = [v / sum(e) for v in e]
                for c in range(3):
                    self.assertLessEqual(mpf(plo[c].numerator) / plo[c].denominator, sm[c])
                    self.assertGreaterEqual(mpf(phi[c].numerator) / phi[c].denominator, sm[c])

    def test_exact_rejects_non_finite_and_non_numbers(self):
        for bad in (float("nan"), float("inf"), -float("inf"), np.float64("nan"), True, "1", None):
            with self.assertRaises(caf.FloatInputError):
                caf.exact(bad)
        self.assertEqual(caf.exact(0.5), Fraction(1, 2))
        self.assertEqual(caf.exact(np.float64(0.25)), Fraction(1, 4))
        self.assertEqual(caf.exact(3), 3)

    def test_float_up_is_upper_bound(self):
        for q in (Fraction(1, 3), Fraction(2, 7), Fraction(10**-30), Fraction(5, 1)):
            self.assertGreaterEqual(Fraction(caf._float_up(q)), q)


class InputValidationTests(unittest.TestCase):
    def setUp(self):
        self.x, self.y = make_problem(1, 6, 2, 3)
        self.k, self.lam = 3, 1.0
        self.phi = newton_fit(self.x, self.y, self.k, self.lam, "zero_sum")

    def call(self, **over):
        args = {"x": self.x, "y": self.y, "k": self.k, "lam": self.lam, "phi_hat": self.phi}
        args.update(over)
        return caf.certify_float(
            args["x"], args["y"], args["k"], args["lam"], args["phi_hat"], "zero_sum"
        )

    def test_nan_and_inf_rejected_everywhere(self):
        bad_x = [list(r) for r in self.x]
        bad_x[2][1] = float("nan")
        with self.assertRaises(caf.FloatInputError):
            self.call(x=bad_x)
        bad_x[2][1] = float("inf")
        with self.assertRaises(caf.FloatInputError):
            self.call(x=bad_x)
        bad_phi = list(self.phi)
        bad_phi[0] = float("nan")
        with self.assertRaises(caf.FloatInputError):
            self.call(phi_hat=bad_phi)
        bad_phi[0] = -float("inf")
        with self.assertRaises(caf.FloatInputError):
            self.call(phi_hat=bad_phi)
        with self.assertRaises(caf.FloatInputError):
            self.call(lam=float("nan"))

    def test_invalid_problems_rejected(self):
        with self.assertRaises(caf.FloatInputError):
            self.call(lam=-1.0)
        with self.assertRaises(caf.FloatInputError):
            self.call(k=1)
        with self.assertRaises(caf.FloatInputError):
            self.call(y=[0, 1, 2, 0, 1, 7])
        with self.assertRaises(caf.FloatInputError):
            self.call(y=[0, 1, 2])
        with self.assertRaises(caf.FloatInputError):
            self.call(phi_hat=self.phi[:-1])
        with self.assertRaises(caf.FloatInputError):
            self.call(x=[[1.0, 2.0], [1.0]] + self.x[2:])
        with self.assertRaises(caf.FloatInputError):
            self.call(x=[])

    def test_nan_in_injected_direction_is_not_certified(self):
        _x, _y = self.x, self.y
        dts = [[float("nan")] * len(self.phi) for _ in self.x]
        res = caf.certify_float(self.x, self.y, self.k, self.lam, self.phi, "zero_sum", _dt=dts)
        self.assertFalse(any(r["certified"] for r in res))


class AgreementTests(SoundnessMixin, unittest.TestCase):
    def test_agrees_with_mpmath_path_k3(self):
        x, y = make_problem(4, 16, 2, 3)
        lam = 1.0
        phi = newton_fit(x, y, 3, lam, "zero_sum")
        res = caf.certify_float(x, y, 3, lam, phi, "zero_sum")
        with mp.workdps(40):
            xm = [[mpf(v) for v in row] for row in x]
            ref = certify(xm, y, 3, "1", phi, "zero_sum", dps=40)
        both = [i for i in range(16) if res[i]["certified"] and ref[i]["certified"]]
        self.assertGreaterEqual(len(both), 8)
        for i in both:
            for a, b in zip(res[i]["alo_logits"], ref[i]["alo_logits"], strict=True):
                self.assertLess(abs(a - b), 1e-9)
            ratio = res[i]["logit_bound"] / ref[i]["logit_bound"]
            self.assertLess(ratio, 50, f"float bound much looser than mpmath bound at {i}")
            self.assertGreater(ratio, 0.02)
        self.assertGreaterEqual(self.assert_sound(x, y, 3, lam, "zero_sum", phi, res, limit=5), 3)

    def test_k2_zero_sum_and_penalised_intercept_none(self):
        for intercept, k, seed in (("zero_sum", 2, 5), ("none", 2, 6), ("none", 3, 8)):
            x, y = make_problem(seed, 14, 3, k)
            if intercept == "none":
                for row in x:
                    row[-1] = 1.0
            lam = 1.0
            phi = newton_fit(x, y, k, lam, intercept)
            res = caf.certify_float(x, y, k, lam, phi, intercept)
            self.assertGreaterEqual(sum(r["certified"] for r in res), 4)
            self.assert_sound(x, y, k, lam, intercept, phi, res, limit=3)

    def test_certified_records_have_consistent_fields(self):
        x, y = make_problem(2, 8, 2, 3)
        phi = newton_fit(x, y, 3, 2.0, "zero_sum")
        for r in caf.certify_float(x, y, 3, 2.0, phi, "zero_sum"):
            if r["certified"]:
                self.assertLess(r["eta"], 1)
                self.assertLess(r["a"], 1)
                self.assertGreater(r["delta"], 0)
                self.assertGreaterEqual(r["logit_bound"], 0)
                self.assertTrue(all(math.isfinite(v) for v in r["alo_logits"]))
                self.assertGreaterEqual(Fraction(r["logit_bound"]), r["logit_bound_exact"])
            else:
                self.assertIsInstance(r["reason"], str)


class SoundnessTests(SoundnessMixin, unittest.TestCase):
    def test_random_problems_never_lie(self):
        configs = [
            (11, 14, 2, 3, 0.5, "zero_sum", None),
            (12, 14, 2, 4, 2.0, "zero_sum", 0),
            (13, 12, 3, 2, 0.3, "zero_sum", 3),
            (14, 14, 3, 3, 0.3, "none", None),
        ]
        total = 0
        for seed, n, p, k, lam, intercept, scaled in configs:
            x, y = make_problem(seed, n, p, k, scale_row=scaled)
            if intercept == "none":
                for row in x:
                    row[-1] = 1.0
            phi = newton_fit(x, y, k, lam, intercept)
            res = caf.certify_float(x, y, k, lam, phi, intercept)
            total += self.assert_sound(x, y, k, lam, intercept, phi, res, limit=3)
        self.assertGreaterEqual(total, 6)

    def test_inexact_fit_is_still_sound(self):
        x, y = make_problem(21, 14, 2, 3)
        phi = newton_fit(x, y, 3, 1.0, "zero_sum")
        rng = np.random.default_rng(0)
        phi = (np.array(phi) + 1e-3 * rng.normal(size=len(phi))).tolist()
        res = caf.certify_float(x, y, 3, 1.0, phi, "zero_sum")
        self.assertGreaterEqual(self.assert_sound(x, y, 3, 1.0, "zero_sum", phi, res, limit=4), 2)

    def test_eta_close_to_one_fails_or_is_sound(self):
        x, y = make_problem(31, 6, 5, 3, scale_row=1)
        x[1] = [v * 50 for v in x[1]]
        lam = 1e-3
        phi = newton_fit(x, y, 3, lam, "zero_sum")
        res = caf.certify_float(x, y, 3, lam, phi, "zero_sum")
        self.assertTrue(any(not r["certified"] for r in res))
        self.assert_sound(x, y, 3, lam, "zero_sum", phi, res, limit=2)

    def test_single_sample_intercept_none(self):
        x, y = [[1.0, 0.5]], [1]
        phi = newton_fit(x, y, 2, 1.0, "none")
        res = caf.certify_float(x, y, 2, 1.0, phi, "none")
        self.assertTrue(res[0]["certified"])
        # leave the only sample out: G = penalty only, minimiser 0, exact logits are 0
        self.assertLessEqual(max(abs(v) for v in res[0]["alo_logits"]), res[0]["logit_bound"])


class AdversarialTests(SoundnessMixin, unittest.TestCase):
    def test_singular_hessian_is_refused(self):
        # p > n, no penalty, no intercept: H is singular at any phi
        x, y = make_problem(3, 3, 6, 3)
        phi = [0.0] * num_params(6, 3, "none")
        res = caf.certify_float(x, y, 3, 0.0, phi, "none")
        self.assertFalse(any(r["certified"] for r in res))
        self.assertTrue(all(isinstance(r["reason"], str) and r["reason"] for r in res))

    def test_nearly_singular_hessian_never_certifies_wrongly(self):
        x, y = make_problem(5, 4, 8, 3)
        lam = 1e-14
        phi = newton_fit(x, y, 3, lam, "zero_sum", iters=15)
        res = caf.certify_float(x, y, 3, lam, phi, "zero_sum")
        self.assert_sound(x, y, 3, lam, "zero_sum", phi, res, limit=2)

    def test_hostile_inverse_factor_cannot_make_a_false_certificate(self):
        x, y = make_problem(7, 7, 3, 3)
        lam = 1.0
        phi = newton_fit(x, y, 3, lam, "zero_sum")
        m = num_params(3, 3, "zero_sum")
        rng = np.random.default_rng(1)
        hostile = {
            "zero": np.zeros((m, m)),
            "identity": np.eye(m),
            "tiny": 1e-3 * np.eye(m),
            "random": rng.normal(size=(m, m)),
            "huge": 1e6 * np.eye(m),
        }
        for name, r in hostile.items():
            res = caf.certify_float(x, y, 3, lam, phi, "zero_sum", _r=r.tolist())
            self.assert_sound(x, y, 3, lam, "zero_sum", phi, res, limit=2)
            if name == "zero":
                self.assertFalse(any(rec["certified"] for rec in res))

    def test_hostile_direction_and_eta_cannot_make_a_false_certificate(self):
        x, y = make_problem(8, 7, 3, 3)
        lam = 0.5
        phi = newton_fit(x, y, 3, lam, "zero_sum")
        m = len(phi)
        rng = np.random.default_rng(2)
        for dts in (
            [[0.0] * m for _ in x],
            [rng.normal(size=m).tolist() for _ in x],
            [[1e3] * m for _ in x],
        ):
            res = caf.certify_float(x, y, 3, lam, phi, "zero_sum", _dt=dts)
            self.assert_sound(x, y, 3, lam, "zero_sum", phi, res, limit=2)
        for eta in (0.0, 0.999999, 5.0, float("nan")):
            res = caf.certify_float(x, y, 3, lam, phi, "zero_sum", _eta=eta)
            self.assert_sound(x, y, 3, lam, "zero_sum", phi, res, limit=2)
            if eta >= 1 or eta != eta:
                self.assertFalse(any(rec["certified"] for rec in res))

    def test_a_wrong_nuisance_value_is_caught_by_the_checks(self):
        # Corrupt the verifier's input R slightly: the checks use R only through exact inequalities,
        # so the result is either uncertified or still sound.
        x, y = make_problem(9, 14, 2, 3)
        lam = 1.0
        phi = newton_fit(x, y, 3, lam, "zero_sum")
        res0 = caf.certify_float(x, y, 3, lam, phi, "zero_sum")
        r_good = caf._FloatSide(caf._Exact(x, y, 3, lam, phi, "zero_sum")).r
        for scale in (1.0, 1.01, 0.9):
            r = (r_good * scale).tolist()
            res = caf.certify_float(x, y, 3, lam, phi, "zero_sum", _r=r)
            self.assert_sound(x, y, 3, lam, "zero_sum", phi, res, limit=2)
        self.assertGreaterEqual(sum(r["certified"] for r in res0), 8)


class MirrorTests(unittest.TestCase):
    def test_eta_margins_match_the_lean_definitions(self):
        x, y = make_problem(17, 5, 2, 3)
        phi = newton_fit(x, y, 3, 1.0, "zero_sum")
        prob = caf._Exact(x, y, 3, 1.0, phi, "zero_sum")
        flt = caf._FloatSide(prob)
        sh = caf._Shared(prob, flt.r)
        i, eta_bar = 2, Fraction(99, 100)
        rb = flt.rb(i, float(eta_bar))
        m = prob.m
        # Lean: Mbc = eta Hc - A' Sc A, Mbr = |eta| Hr + |A|' Sr |A|, margins of Rb Mbc Rb' etc.
        ai = prob.a[i]
        mbc = [[eta_bar * sh.hc[u][w] for w in range(m)] for u in range(m)]
        mbr = [[abs(eta_bar) * sh.hr[u][w] for w in range(m)] for u in range(m)]
        t1 = caf._mm(caf._mm(caf._tr(ai), sh.sc[i]), ai)
        t2 = caf._mm(caf._mm(caf._tr(caf._abs_m(ai)), sh.sr[i]), caf._abs_m(ai))
        for u in range(m):
            for w in range(m):
                mbc[u][w] -= t1[u][w]
                mbr[u][w] += t2[u][w]
        rbq = [[caf.exact(v) for v in row] for row in rb]
        rba = caf._abs_m(rbq)
        zc = caf._mm(caf._mm(rbq, mbc), caf._tr(rbq))
        er = caf._mm(caf._mm(rba, mbr), caf._tr(rba))
        self.assertEqual(caf._dd_margins(zc, er), caf._eta_margins(sh, i, eta_bar, rb))
        # sanity: eta_bar H - A'SA really is positive definite (float cross-check)
        mb = float(eta_bar) * flt.h - flt.a_all[i].T @ flt.ss[i] @ flt.a_all[i]
        self.assertGreater(np.linalg.eigvalsh((mb + mb.T) / 2).min(), 0)

    def test_no_global_mpmath_precision_change(self):
        before = mp.dps
        x, y = make_problem(1, 5, 2, 3)
        phi = newton_fit(x, y, 3, 1.0, "zero_sum")
        caf.certify_float(x, y, 3, 1.0, phi, "zero_sum")
        self.assertEqual(mp.dps, before)


if __name__ == "__main__":
    unittest.main()
