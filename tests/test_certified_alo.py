import json
import unittest
from pathlib import Path

from mpmath import iv, mp, mpf

from checks.certified_alo import INSTANCES, make_data
from solved.certified_alo import (
    CertificationError,
    _float_up,
    _inverse,
    _positive_definite,
    build_design,
    certify,
    exact_loo_logits,
    fit_map,
    zero_sum_basis,
)
from solved.mpmath_scope import iv_workdps

EXPECTED = Path(__file__).resolve().parent.parent / "checks" / "expected" / "certified-alo.json"
SMALL = {"name": "t", "n": 7, "p": 2, "k": 3, "lam": "1", "intercept": "zero_sum", "seed": 21}


def newton_alo_oracle(x, y, k, lam, intercept, phi, i):
    """One explicit Newton step on the leave-i-out objective in mpmath: an independent ALO."""
    from solved.certified_alo import _mp_grad_hess, penalty_diagonal

    designs = [build_design(row, k, intercept) for row in x]
    diag = penalty_diagonal(len(x[0]), k, mpf(lam), intercept)
    idx = [j for j in range(len(x)) if j != i]
    grad, hess = _mp_grad_hess(designs, y, diag, phi, idx, k)
    step = mp.lu_solve(hess, mp.matrix([-v for v in grad]))
    new = [phi[a] + step[a] for a in range(len(phi))]
    return [sum(designs[i][c][a] * new[a] for a in range(len(new))) for c in range(k)]


class CertifiedAloTests(unittest.TestCase):
    def test_zero_sum_basis(self):
        for k in range(2, 7):
            basis = zero_sum_basis(k)
            for t in range(k - 1):
                self.assertEqual(sum(basis[r][t] for r in range(k)), 0)

    def test_alo_matches_explicit_newton_step_and_bounds_hold(self):
        x, y = make_data(SMALL)
        with mp.workdps(40):
            phi, ok = fit_map(x, y, 3, "1", "zero_sum", tol=mpf(10) ** -30)
            self.assertTrue(ok)
            results = certify(x, y, 3, "1", [float(v) for v in phi], "zero_sum", dps=40)
            certified = [r for r in results if r["certified"]]
            self.assertGreaterEqual(len(certified), 3)
            for r in certified:
                i = r["i"]
                newton = newton_alo_oracle(x, y, 3, "1", "zero_sum", phi, i)
                for c in range(3):
                    self.assertLess(abs(newton[c] - mpf(r["alo_logits"][c])), mpf("1e-12"))
                z, loss, ok_loo = exact_loo_logits(
                    x, y, 3, "1", "zero_sum", i, phi0=phi, tol=mpf(10) ** -30
                )
                self.assertTrue(ok_loo)
                err = mp.sqrt(sum((z[c] - mpf(r["alo_logits"][c])) ** 2 for c in range(3)))
                err2 = mp.sqrt(sum((z[c] - mpf(r["alo2_logits"][c])) ** 2 for c in range(3)))
                self.assertLessEqual(err, r["logit_bound"])
                self.assertLessEqual(err2, r["logit_bound2"])
                self.assertLessEqual(abs(loss - mpf(r["alo_loss"])), r["loss_bound"])
                self.assertLessEqual(abs(loss - mpf(r["alo2_loss"])), r["loss_bound2"])
                # a-posteriori sharpness: error >= ||c|| - r2 is not exposed, but ALO-2 beats ALO-1
                self.assertLessEqual(err2, err + mpf("1e-9"))

    def test_inexact_fit_is_covered(self):
        x, y = make_data(SMALL)
        with mp.workdps(40):
            phi, _ = fit_map(x, y, 3, "1", "zero_sum", tol=mpf(10) ** -30)
            shaken = [float(v) + 1e-3 * ((-1) ** a) for a, v in enumerate(phi)]
            results = certify(x, y, 3, "1", shaken, "zero_sum", dps=40)
            self.assertTrue(any(r["certified"] for r in results))
            for r in results:
                if not r["certified"]:
                    continue
                z, loss, _ = exact_loo_logits(
                    x, y, 3, "1", "zero_sum", r["i"], phi0=phi, tol=mpf(10) ** -30
                )
                err = mp.sqrt(sum((z[c] - mpf(r["alo_logits"][c])) ** 2 for c in range(3)))
                self.assertLessEqual(err, r["logit_bound"])
                self.assertLessEqual(abs(loss - mpf(r["alo_loss"])), r["loss_bound"])

    def test_singleton_class_never_certified_with_false_bound(self):
        # Class 2 occurs once (sample 0), unpenalised intercept: the leave-0-out problem has no
        # minimiser, so a certificate for sample 0 must be refused.
        x = [[mpf(v)] for v in (1, -1, 2, -2, mpf(1) / 2, -mpf(1) / 3)]
        y = [2, 0, 1, 0, 1, 0]
        with mp.workdps(40):
            phi, ok = fit_map(x, y, 3, "0.1", "zero_sum", tol=mpf(10) ** -30)
            self.assertTrue(ok)
            results = certify(x, y, 3, "0.1", [float(v) for v in phi], "zero_sum", dps=40)
        self.assertFalse(results[0]["certified"])

    def test_singular_hessian_is_refused(self):
        x = [[mpf(1), mpf(2)], [mpf(2), mpf(1)], [mpf(-1), mpf(1)]]
        y = [0, 1, 0]
        results = certify(x, y, 2, "0", [0.0] * 4, "none", dps=30)
        self.assertFalse(any(r["certified"] for r in results))

    def test_interval_helpers(self):
        scope = iv_workdps(30)
        scope.__enter__()
        self.addCleanup(scope.__exit__, None, None, None)
        a = [[iv.mpf(2), iv.mpf(1)], [iv.mpf(1), iv.mpf(3)]]
        self.assertTrue(_positive_definite(a))
        self.assertFalse(_positive_definite([[iv.mpf(1), iv.mpf(2)], [iv.mpf(2), iv.mpf(1)]]))
        inv = _inverse(a)
        exact = iv.mpf(3) / 5
        self.assertTrue(inv[0][0].a <= exact.a and exact.b <= inv[0][0].b)
        with self.assertRaises(CertificationError):
            _inverse([[iv.mpf(1), iv.mpf(1)], [iv.mpf(1), iv.mpf(1)]])
        self.assertGreaterEqual(mpf(_float_up(iv.mpf(1) / 3)), mpf(1) / 3)

    def test_stored_certificate_matches_instances(self):
        expected = json.loads(EXPECTED.read_text())
        self.assertEqual([e["name"] for e in expected], [s["name"] for s in INSTANCES])
        for entry in expected:
            self.assertEqual(entry["violations"], 0)


if __name__ == "__main__":
    unittest.main()
