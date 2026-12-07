"""Tests for the interaction-aware certified bounds (quadratic MCKP).

Oracle: exhaustive enumeration with exact Fractions. Random instances use fixed seeds.
"""

from __future__ import annotations

import itertools
import random
import unittest
from fractions import Fraction as F

import numpy as np

from solved.bit_allocation import core_solve
from solved.bit_allocation_interactions import (
    Certificate,
    QuadModel,
    best_certified_bound,
    block_opnorm_upper,
    brute_force_model,
    cert_bound,
    certificate_matrix,
    certified_lower_bound,
    certify,
    decoupled_certificate,
    gamma_from_hessian,
    gauge_linear,
    is_psd_exact,
    local_search,
    majorant_baseline,
    max_squared_norm,
    maxcut_model,
    remainder_bound,
    sep_min,
    separable_from_certificate,
    shift_certificate,
    sqrt_up,
    subset_sum_model,
    synthetic_hessian,
    synthetic_instance,
    synthetic_study,
)


def make_instance(kind: str, seed: int, layers: int = 4, opts: int = 3, dim: int = 2):
    return synthetic_instance(kind, seed, layers, opts, dim)


def random_valid_certificate(rng: random.Random, sizes: list[int]):
    """A model and certificate that are consistent by construction: Q = S + E + G_W + diag."""
    n = sum(sizes)
    lay = [i for i, s in enumerate(sizes) for _ in range(s)]
    r = rng.randint(1, n)
    gm = [[F(rng.randint(-3, 3)) for _ in range(n)] for _ in range(r)]
    s = [[sum(gm[t][p] * gm[t][q] for t in range(r)) for q in range(n)] for p in range(n)]
    delta = tuple(F(rng.randint(-5, 5)) for _ in range(n))
    e = {
        (p, q): F(rng.randint(-4, 4)) for p in range(n) for q in range(p + 1, n) if lay[p] == lay[q]
    }
    w = tuple(tuple(F(rng.randint(-3, 3)) for _ in range(n)) for _ in sizes)
    zhat = tuple(F(rng.randint(-2, 2), 2) for _ in range(n))
    q = [row[:] for row in s]
    for (p, c), v in e.items():
        q[p][c] += v
        q[c][p] += v
    for p in range(n):
        for c in range(n):
            q[p][c] += w[lay[p]][c] + w[lay[c]][p]
        q[p][p] += delta[p]
    costs = tuple(tuple(rng.randint(0, 3) for _ in range(sz)) for sz in sizes)
    a = tuple(tuple(F(rng.randint(-6, 6)) for _ in range(sz)) for sz in sizes)
    model = QuadModel(costs, a, tuple(tuple(r_) for r_ in q))
    return model, Certificate(delta, e, w, zhat)


class TestExactPSD(unittest.TestCase):
    def test_against_numpy(self) -> None:
        rng = random.Random(1)
        for _ in range(300):
            n = rng.randint(1, 5)
            a = [[F(rng.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
            s = [[a[i][j] + a[j][i] for j in range(n)] for i in range(n)]
            if rng.random() < 0.5:
                s = [[sum(a[t][i] * a[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
            ev = np.linalg.eigvalsh(np.array([[float(v) for v in r] for r in s]))
            if abs(ev[0]) > 1e-9:
                self.assertEqual(is_psd_exact(s), ev[0] > 0)

    def test_degenerate(self) -> None:
        self.assertTrue(is_psd_exact([[F(0), F(0)], [F(0), F(1)]]))
        self.assertFalse(is_psd_exact([[F(0), F(1)], [F(1), F(0)]]))
        self.assertTrue(is_psd_exact([[F(1), F(1)], [F(1), F(1)]]))
        self.assertFalse(is_psd_exact([[F(1), F(2)], [F(2), F(1)]]))
        self.assertFalse(is_psd_exact([[F(1), F(2)], [F(3), F(5)]]))  # asymmetric


class TestCertificateWeakDuality(unittest.TestCase):
    def test_pointwise_and_optimum(self) -> None:
        """Lemma T12: for every selection x, f(x) >= separable value + const; so LB <= OPT."""
        rng = random.Random(7)
        for _ in range(120):
            sizes = [rng.randint(1, 3) for _ in range(rng.randint(1, 4))]
            model, cert = random_valid_certificate(rng, sizes)
            self.assertTrue(is_psd_exact(certificate_matrix(model, cert)))
            inst, const = separable_from_certificate(model, cert)
            for x in itertools.product(*(range(len(r)) for r in model.costs)):
                sep = sum((inst[i][k][1] for i, k in enumerate(x)), F(0)) + const
                self.assertGreaterEqual(model.value(x), sep)
            budget = rng.randint(model.min_cost(), model.min_cost() + 6)
            lb = certified_lower_bound(model, cert, budget)
            opt = brute_force_model(model, budget)
            self.assertIsNotNone(opt)
            self.assertLessEqual(lb, opt[0])

    def test_gauge_vector(self) -> None:
        rng = random.Random(8)
        model, cert = random_valid_certificate(rng, [2, 2])
        r = gauge_linear(model, cert)
        self.assertEqual(len(r), 4)
        self.assertEqual(r[0], sum(cert.w[i][0] for i in range(2)))

    def test_rejects_non_psd(self) -> None:
        model = QuadModel(((0, 1),), ((F(0), F(0)),), ((F(0), F(0)), (F(0), F(0))))
        bad = Certificate((F(1), F(1)))  # S = -diag(1,1) is negative definite
        with self.assertRaises(ValueError):
            certified_lower_bound(model, bad, 5)
        with self.assertRaises(ValueError):
            certificate_matrix(model, Certificate((F(0), F(0)), {(1, 0): F(1)}))
        with self.assertRaises(ValueError):
            certificate_matrix(model, Certificate((F(0),)))

    def test_model_validation(self) -> None:
        with self.assertRaises(ValueError):
            QuadModel(((1, 2),), ((F(0),),), ((F(0), F(0)), (F(0), F(0))))
        with self.assertRaises(ValueError):
            QuadModel(((1, 2),), ((F(0), F(0)),), ((F(0), F(1)), (F(0), F(0))))
        with self.assertRaises(ValueError):
            QuadModel(((-1,),), ((F(0),),), ((F(0),),))

    def test_infeasible_budget(self) -> None:
        model = QuadModel(((2, 3),), ((F(0), F(0)),), ((F(0), F(0)), (F(0), F(0))))
        self.assertIsNone(certify(model, 1))
        self.assertIsNone(certified_lower_bound(model, Certificate((F(0), F(0))), 1))


class TestSearchedBounds(unittest.TestCase):
    def test_sandwich_all_kinds(self) -> None:
        for kind in ("psd", "chain", "shared", "indef"):
            for seed in range(5):
                model, deltas, h, blocks, sq, budget = make_instance(kind, seed)
                opt = brute_force_model(model, budget)
                res = certify(model, budget, (deltas, h, blocks))
                self.assertIsNotNone(res)
                self.assertLessEqual(res.lower, opt[0])
                self.assertLessEqual(opt[0], res.value)
                self.assertEqual(res.value, model.value(res.selection))
                self.assertLessEqual(model.cost(res.selection), budget)
                self.assertEqual(res.gap, res.value - res.lower)

    def test_without_parameter_space(self) -> None:
        model, *_rest, budget = make_instance("psd", 3)
        opt = brute_force_model(model, budget)
        res = certify(model, budget)
        self.assertLessEqual(res.lower, opt[0])

    def test_decoupled_certificate_valid_when_psd(self) -> None:
        model, *_rest, budget = make_instance("chain", 1)
        cert = decoupled_certificate(model, [F(-(10**6))] * model.n_options)
        self.assertTrue(is_psd_exact(certificate_matrix(model, cert)))
        self.assertLessEqual(cert_bound(model, cert, budget), brute_force_model(model, budget)[0])


class TestMajorantComparison(unittest.TestCase):
    def test_t10_envelope_is_a_certificate(self) -> None:
        """T13 (a): m = -gamma gives exactly min Lw and a PSD matrix, whenever Gamma is valid."""
        for kind in ("psd", "chain", "shared", "indef"):
            for seed in range(4):
                model, deltas, h, blocks, sq, budget = make_instance(kind, seed)
                gam = gamma_from_hessian(h, blocks)
                base = majorant_baseline(model, sq, gam, budget)
                cert = shift_certificate(model, deltas, [-g for g in gam])
                self.assertTrue(is_psd_exact(certificate_matrix(model, cert)))
                self.assertEqual(certified_lower_bound(model, cert, budget), base[3])
                # regret bound of T10 is valid for the model
                opt = brute_force_model(model, budget)[0]
                self.assertLessEqual(base[1] - opt, base[4])

    def test_never_below_envelope_and_strict_gain(self) -> None:
        """T13 (b),(c): the best certificate is >= min Lw; a shift m >= -gamma gains >= the stated sum."""
        checked = 0
        for kind in ("psd", "chain", "shared"):
            for seed in range(4):
                model, deltas, h, blocks, sq, budget = make_instance(kind, seed)
                gam = gamma_from_hessian(h, blocks)
                lw = majorant_baseline(model, sq, gam, budget)[3]
                got = best_certified_bound(
                    model, budget, (deltas, h, blocks), tuple(0 for _ in model.costs), gam
                )
                self.assertGreaterEqual(got[0], lw)
                # a larger admissible shift: halfway between -gamma and the exact-PSD boundary
                m = [-g / 2 for g in gam]
                hm = [row[:] for row in h]
                for i, blk in enumerate(blocks):
                    for a in blk:
                        hm[a][a] -= m[i]
                if is_psd_exact(hm):
                    cert = shift_certificate(model, deltas, m)
                    lb = certified_lower_bound(model, cert, budget)
                    gain = sum(
                        (min((m[i] + gam[i]) * u for u in sq[i]) / 2 for i in range(len(sq))), F(0)
                    )
                    self.assertGreaterEqual(lb - lw, gain)
                    self.assertGreater(gain, 0)
                    checked += 1
        self.assertGreaterEqual(checked, 6)

    def test_interaction_certificate_tighter_on_structured_hessians(self) -> None:
        """Quantified: on every seeded structured instance the certified gap is far below T10's."""
        for kind in ("psd", "chain", "shared"):
            for seed in range(4):
                model, deltas, h, blocks, sq, budget = make_instance(kind, seed)
                gam = gamma_from_hessian(h, blocks)
                base = majorant_baseline(model, sq, gam, budget)
                res = certify(model, budget, (deltas, h, blocks), gamma=gam)
                self.assertLess(res.gap, base[4])

    def test_opnorm_upper(self) -> None:
        rng = random.Random(3)
        for _ in range(100):
            r, c = rng.randint(1, 4), rng.randint(1, 4)
            b = [[F(rng.randint(-4, 4)) for _ in range(c)] for _ in range(r)]
            exact = np.linalg.norm(np.array([[float(v) for v in row] for row in b]), 2)
            self.assertGreaterEqual(float(block_opnorm_upper(b)) + 1e-9, exact)


class TestRemainder(unittest.TestCase):
    def test_sqrt_up(self) -> None:
        for w in (F(0), F(1), F(2), F(1, 3), F(49, 4), F(10**9, 7)):
            s = sqrt_up(w)
            self.assertGreaterEqual(s * s, w)
            self.assertLessEqual(s, F(w).__float__() ** 0.5 + 1 / w.denominator + 1e-9 if w else 0)
        with self.assertRaises(ValueError):
            sqrt_up(F(-1))
        with self.assertRaises(ValueError):
            remainder_bound(F(-1), F(1))

    def test_true_loss_enclosure(self) -> None:
        """Loss = g.t + t^T H t / 2 + (kappa/6) sum t_j^3: Hessian-Lipschitz with M = kappa."""
        for kind in ("psd", "chain", "shared", "indef"):
            for seed in range(3):
                model, deltas, h, blocks, sq, budget = make_instance(kind, seed)
                kappa = F(1, 2) + seed
                n = len(h)

                def true_increase(x, deltas=deltas, model=model, kappa=kappa, n=n) -> F:
                    d = [F(0)] * n
                    for i, k in enumerate(x):
                        for j in range(n):
                            d[j] += deltas[i][k][j]
                    return model.value(x) + kappa / 6 * sum((v**3 for v in d), F(0))

                res = certify(model, budget, (deltas, h, blocks), sq, kappa)
                lo, hi = res.true_interval
                self.assertLessEqual(lo, true_increase(res.selection))
                self.assertLessEqual(true_increase(res.selection), hi)
                best = min(
                    true_increase(x)
                    for x in itertools.product(*(range(len(r)) for r in model.costs))
                    if model.cost(x) <= budget
                )
                self.assertLessEqual(true_increase(res.selection) - best, res.true_regret)
                # every selection: |remainder| <= bound
                for x in itertools.product(*(range(len(r)) for r in model.costs)):
                    w = sum((sq[i][k] for i, k in enumerate(x)), F(0))
                    self.assertLessEqual(
                        abs(true_increase(x) - model.value(x)), remainder_bound(kappa, w)
                    )

    def test_max_squared_norm(self) -> None:
        sq = [[F(1), F(4)], [F(2), F(9)]]
        costs = [[1, 2], [1, 3]]
        self.assertEqual(max_squared_norm(sq, costs, 5), F(13))
        self.assertEqual(max_squared_norm(sq, costs, 3), F(6))
        self.assertIsNone(max_squared_norm(sq, costs, 1))


class TestLocalSearch(unittest.TestCase):
    def test_feasible_local_optimum(self) -> None:
        for seed in range(5):
            model, *_rest, budget = make_instance("indef", seed)
            start = core_solve(
                [
                    [(c, a) for c, a in zip(cr, ar, strict=True)]
                    for cr, ar in zip(model.costs, model.a, strict=True)
                ],
                budget,
            ).selection
            x, v = local_search(model, budget, start)
            self.assertLessEqual(model.cost(x), budget)
            self.assertEqual(v, model.value(x))
            self.assertLessEqual(v, model.value(start))
            self.assertGreaterEqual(v, brute_force_model(model, budget)[0])
        with self.assertRaises(ValueError):
            local_search(model, 0, (0,) * len(model.costs))


class TestHardnessConstructions(unittest.TestCase):
    def test_subset_sum(self) -> None:
        rng = random.Random(5)
        for _ in range(60):
            w = [rng.randint(1, 9) for _ in range(rng.randint(1, 6))]
            t = rng.randint(1, sum(w))
            model, thr = subset_sum_model(w, t)
            opt = brute_force_model(model, 0)[0]
            exists = any(
                sum(wi for wi, b in zip(w, bits, strict=True) if b) == t
                for bits in itertools.product((0, 1), repeat=len(w))
            )
            self.assertEqual(opt == thr, exists)
            self.assertGreaterEqual(opt, thr)

    def test_maxcut(self) -> None:
        rng = random.Random(6)
        for _ in range(40):
            n = rng.randint(2, 6)
            edges = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < 0.5]
            model = maxcut_model(n, edges)
            cut = max(
                sum(1 for u, v in edges if bits[u] != bits[v])
                for bits in itertools.product((0, 1), repeat=n)
            )
            self.assertEqual(brute_force_model(model, 0)[0], -cut)


class TestStudy(unittest.TestCase):
    def test_documented_medians(self) -> None:
        """The medians quoted in PROOF.md section 7 (12 seeds, 5 layers, 3 options, dim 2)."""
        expected = {
            "psd": (534.7, 21305.8),
            "chain": (32.4, 1959.6),
            "shared": (32.3, 27573.2),
            "indef": (205.3, 5034.0),
        }
        for kind, (gap, t10) in expected.items():
            got = synthetic_study(kind, range(12))
            self.assertAlmostEqual(got["gap"], gap, delta=0.06)
            self.assertAlmostEqual(got["t10_regret_bound"], t10, delta=0.06)
            self.assertLess(got["gap"], got["t10_regret_bound"] / 10)


class TestSyntheticStructure(unittest.TestCase):
    def test_kinds(self) -> None:
        blocks = [[0, 1], [2, 3], [4, 5]]
        for kind in ("psd", "chain", "shared"):
            h = [[F(v) for v in r] for r in synthetic_hessian(kind, blocks, random.Random(2))]
            self.assertTrue(is_psd_exact(h), kind)
        chain = synthetic_hessian("chain", blocks, random.Random(2))
        self.assertEqual(chain[0][4], 0)  # no coupling between non-adjacent layers
        with self.assertRaises(ValueError):
            synthetic_hessian("nope", blocks, random.Random(0))

    def test_sep_min_handles_infeasible(self) -> None:
        self.assertIsNone(sep_min(core_solve([[(5, F(1))]], 1)))


if __name__ == "__main__":
    unittest.main()
