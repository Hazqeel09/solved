"""Independent eigenvalue oracle for integral circulant graph energies.

The energies are computed from the actual adjacency spectrum (solved/icg_spectrum.py, interval
arithmetic) and compared with the Ramanujan-sum formula (solved.icg_energy.direct_energy), the
k-prime formula of solved.lean_icg, and the closed forms proved in Lean for 2p^2q and 2p^3q.
"""

import random
import unittest
from itertools import combinations
from math import gcd

from solved import icg_spectrum as sp
from solved import lean_icg as li
from solved.icg_energy import direct_energy


def proper_divisors(n):
    return [d for d in range(1, n) if n % d == 0]


def subsets(items):
    for r in range(len(items) + 1):
        yield from combinations(items, r)


def factor(n):
    out, m, f = {}, n, 2
    while m > 1:
        while m % f == 0:
            out[f] = out.get(f, 0) + 1
            m //= f
        f += 1
    return out


def class_energies(n):
    """Energies of all S via the per-gcd-class eigenvalue (checked against every k first).

    Returns (divisors, {frozenset(S): energy}); the eigenvalue at k is read at gcd(k, n), after the
    function asserts that the computed table is constant on gcd classes.
    """
    cells = sp.cell_eigenvalues(n)
    for d, row in cells.items():
        for k in range(n):
            if row[k] != row[gcd(k, n) % n]:
                raise AssertionError(f"eigenvalue at k={k} differs from its gcd class (n={n})")
    weights = {}
    for k in range(n):
        weights[gcd(k, n)] = weights.get(gcd(k, n), 0) + 1
    classes = [e for e in weights]
    divs = proper_divisors(n)
    out = {}
    for s in subsets(divs):
        out[frozenset(s)] = sum(weights[e] * abs(sum(cells[d][e % n] for d in s)) for e in classes)
    return divs, out


class SpectrumTests(unittest.TestCase):
    def test_known_graphs(self):
        # S = {1} on prime n is K_n: spectrum {n-1, -1 x (n-1)}, energy 2(n-1).
        for p in (2, 3, 5, 7, 11):
            self.assertEqual(sp.spectrum(p, {1})[0], p - 1)
            self.assertEqual(sp.energy(p, {1}), 2 * (p - 1))
        # n = 4, S = {1}: the 4-cycle, spectrum 2, 0, -2, 0.
        self.assertEqual(sorted(sp.spectrum(4, {1})), [-2, 0, 0, 2])
        self.assertEqual(sp.energy(4, {1}), 4)
        # n = 6, S = {1}: the 6-cycle, spectrum 2, 1, -1, -2, -1, 1.
        self.assertEqual(sorted(sp.spectrum(6, {1})), [-2, -1, -1, 1, 1, 2])
        # Empty edge set: no edges, energy 0.
        self.assertEqual(sp.energy(12, set()), 0)

    def test_matches_ramanujan_formula_exhaustively(self):
        for n in (2, 3, 4, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30):
            cells = sp.cell_eigenvalues(n)
            for s in subsets(proper_divisors(n)):
                self.assertEqual(sp.energy(n, s, cells), direct_energy(n, list(s)) if s else 0)

    def test_matches_k_prime_formula_random(self):
        rng = random.Random(20261206)
        for n in (36, 45, 60, 84, 90, 105):
            fac = factor(n)
            primes, exps = list(fac), list(fac.values())
            divs = proper_divisors(n)
            cells = sp.cell_eigenvalues(n)
            for _ in range(40):
                s = {d for d in divs if rng.random() < 0.4}
                self.assertEqual(sp.energy(n, s, cells), li.multi_energy(primes, exps, s))

    def test_validation(self):
        for bad_n in (0, 1, -5, 2.0, True):
            with self.assertRaises(ValueError):
                sp.energy(bad_n, {1})
        for bad_s in ({6}, {5}, {0}, {-1}, {2.0}, {1, 24}):
            with self.assertRaises(ValueError):
                sp.energy(6, bad_s)

    def test_spectrum_has_trace_identities(self):
        n = 60
        cells = sp.cell_eigenvalues(n)
        rng = random.Random(7)
        for _ in range(20):
            s = {d for d in proper_divisors(n) if rng.random() < 0.5}
            lam = sp.spectrum(n, s, cells)
            self.assertEqual(sum(lam), 0)
            self.assertEqual(
                sum(v * v for v in lam), n * sum(1 for j in range(n) if gcd(j, n) in s)
            )


def e_a_2p2q(p, q):
    return -8 + 12 * q + 16 * p - 24 * p * q - 10 * p**2 + 16 * p**2 * q


def e_b_2p2q(p, q):
    return 8 - 6 * q + 16 * p - 12 * p * q - 20 * p**2 + 16 * p**2 * q


class SignRuleOracleTests(unittest.TestCase):
    """The candidate energies and the winner of 2p^2q (q < p) from the spectrum, over all 2047 sets."""

    def test_2p2q_argmax_by_spectrum(self):
        for p, q in ((5, 3), (7, 3), (7, 5)):
            n = 2 * p * p * q
            _, energies = class_energies(n)
            a = frozenset({1, 2, p**2, 2 * p**2, q, 2 * p * q, p**2 * q})
            b = frozenset({1, p, 2 * p, 2 * p**2, 2 * q, p**2 * q})
            self.assertEqual(energies[a], e_a_2p2q(p, q))
            self.assertEqual(energies[b], e_b_2p2q(p, q))
            self.assertEqual(energies[a] - energies[b], 2 * (5 * p**2 - 6 * p * q + 9 * q - 8))
            best = max(energies.values())
            winners = [s for s, v in energies.items() if v == best]
            disc = 5 * p**2 - 6 * p * q + 9 * q - 8
            self.assertNotEqual(disc, 0)
            self.assertEqual(winners, [a if disc > 0 else b])

    def test_2p3q_candidates_by_spectrum(self):
        p, q = 5, 3
        n = 2 * p**3 * q
        _, energies = class_energies(n)
        a1 = frozenset({1, 2 * p, p**2, 2 * p**3, q, 2 * q, p**2 * q, 2 * p**2 * q})
        a2 = frozenset({1, 2, p**2, 2 * p**2, 2 * q, p * q, 2 * p**2 * q, p**3 * q})
        a3 = frozenset({2, p, 2 * p**2, p**3, q, 2 * q, p**2 * q, 2 * p**2 * q})
        b = frozenset({1, 2, p, 2 * p**3, 2 * p * q, p**2 * q, 2 * p**2 * q, p**3 * q})
        e1 = (
            8 - 12 * q - 16 * p + 24 * p * q + 24 * p**2 - 36 * p**2 * q - 14 * p**3 + 22 * p**3 * q
        )
        e2 = (
            -8 + 6 * q + 16 * p - 12 * p * q + 24 * p**2 - 18 * p**2 * q - 28 * p**3 + 22 * p**3 * q
        )
        for s in (a1, a2, a3):
            self.assertEqual(energies[s], e1)
        self.assertEqual(energies[b], e2)
        self.assertEqual(e1 - e2, 2 * (7 * p**3 - 9 * p**2 * q + 18 * p * q - 16 * p - 9 * q + 8))
        best = max(energies.values())
        self.assertEqual(best, max(e1, e2))
        self.assertEqual({s for s, v in energies.items() if v == best}, {a1, a2, a3})

    def test_2pq_maximisers_by_spectrum(self):
        # 2pq for 3 <= q < p: maximal energy 10pq - 6p - 12q + 8, three maximisers.
        for p, q in ((5, 3), (7, 3), (7, 5)):
            _, energies = class_energies(2 * p * q)
            best = max(energies.values())
            self.assertEqual(best, 10 * p * q - 6 * p - 12 * q + 8)
            self.assertEqual(
                {s for s, v in energies.items() if v == best},
                {
                    frozenset({1, 2 * p, q, 2 * q}),
                    frozenset({1, 2, 2 * q, p * q}),
                    frozenset({2, p, q, 2 * q}),
                },
            )

    def test_published_squarefree_maxima(self):
        """Sander-Sander, arXiv:1109.3616, section 1: E_max(105) = 520 and E_max(210) = 1414."""
        for n, value, winner in (
            (105, 520, {1, 15, 21, 35}),
            (210, 1414, {1, 2, 3, 30, 35, 42, 70, 105}),
        ):
            _, energies = class_energies(n)
            best = max(energies.values())
            self.assertEqual(best, value)
            self.assertEqual([s for s, v in energies.items() if v == best], [frozenset(winner)])

    def test_p2q3_maximiser_by_spectrum(self):
        """Roldan's D* = {p^a q^b : a + b even} is the unique maximiser of ICG(p^2 q^3) (small pairs)."""
        for p, q in ((5, 3), (3, 5)):
            n = p**2 * q**3
            _, energies = class_energies(n)
            star = frozenset(
                p**a * q**b
                for a in range(3)
                for b in range(4)
                if (a + b) % 2 == 0 and (a, b) != (2, 3)
            )
            self.assertEqual(star, frozenset({1, p**2, p * q, q**2, p**2 * q**2, p * q**3}))
            best = max(energies.values())
            self.assertEqual([s for s, v in energies.items() if v == best], [star])
            # D* is not a Cartesian product of its projections (not multiplicative).
            cells = {(0, 0), (2, 0), (1, 1), (0, 2), (2, 2), (1, 3)}
            self.assertNotEqual(len(cells), len({a for a, _ in cells}) * len({b for _, b in cells}))

    def test_2pb_maximal_energy_by_spectrum(self):
        """E_max(2 p^b) = 2 sum_j eps_j (b + 1 - j) p^(b-j), eps = (1, -1, -1, 1) repeating."""
        eps = (1, -1, -1, 1)
        for p, b in ((3, 1), (3, 2), (5, 2), (3, 3), (7, 2)):
            n = 2 * p**b
            _, energies = class_energies(n)
            formula = 2 * sum(eps[j % 4] * (b + 1 - j) * p ** (b - j) for j in range(b + 1))
            self.assertEqual(max(energies.values()), formula)

    def test_python_only_rows_by_spectrum(self):
        """Registered Python-only rows (3^a p^b and 3*5*7*p) against the actual spectrum."""
        import json

        from scripts.check_catalogue import ROOT

        records = json.loads((ROOT / "checks" / "expected" / "icg-families.json").read_text())
        by_order = {tuple(map(tuple, r["order"])): r["result"] for r in records}
        for a, b, p in ((2, 2, 5), (3, 1, 5)):
            expected = {
                frozenset(3**x * p**y for x, y in cells)
                for cells in by_order[((3, a), ("p", b))]["maximisers"]
            }
            _, energies = class_energies(3**a * p**b)
            best = max(energies.values())
            self.assertEqual({s for s, v in energies.items() if v == best}, expected)
        # 3*5*7*11: even-Omega and odd-Omega sets (Omega = number of prime factors with multiplicity).
        n = 3 * 5 * 7 * 11
        _, energies = class_energies(n)
        best = max(energies.values())
        omega = lambda d: sum(1 for r in (3, 5, 7, 11) if d % r == 0)  # noqa: E731
        even = frozenset(d for d in proper_divisors(n) if omega(d) % 2 == 0)
        odd = frozenset(d for d in proper_divisors(n) if omega(d) % 2 == 1)
        self.assertEqual({s for s, v in energies.items() if v == best}, {even, odd})


class MultiplicativeSetTests(unittest.TestCase):
    """Which registered maximisers are multiplicative (product) divisor sets?

    A divisor set of n = prod r_i^a_i is called multiplicative here if, in exponent coordinates, it
    equals the Cartesian product of its coordinate projections, so that d is in it iff each prime-power
    part of d is in the corresponding set. This is the definition of Le and Sander (2012) as reported in
    X. Liu, S. Zhou, arXiv:1809.09829, eq. (4.2) and Section 6.2 (the papers were not read directly). The test covers every maximiser and candidate in
    checks/expected/icg-families.json (103 sets, 49 orders).
    """

    def test_only_two_registered_sets_are_products(self):
        import json
        from itertools import product

        from scripts.check_catalogue import ROOT

        records = json.loads((ROOT / "checks" / "expected" / "icg-families.json").read_text())

        def is_product(cells):
            projections = [sorted({c[i] for c in cells}) for i in range(len(next(iter(cells))))]
            return cells == set(product(*projections))

        total, products = 0, []
        for rec in records:
            exps = [e for _, e in rec["order"]]
            res = rec["result"]
            if res["kind"] == "one-symbolic":
                found = res["maximisers"]
            else:
                found = []
                for key in ("p<q", "p>q"):
                    found += res[key].get("maximisers") or res[key]["candidates"]
            for cells in found:
                total += 1
                cells = {tuple(c) for c in cells}
                # n itself is never a proper divisor; adjoining it gives a graph with loops.
                if is_product(cells):
                    products.append((tuple(map(tuple, rec["order"])), "proper"))
                if is_product(cells | {tuple(exps)}):
                    products.append((tuple(map(tuple, rec["order"])), "with n adjoined"))
        self.assertEqual(total, 103)
        # n = 3p: the unitary set {1}; n = 2p: {1, 2, p} becomes the full divisor lattice with n.
        self.assertEqual(
            sorted(products),
            [(((2, 1), ("p", 1)), "with n adjoined"), (((3, 1), ("p", 1)), "proper")],
        )


if __name__ == "__main__":
    unittest.main()
