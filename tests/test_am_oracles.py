"""Independent brute-force oracles for addition-multiplication (AM) chains.

Everything here uses plain integers.  The oracles share no code with ``solved.chains`` or
``solved.seven_steps``.  The enumeration results are *finite evidence* for the stated bounds
only; they are not proofs of the unrestricted theorems.
"""

import unittest
from math import isqrt

# First 88 terms (n = 1..88) of OEIS A230697, "Length of shortest addition-multiplication
# chain for n"; an external reference table, recorded 2026-12-06.
OEIS_A230697 = [
    0, 1, 2, 2, 3, 3, 4, 3, 3, 4, 4, 4, 5, 5, 4, 3, 4, 4, 5, 4, 5, 5, 6, 4, 4, 5, 4, 5, 5, 5,
    6, 4, 5, 5, 5, 4, 5, 5, 5, 5, 6, 5, 6, 6, 5, 6, 6, 5, 5, 5, 6, 6, 6, 5, 6, 6, 6, 6, 7, 5,
    6, 6, 6, 4, 5, 5, 6, 5, 6, 6, 7, 5, 6, 6, 5, 6, 6, 6, 7, 5, 4, 5, 5, 5, 6, 6, 6, 6,
]  # fmt: skip


def lam(n):
    """Growth level: 0 for n=1, floor(log2 log2 n)+1 for n>=2 (integer arithmetic only)."""
    return 0 if n == 1 else (n.bit_length() - 1).bit_length()


def min_length(n):
    """Exact shortest AM-chain length by iterative deepening over strictly increasing chains.

    Strictly increasing chains suffice: dropping repeated or smaller values never lengthens a
    chain.  The only pruning is the admissible bound that one write at most squares the
    maximum.
    """

    def reach(row, left):
        last = row[-1]
        if last == n:
            return True
        if left == 0:
            return False
        top = last
        for _ in range(left):
            top = max(top * top, 2 * top)
        if top < n:
            return False
        nxt = set()
        for a in row:
            for b in row:
                for v in (a + b, a * b):
                    if last < v <= n:
                        nxt.add(v)
        return any(reach(row + (v,), left - 1) for v in sorted(nxt, reverse=True))

    depth = 0
    while not reach((1,), depth):
        depth += 1
    return depth


_CACHE = {}


def defect_at_most_one(cap):
    if cap not in _CACHE:
        _CACHE[cap] = _defect_at_most_one(cap)
    return _CACHE[cap]


def _defect_at_most_one(cap):
    """Map n -> minimum defect for every n <= cap whose shortest chain has defect <= 1.

    A prefix of a chain has defect len - lam(last); it never decreases along the chain
    (one write raises lam by at most one), so pruning at defect 2 loses no chain of defect
    at most one.
    """
    best = {1: 0}

    def go(row):
        last = row[-1]
        if len(row) > 1:
            delta = (len(row) - 1) - lam(last)
            if delta > 1:
                return
            if best.get(last, 9) > delta:
                best[last] = delta
        nxt = set()
        for a in row:
            for b in row:
                for v in (a + b, a * b):
                    if last < v <= cap:
                        nxt.add(v)
        for v in nxt:
            go(row + (v,))

    go((1,))
    return best


def published_one_small_step_forms(cap):
    """The six families of Theorem 1.2 of Tarek, Bahig and Anwar (AIMS Math. 2026)."""
    out = set()

    def add(n):
        if 1 < n <= cap:
            out.add(n)

    for a in range(0, 8):
        add(3 ** (2**a))
        add(27 ** (2**a))
        for t in range(0, 8):
            if a >= 1:
                add((2 ** (2**a) + 1) ** (2**t))
            for b in range(0, a):
                add((2 ** (2**a) + 2 ** (2**b)) ** (2**t))
                add((2 ** (2 ** (a + 1)) + 2 ** (2**a + 2**b)) ** (2**t))
        for b in range(0, a):
            add(2 ** (2**a + 2**b))
    return out


class OracleTests(unittest.TestCase):
    def test_min_length_matches_external_table(self):
        for n, expected in enumerate(OEIS_A230697, 1):
            self.assertEqual(min_length(n), expected, n)
            self.assertGreaterEqual(min_length(n), lam(n))

    def test_level_boundaries(self):
        self.assertEqual(lam(1), 0)
        for k in range(1, 7):
            self.assertEqual(lam(2 ** (2 ** (k - 1))), k)
            self.assertEqual(lam(2 ** (2**k) - 1), k)

    def test_zero_defect_is_exactly_the_tower(self):
        towers = {2 ** (2**a) for a in range(0, 5)}
        for n in range(2, 160):
            self.assertEqual(min_length(n) == lam(n), n in towers, n)

    def test_defect_one_set_equals_published_theorem_1_2(self):
        # Finite check of the published "if and only if" up to 2^44 (finite evidence only).
        cap = 2**44
        best = defect_at_most_one(cap)
        one = {n for n, d in best.items() if d == 1 and n > 1}
        self.assertEqual(one, published_one_small_step_forms(cap))
        # And against the brute-force minimum length for small n.
        for n in range(2, 120):
            self.assertEqual(min_length(n) - lam(n) == 1, n in one, n)

    def test_two_binary_digit_form_is_only_a_superset(self):
        # 2^A + 2^B with A a power of two and 0 <= B < A is a *necessary* shape for the
        # even nonsquare members, not a sufficient one: these three have defect >= 2.
        cap = 2**44
        best = defect_at_most_one(cap)
        for n in (2**8 + 2**3, 2**16 + 2**3, 2**16 + 2**5):
            self.assertNotIn(n, best)
        # Every even non-power-of-two nonsquare member has exactly two binary digits set,
        # with the larger exponent a power of two.
        for n, d in best.items():
            if d == 1 and n % 2 == 0 and (n & (n - 1)) and isqrt(n) ** 2 != n:
                low = (n & -n).bit_length() - 1
                high = n.bit_length() - 1
                self.assertEqual(n, (1 << high) + (1 << low))
                self.assertEqual(high & (high - 1), 0)

    def test_seven_nonsquare_bases_defect_split(self):
        # Shortest defect of the twelve seven-nonsquare bases (finite evidence): defect <= 1
        # bases appear in the exhaustive defect-<=1 enumeration; the other eight do not.
        bases = {
            69_984: 2, 84_375: 2, 209_952: 2, 7_346_640_384: 2, 10_460_353_203: 2,
            11_019_960_576: 1, 13_060_694_016: 2, 14_693_280_768: 2, 17_179_869_184: 1,
            18_446_744_073_709_551_616: 0, 28_430_288_029_929_701_376: 2,
            36_893_488_147_419_103_232: 1,
        }  # fmt: skip
        best = defect_at_most_one(2**70)
        for n, d in bases.items():
            self.assertEqual(best.get(n, 2), d, n)
        self.assertEqual(sum(d == 2 for d in bases.values()), 8)


if __name__ == "__main__":
    unittest.main()
