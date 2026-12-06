import unittest
from fractions import Fraction
from itertools import product

from checks.classical import (
    WITNESS_255_ADD_MUL,
    WITNESS_255_SIGNED,
    eventually_periodic_membership,
    exhaustive_minimum,
    exhaustive_reach,
    expanded_lower_bound,
    integer_255_certificate,
    mersenne_chain,
    periodic_density,
    replay,
    schnirelmann_density_eventually_periodic,
    shortest_chain,
)


class ClassicalTests(unittest.TestCase):
    def test_small_periods(self):
        for q in range(1, 9):
            for bits in product((False, True), repeat=q):
                before = periodic_density(bits)
                after = expanded_lower_bound(bits)
                if 0 < before < 1:
                    self.assertGreater(after, before)
                hist = sorted({n for n in range(1, 5 * q + 1) if bits[(n - 1) % q]})
                number_set = {0, *hist}
                enlarged = number_set | {n + 1 for n in number_set}
                direct = [
                    Fraction(len(enlarged.intersection(range(1, n + 1))), n)
                    for n in range(1, 5 * q + 1)
                ]
                mean = Fraction(sum(v or bits[i - 1] for i, v in enumerate(bits)), q)
                self.assertEqual(after, min(*direct, mean))

    def test_finite_constructions(self):
        self.assertEqual(
            [len(shortest_chain(i)) - 1 for i in range(1, 11)],
            [0, 1, 2, 2, 3, 3, 4, 3, 4, 4],
        )
        self.assertEqual(mersenne_chain([1, 2, 3]), [1, 2, 3, 6, 7])
        self.assertEqual(shortest_chain(255, product=True)[-1], 255)
        with self.assertRaises(ValueError):
            mersenne_chain([1, 4])
        with self.assertRaises(ValueError):
            periodic_density([])


# A003313 (OEIS): length of a shortest addition chain for n = 1..100, transcribed from the
# published data line; an independent literature oracle for the search in checks.classical.
A003313 = [
    0, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 5, 4, 5, 5, 6, 5,
    6, 6, 6, 5, 6, 6, 6, 6, 7, 6, 7, 5, 6, 6, 7, 6, 7, 7, 7, 6,
    7, 7, 7, 7, 7, 7, 8, 6, 7, 7, 7, 7, 8, 7, 8, 7, 8, 8, 8, 7,
    8, 8, 8, 6, 7, 7, 8, 7, 8, 8, 9, 7, 8, 8, 8, 8, 8, 8, 9, 7,
    8, 8, 8, 8, 8, 8, 9, 8, 9, 8, 9, 8, 9, 9, 9, 7, 8, 8, 8, 8,
]  # fmt: skip


# A230697 (OEIS): length of a shortest addition-multiplication chain for n = 1..120.
A230697 = [
    0, 1, 2, 2, 3, 3, 4, 3, 3, 4, 4, 4, 5, 5, 4, 3, 4, 4, 5, 4,
    5, 5, 6, 4, 4, 5, 4, 5, 5, 5, 6, 4, 5, 5, 5, 4, 5, 5, 5, 5,
    6, 5, 6, 6, 5, 6, 6, 5, 5, 5, 6, 6, 6, 5, 6, 6, 6, 6, 7, 5,
    6, 6, 6, 4, 5, 5, 6, 5, 6, 6, 7, 5, 6, 6, 5, 6, 6, 6, 7, 5,
    4, 5, 5, 5, 6, 6, 6, 6, 6, 5, 6, 6, 6, 7, 7, 5, 6, 6, 5, 5,
    6, 6, 6, 6, 6, 6, 7, 5, 6, 6, 6, 6, 7, 6, 7, 6, 6, 7, 7, 6,
]  # fmt: skip

# A173419 (OEIS): length of a shortest +,-,* computation from 1 for n = 1..120.
A173419 = [
    0, 1, 2, 2, 3, 3, 4, 3, 3, 4, 4, 4, 5, 4, 4, 3, 4, 4, 5, 4,
    5, 5, 5, 4, 4, 5, 4, 5, 5, 5, 5, 4, 5, 5, 5, 4, 5, 5, 5, 5,
    6, 5, 6, 6, 5, 6, 6, 5, 5, 5, 6, 6, 6, 5, 6, 5, 6, 6, 6, 5,
    6, 5, 5, 4, 5, 5, 6, 5, 6, 6, 6, 5, 6, 6, 5, 6, 6, 5, 5, 5,
    4, 5, 5, 5, 6, 6, 6, 6, 6, 5, 6, 6, 6, 6, 6, 5, 6, 6, 5, 5,
    6, 6, 6, 6, 6, 6, 6, 5, 6, 6, 6, 6, 7, 6, 6, 6, 6, 6, 6, 6,
]  # fmt: skip


def successors(values, subtract):
    """Independent successor generation: every sum, product and (signed) difference of retained values."""
    out = set()
    for a in values:
        for b in values:
            out.add(a + b)
            out.add(a * b)
            if subtract:
                out.add(a - b)
    return out


def layered_minimum(target, subtract, limit):
    """Independent oracle: breadth-first over all reachable value sets, one write per level."""
    level = {frozenset({1})}
    for writes in range(limit + 1):
        if any(target in values for values in level):
            return writes
        nxt = set()
        for values in level:
            for v in successors(values, subtract) - values:
                nxt.add(values | {v})
        level = nxt
    return None


def layered_table(subtract, depth):
    """Least writes for every integer reachable within ``depth`` writes (breadth-first oracle)."""
    best = {1: 0}
    level = {frozenset({1})}
    for writes in range(1, depth + 1):
        nxt = set()
        for values in level:
            for v in successors(values, subtract) - values:
                nxt.add(values | {v})
                best.setdefault(v, writes)
        level = nxt
    return best


class Integer255Tests(unittest.TestCase):
    """Exact finite certificate for 255, with an independent breadth-first oracle."""

    def test_certificate_is_internally_consistent(self):
        cert = integer_255_certificate()
        self.assertEqual(cert["add_mul"]["minimum_writes"], 6)
        self.assertEqual(cert["add_sub_mul"]["minimum_writes"], 5)
        # Published values for n=255: OEIS A230697 (+,*) and A173419 (+,-,*) b-files.
        self.assertEqual(
            (cert["add_mul"]["minimum_writes"], cert["add_sub_mul"]["minimum_writes"]), (6, 5)
        )
        self.assertEqual(sorted(cert["add_mul"]["exhausted_budgets_without_255"]), list("012345"))
        self.assertEqual(
            sorted(cert["add_sub_mul"]["exhausted_budgets_without_255"]), list("01234")
        )

    def test_witnesses_replay(self):
        self.assertEqual(replay(WITNESS_255_ADD_MUL), 255)
        self.assertEqual(replay(WITNESS_255_SIGNED, subtract=True), 255)
        with self.assertRaises(ValueError):
            replay(WITNESS_255_SIGNED)  # subtraction is not an allowed operation here
        with self.assertRaises(ValueError):
            replay([(3, "+", 1, 2)])  # operand 2 not yet retained
        with self.assertRaises(ValueError):
            replay([(3, "+", 1, 1)])  # wrong value

    def test_breadth_first_oracle_agrees_for_255(self):
        # Different search order and data flow: levels of all value sets, no memo of failures.
        self.assertEqual(layered_minimum(255, False, 6), 6)
        self.assertEqual(layered_minimum(255, True, 6), 5)

    def test_both_searches_agree_on_small_targets(self):
        for subtract, depth in ((False, 5), (True, 4)):
            table = layered_table(subtract, depth)
            for n in range(-8, 70):
                self.assertEqual(
                    exhaustive_minimum(n, subtract=subtract, limit=depth),
                    table.get(n),
                    (n, subtract),
                )

    def test_search_matches_prior_unsigned_search_and_literature(self):
        # Without multiplication the same search is the classical addition chain length.
        for n in range(1, 41):
            self.assertEqual(len(shortest_chain(n)) - 1, A003313[n - 1])
        for n in range(1, 101):
            self.assertEqual(len(shortest_chain(n)) - 1, A003313[n - 1], n)
        for n in range(1, 61):
            fast = len(shortest_chain(n, product=True)) - 1
            self.assertEqual(exhaustive_minimum(n, limit=7), fast, n)

    def test_search_matches_oeis_tables_for_small_n(self):
        # Literature oracle: every n<=120 whose OEIS cost is at most 5 is found at exactly that
        # cost, and every other n is not reachable within 5 writes (breadth-first tables).
        for subtract, table, name in ((False, A230697, "A230697"), (True, A173419, "A173419")):
            reach = layered_table(subtract, 5)
            for n in range(1, 121):
                expected = table[n - 1]
                self.assertEqual(reach.get(n), expected if expected <= 5 else None, (name, n))
                self.assertEqual(
                    exhaustive_minimum(n, subtract=subtract, limit=5),
                    expected if expected <= 5 else None,
                    (name, n),
                )

    def test_boundary_budgets_and_validation(self):
        self.assertTrue(exhaustive_reach(1, 0))
        self.assertFalse(exhaustive_reach(2, 0))
        self.assertTrue(exhaustive_reach(0, 1, subtract=True))  # 1 - 1
        self.assertFalse(exhaustive_reach(0, 3))  # 0 is not reachable from 1 without subtraction
        self.assertTrue(exhaustive_reach(-1, 2, subtract=True))  # 0 - 1
        self.assertFalse(exhaustive_reach(255, 5))
        self.assertTrue(exhaustive_reach(255, 6))
        self.assertFalse(exhaustive_reach(255, 4, subtract=True))
        self.assertTrue(exhaustive_reach(255, 5, subtract=True))
        for bad in ((255, -1), (2.0, 3), ("255", 3), (255, 3.0)):
            with self.assertRaises(ValueError):
                exhaustive_reach(*bad)

    def test_signed_neighbours_of_255(self):
        # 256 = 2^8 needs four writes (2,4,16,256); 254 and 257 sit one write from it or from 255.
        self.assertEqual(exhaustive_minimum(256, subtract=True, limit=6), 4)
        self.assertEqual(exhaustive_minimum(255, subtract=True, limit=6), 5)
        self.assertEqual(exhaustive_minimum(254, subtract=True, limit=6), 5)


class EventuallyPeriodicTests(unittest.TestCase):
    def test_exact_density_matches_long_prefix_oracle(self):
        # Oracle: the least ratio over a long prefix and the limit density; the exact routine
        # looks only at the first period after the preperiod.
        for plen in range(4):
            for pre in product((False, True), repeat=plen):
                for q in range(1, 5):
                    for period in product((False, True), repeat=q):
                        for enlarged in (False, True):
                            member = eventually_periodic_membership(pre, period)
                            if enlarged:

                                def inside(n, member=member):
                                    return n == 1 or member(n) or member(n - 1)

                            else:
                                inside = member
                            count, best = 0, Fraction(1)
                            for n in range(1, 120):
                                count += inside(n)
                                best = min(best, Fraction(count, n))
                            exact, limit = schnirelmann_density_eventually_periodic(
                                pre, period, enlarged=enlarged
                            )
                            self.assertEqual(exact, min(best, limit))

    def test_enlargement_strictly_raises_density_for_intermediate_density(self):
        checked = 0
        for plen in range(4):
            for pre in product((False, True), repeat=plen):
                for q in range(1, 6):
                    for period in product((False, True), repeat=q):
                        before, _ = schnirelmann_density_eventually_periodic(pre, period)
                        after, _ = schnirelmann_density_eventually_periodic(
                            pre, period, enlarged=True
                        )
                        self.assertGreaterEqual(after, before)
                        if 0 < before < 1:
                            checked += 1
                            self.assertGreater(after, before, (pre, period))
        self.assertGreater(checked, 400)

    def test_hypotheses_are_needed(self):
        # sigma = 0 (B empty): the enlarged set {1} still has density 0.
        self.assertEqual(schnirelmann_density_eventually_periodic((), (False,))[0], 0)
        self.assertEqual(
            schnirelmann_density_eventually_periodic((), (False,), enlarged=True)[0], 0
        )
        # sigma = 1 (B = all positive integers): no strict increase is possible.
        self.assertEqual(schnirelmann_density_eventually_periodic((), (True,))[0], 1)
        # sigma = 0 although B is nonempty: 1 is missing from B, so the prefix ratio is 0.
        self.assertEqual(schnirelmann_density_eventually_periodic((False,), (True,))[0], 0)
        # The enlargement adds 1 (from 0+1); every n=1 ratio becomes 1.
        self.assertGreater(
            schnirelmann_density_eventually_periodic((False,), (True,), enlarged=True)[0], 0
        )

    def test_invalid_input(self):
        with self.assertRaises(ValueError):
            eventually_periodic_membership((), ())
        with self.assertRaises(ValueError):
            eventually_periodic_membership((1,), (True,))
