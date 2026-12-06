import itertools
import random
import unittest

from solved.registers import minimum_registers


def possible(seeds, rules, keep, slots):
    if slots < len(seeds):
        return False
    states = {(tuple(seeds) + (None,) * (slots - len(seeds)), frozenset())}
    for _ in rules:
        next_states = set()
        for cells, done in states:
            for out, (a, b) in rules.items():
                if out in done or a not in cells or b not in cells:
                    continue
                for i in range(slots):
                    next_states.add((cells[:i] + (out,) + cells[i + 1 :], done | {out}))
        states = next_states
    return any(set(keep) <= set(cells) for cells, _ in states)


class PebblingTests(unittest.TestCase):
    def test_read_then_overwrite_and_visit_only(self):
        self.assertEqual(minimum_registers((2, 3), {5: (2, 3), 6: (2, 3)}), 3)
        self.assertEqual(minimum_registers((2,), {4: (2, 2), 16: (4, 4)}), 1)
        self.assertEqual(minimum_registers((2,), {4: (2, 2), 16: (4, 4)}, (2, 4, 16)), 3)
        with self.assertRaises(ValueError):
            minimum_registers((1,), {2: (1, 3), 3: (1, 2)})
        with self.assertRaises(ValueError):
            minimum_registers((1,), {2: (1, 7)})
        self.assertEqual(minimum_registers((), {}), 0)

    def test_every_three_node_dag_on_two_inputs(self):
        for ab, cd, ef in itertools.product(
            *(list(itertools.combinations_with_replacement(range(n), 2)) for n in (2, 3, 4))
        ):
            rules = {2: ab, 3: cd, 4: ef}
            for keep in ((), (0,), (2, 4)):
                r = minimum_registers((0, 1), rules, keep)
                self.assertTrue(possible((0, 1), rules, keep, r))
                self.assertFalse(possible((0, 1), rules, keep, r - 1))


def random_dag(rng, seeds, count):
    """Rules with operands drawn from earlier labels, repeated operands allowed."""
    labels = list(range(seeds))
    rules = {}
    for _ in range(count):
        new = len(labels)
        rules[new] = (rng.choice(labels), rng.choice(labels))
        labels.append(new)
    return rules, labels


class RegisterOracleTests(unittest.TestCase):
    """Compare the ideal DP with the slot-by-slot machine simulation `possible`."""

    def assert_exact(self, seeds, rules, keep):
        r = minimum_registers(seeds, rules, keep)
        self.assertTrue(possible(seeds, rules, keep, r), (seeds, rules, keep, r))
        if r > 0:
            self.assertFalse(possible(seeds, rules, keep, r - 1), (seeds, rules, keep, r))
        return r

    def test_randomized_dags_against_machine_simulation(self):
        rng = random.Random(20261206)
        for _ in range(250):
            n_seeds = rng.randint(1, 3)
            rules, labels = random_dag(rng, n_seeds, rng.randint(1, 5))
            seeds = tuple(range(n_seeds))
            keep = tuple(v for v in labels if rng.random() < 0.3)
            self.assert_exact(seeds, rules, keep)

    def test_every_four_node_dag_on_two_inputs_without_pins(self):
        count = 0
        for pairs in itertools.product(
            *(list(itertools.combinations_with_replacement(range(n), 2)) for n in (2, 3, 4, 5))
        ):
            rules = dict(zip((2, 3, 4, 5), pairs))
            self.assert_exact((0, 1), rules, ())
            count += 1
        self.assertEqual(count, 3 * 6 * 10 * 15)

    def test_reordering_matters_and_pins_cost_registers(self):
        # A chain of squares keeps one live value; pinning every value forces all of them to stay.
        chain = {1: (0, 0), 2: (1, 1), 3: (2, 2)}
        self.assertEqual(self.assert_exact((0,), chain, ()), 1)
        self.assertEqual(self.assert_exact((0,), chain, (0, 1, 2, 3)), 4)
        # Two independent consumers of a seed pair: computing both sums first costs three slots.
        fan = {2: (0, 1), 3: (0, 1), 4: (2, 3)}
        self.assertEqual(self.assert_exact((0, 1), fan, ()), 3)

    def test_unused_seeds_still_occupy_initial_slots(self):
        self.assertEqual(minimum_registers((0, 1, 2), {3: (0, 0)}), 3)
        self.assertEqual(minimum_registers((0, 1, 2), {}), 3)
        self.assertEqual(minimum_registers((0,), {1: (0, 0)}, (1,)), 1)

    def test_recomputation_model_is_strictly_stronger(self):
        # Seeds 2 and 3 with targets 5=2+3 and 6=2*3: one-shot needs 3 registers, but the
        # program 5 -> overwrite 2; 2 = 5 - 3 -> overwrite 5; 6 = 2*3 visits both targets
        # with two registers when subtraction and recomputation are permitted.
        self.assertEqual(minimum_registers((2, 3), {5: (2, 3), 6: (2, 3)}), 3)
        regs = [2, 3]
        regs[0] = regs[0] + regs[1]
        self.assertEqual(regs, [5, 3])
        regs[0] = regs[0] - regs[1]
        self.assertEqual(regs, [2, 3])
        self.assertEqual(regs[0] * regs[1], 6)

    def test_input_validation(self):
        with self.assertRaises(ValueError):
            minimum_registers((1, 1), {})
        with self.assertRaises(ValueError):
            minimum_registers((1,), {1: (1, 1)})
        with self.assertRaises(ValueError):
            minimum_registers((1,), {2: (1, 1)}, (9,))
        with self.assertRaises(ValueError):
            minimum_registers((1,), {2: (1, 1, 1)})
