import itertools
import json
import random
import unittest
from pathlib import Path

from solved.dag_pebbling import (
    family_signatures,
    is_visit_tight,
    max_boundary_complexity,
    pebbling_number,
    pebbling_schedule,
    replay_schedule,
    top_boundary_complexity,
    validate_dag,
)

GAP_N = 7
GAP_EDGES = [
    (0, 3),
    (0, 4),
    (1, 3),
    (1, 4),
    (1, 6),
    (2, 5),
    (2, 6),
    (3, 2),
    (3, 6),
    (4, 2),
    (4, 5),
    (6, 5),
]
CERTIFICATE = Path(__file__).resolve().parents[1] / "checks" / "expected" / "dag-visit-gap.json"


def labelled_dags(n):
    """Every DAG with edges i < j, which covers all DAGs on n vertices up to isomorphism."""
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield [pairs[i] for i in range(len(pairs)) if mask >> i & 1]


def max_out_degree(n, edges):
    return max(sum(1 for u, _ in edges if u == v) for v in range(n))


def oracle_pebbling(n, edges, sliding):
    """Independent oracle: iterative-deepening set-of-configurations search written from the
    game rules, tracking (pebbles on the graph as a frozenset, vertices ever pebbled)."""
    preds = {v: frozenset(u for u, w in edges if w == v) for v in range(n)}
    for k in range(1, n + 1):
        frontier = {(frozenset(), frozenset())}
        seen = set(frontier)
        while frontier:
            new = set()
            for held, ever in frontier:
                if len(ever) == n:
                    return k
                for v in range(n):
                    if v in held:
                        new.add((held - {v}, ever))
                    elif preds[v] <= held:
                        if len(held) < k:
                            new.add((held | {v}, ever | {v}))
                        if sliding:
                            for u in preds[v]:
                                new.add(((held - {u}) | {v}, ever | {v}))
            frontier = new - seen
            seen |= frontier
    raise AssertionError("no schedule")


def oracle_max_b(n, edges):
    """Independent oracle straight from Definitions 1-4: enumerate every rule as a choice of a
    non-empty family of subsets of the reverse-DAG predecessors of each vertex, every visit
    (permutation) and the boundary of every prefix. Feasible for n <= 3."""
    reverse_pre = {v: [u for u, w in edges if u == v for u in [w]] for v in range(n)}
    choices = []
    for v in range(n):
        subsets = [
            frozenset(c)
            for r in range(len(reverse_pre[v]) + 1)
            for c in itertools.combinations(reverse_pre[v], r)
        ]
        families = [
            [s for i, s in enumerate(subsets) if m >> i & 1] for m in range(1, 1 << len(subsets))
        ]
        choices.append(families)
    best = -1
    for rule in itertools.product(*choices):
        value = None
        for order in itertools.permutations(range(n)):
            ok = all(any(q <= set(order[:i]) for q in rule[v]) for i, v in enumerate(order))
            if not ok:
                continue
            peak = 0
            for i in range(1, n + 1):
                visited = set(order[:i])
                boundary = sum(
                    1
                    for v in range(n)
                    if v not in visited and any(q and q <= visited for q in rule[v])
                )
                peak = max(peak, boundary)
            value = peak if value is None else min(value, peak)
        assert value is not None
        best = max(best, value)
    return best


def strahler(parent, root):
    kids = [v for v, p in parent.items() if p == root]
    if not kids:
        return 1
    labels = sorted((strahler(parent, k) for k in kids), reverse=True)
    if len(labels) >= 2 and labels[0] == labels[1]:
        return labels[0] + 1
    return labels[0]


class GapDagTests(unittest.TestCase):
    def test_pebbling_numbers_and_schedule(self):
        self.assertEqual(pebbling_number(GAP_N, GAP_EDGES), 5)
        self.assertEqual(pebbling_number(GAP_N, GAP_EDGES, sliding=True), 4)
        self.assertEqual(oracle_pebbling(GAP_N, GAP_EDGES, False), 5)
        self.assertEqual(oracle_pebbling(GAP_N, GAP_EDGES, True), 4)
        k, moves = pebbling_schedule(GAP_N, GAP_EDGES)
        self.assertEqual(replay_schedule(GAP_N, GAP_EDGES, moves), (5, True))
        self.assertIsNone(pebbling_schedule(GAP_N, GAP_EDGES, limit=4)[0])
        k, moves = pebbling_schedule(GAP_N, GAP_EDGES, sliding=True)
        self.assertEqual(replay_schedule(GAP_N, GAP_EDGES, moves, sliding=True), (4, True))

    def test_max_boundary_complexity_without_empty_enablers(self):
        self.assertEqual(max_boundary_complexity(GAP_N, GAP_EDGES, allow_empty=False), (3, 4608))
        self.assertEqual(top_boundary_complexity(GAP_N, GAP_EDGES), 2)
        self.assertFalse(is_visit_tight(GAP_N, GAP_EDGES))

    def test_full_definition_1_slice(self):
        """A 1/64 slice of the whole of Definition 1 (the full 728,271 behaviours are in the
        stored certificate, regenerated by scripts.check_certificates)."""
        best, count = max_boundary_complexity(GAP_N, GAP_EDGES, True, (5, 64))
        self.assertLessEqual(best, 3)
        self.assertEqual(count, len(range(5, 728271, 64)))

    def test_stored_certificate(self):
        cert = json.loads(CERTIFICATE.read_text())
        self.assertEqual([tuple(e) for e in cert["edges"]], GAP_EDGES)
        self.assertEqual(cert["pebbling_number"], 5)
        self.assertEqual(cert["pebbling_number_sliding"], 4)
        self.assertEqual(cert["max_boundary_complexity_full_definition_1"], 3)
        self.assertEqual(cert["rule_behaviours_full_definition_1"], 728271)
        moves = [tuple(m) for m in cert["schedule"]]
        self.assertEqual(replay_schedule(GAP_N, GAP_EDGES, moves), (5, True))

    def test_signature_counts(self):
        self.assertEqual([len(family_signatures(k)) for k in range(4)], [1, 3, 9, 37])
        self.assertEqual([len(family_signatures(k, False)) for k in range(4)], [1, 1, 4, 18])

    def test_gap_is_at_least_two_without_sliding_and_one_with(self):
        b, _ = max_boundary_complexity(GAP_N, GAP_EDGES, False)
        self.assertEqual(pebbling_number(GAP_N, GAP_EDGES) - b, 2)
        self.assertEqual(pebbling_number(GAP_N, GAP_EDGES, True) - b, 1)


class SmallDagTests(unittest.TestCase):
    def test_every_dag_up_to_four_vertices_is_tight_and_matches_oracles(self):
        for n in range(1, 5):
            for edges in labelled_dags(n):
                p = pebbling_number(n, edges)
                ps = pebbling_number(n, edges, sliding=True)
                self.assertEqual(p, oracle_pebbling(n, edges, False), (n, edges))
                self.assertEqual(ps, oracle_pebbling(n, edges, True), (n, edges))
                b, _ = max_boundary_complexity(n, edges, allow_empty=False)
                self.assertEqual(p, b + 1, (n, edges))
                self.assertEqual(ps, max(1, b), (n, edges))
                self.assertTrue(is_visit_tight(n, edges))

    def test_boundary_complexity_against_definitions_for_three_vertices(self):
        for n in range(1, 4):
            for edges in labelled_dags(n):
                self.assertEqual(
                    max_boundary_complexity(n, edges)[0], oracle_max_b(n, edges), (n, edges)
                )

    def test_vertex_with_three_reverse_predecessors_against_definitions(self):
        for edges in ([(0, 1), (0, 2), (0, 3)], [(0, 1), (0, 2), (0, 3), (1, 2)]):
            self.assertEqual(max_boundary_complexity(4, edges)[0], oracle_max_b(4, edges), edges)
            self.assertEqual(
                max_boundary_complexity(4, edges, allow_empty=False)[0], oracle_max_b(4, edges)
            )

    def test_empty_enabler_does_not_change_maximum_up_to_five_vertices(self):
        rng = random.Random(20261206)
        for n in (4, 5):
            dags = [d for d in labelled_dags(n) if max_out_degree(n, d) <= 3]
            for edges in rng.sample(dags, 12):
                self.assertEqual(
                    max_boundary_complexity(n, edges, True)[0],
                    max_boundary_complexity(n, edges, False)[0],
                    (n, edges),
                )

    def test_random_dags_up_to_six_vertices_satisfy_the_bounds(self):
        rng = random.Random(7)
        for _ in range(25):
            n = rng.randint(5, 6)
            edges = [e for e in itertools.combinations(range(n), 2) if rng.random() < 0.4]
            p = pebbling_number(n, edges)
            ps = pebbling_number(n, edges, sliding=True)
            self.assertLessEqual(ps, p)
            self.assertLessEqual(p, ps + 1)
            self.assertEqual(p, oracle_pebbling(n, edges, False))
            if max_out_degree(n, edges) <= 3:
                b, _ = max_boundary_complexity(n, edges, allow_empty=False)
                self.assertEqual(p, b + 1)


class StructuredCases(unittest.TestCase):
    def test_single_vertex_and_edgeless(self):
        self.assertEqual(pebbling_number(1, []), 1)
        self.assertEqual(pebbling_number(1, [], sliding=True), 1)
        self.assertEqual(max_boundary_complexity(1, []), (0, 1))
        self.assertEqual(pebbling_number(4, []), 1)
        self.assertEqual(max_boundary_complexity(4, [], allow_empty=False)[0], 0)

    def test_paths(self):
        for n in range(2, 7):
            edges = [(i, i + 1) for i in range(n - 1)]
            self.assertEqual(pebbling_number(n, edges), 2)
            self.assertEqual(pebbling_number(n, edges, sliding=True), 1)
            self.assertEqual(max_boundary_complexity(n, edges)[0], 1)

    def test_in_trees_against_strahler_number(self):
        # Binary in-trees (edges child -> parent): the sliding pebbling number is the Strahler number.
        trees = [
            {0: 2, 1: 2, 2: None},
            {0: 2, 1: 2, 2: 6, 3: 5, 4: 5, 5: 6, 6: None},
            {0: 1, 1: 2, 2: 3, 3: 4, 4: None},
            {0: 2, 1: 2, 2: 4, 3: 4, 4: None},
            {0: 3, 1: 3, 2: 4, 3: 5, 4: 5, 5: None},
        ]
        expected = [2, 3, 1, 2, 2]
        for parent, value in zip(trees, expected):
            n = len(parent)
            root = next(v for v, p in parent.items() if p is None)
            edges = [(v, p) for v, p in parent.items() if p is not None]
            self.assertEqual(strahler(parent, root), value)
            self.assertEqual(pebbling_number(n, edges, sliding=True), value)
            self.assertEqual(pebbling_number(n, edges), value + 1)
            self.assertEqual(top_boundary_complexity(n, edges), value)

    def test_diamond_and_pyramid(self):
        diamond = [(0, 1), (0, 2), (1, 3), (2, 3)]
        self.assertEqual(pebbling_number(4, diamond), 3)
        pyramid = [(0, 3), (1, 3), (1, 4), (2, 4), (3, 5), (4, 5)]
        self.assertEqual(pebbling_number(6, pyramid), 4)
        self.assertEqual(pebbling_number(6, pyramid, sliding=True), 3)


class ValidationTests(unittest.TestCase):
    def test_invalid_inputs(self):
        for n, edges in [
            (0, []),
            (-1, []),
            (11, []),
            (True, []),
            (2.0, []),
            (2, [(0, 2)]),
            (2, [(-1, 0)]),
            (2, [(1, 1)]),
            (2, [(0, 1), (0, 1)]),
            (2, [(0, 1), (1, 0)]),
            (3, [(0, 1), (1, 2), (2, 0)]),
            (2, [(0, 1, 1)]),
            (2, [(0.0, 1)]),
        ]:
            with self.assertRaises(ValueError, msg=(n, edges)):
                validate_dag(n, edges)
            with self.assertRaises(ValueError, msg=(n, edges)):
                pebbling_number(n, edges)

    def test_unsupported_degree_and_signature_size(self):
        star = [(0, v) for v in range(1, 5)]
        with self.assertRaises(ValueError):
            max_boundary_complexity(5, star)
        with self.assertRaises(ValueError):
            family_signatures(4)

    def test_replay_rejects_illegal_moves(self):
        edges = [(0, 1)]
        for moves, sliding in [
            ([("place", 1)], False),
            ([("remove", 0)], False),
            ([("place", 0), ("place", 0)], False),
            ([("place", 0), ("slide", 0, 1)], False),
            ([("slide", 0, 1)], True),
            ([("jump", 0)], False),
        ]:
            with self.assertRaises(ValueError, msg=moves):
                replay_schedule(2, edges, moves, sliding)
        self.assertEqual(
            replay_schedule(2, edges, [("place", 0), ("slide", 0, 1)], True), (1, True)
        )


if __name__ == "__main__":
    unittest.main()
