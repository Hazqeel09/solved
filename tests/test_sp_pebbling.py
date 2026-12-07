import json
import random
import unittest
from pathlib import Path

from checks.sp_recompute_pebbling import certificate
from solved.dag_pebbling import (
    _isomorphic,
    series_parallel_dags,
    sink_pebbling_number,
    transformer_dag,
)
from solved.sp_pebbling import (
    cut_vertices,
    pebbling_number_exact,
    sequential_component_bound,
    series_block_pebbling_number,
    series_blocks,
    sp_dags,
    sp_tree_dag,
    sp_trees,
    threshold_pebbling_number,
    two_phase_component_bound,
)

CERTIFICATE = (
    Path(__file__).resolve().parents[1] / "checks" / "expected" / "sp-recompute-pebbling.json"
)

# Edge list of a nine-vertex series-parallel DAG with p_s = 3 on which both component bounds
# (one-stage and two-stage retention) give 4.
STAGE_COUNTEREXAMPLE_TREE = (
    "p",
    (
        ("s", (("p", (("e",), ("s", (("e",), ("e",))))), ("e",))),
        (
            "s",
            (
                ("p", (("e",), ("s", (("e",), ("e",))), ("s", (("e",), ("e",))))),
                ("p", (("s", (("e",), ("e",))), ("s", (("e",), ("e",))))),
            ),
        ),
    ),
)


def random_single_sink(rng, n):
    """Random DAG on ``0..n-1`` with every vertex an ancestor of the sink ``n - 1``."""
    preds = [0] * n
    for v in range(1, n - 1):
        for u in range(v):
            if rng.random() < 0.4:
                preds[v] |= 1 << u
    has_succ = [False] * n
    for v in range(n):
        for u in range(n):
            if preds[v] >> u & 1:
                has_succ[u] = True
    for u in range(n - 1):
        if not has_succ[u]:
            preds[n - 1] |= 1 << u
    return n, [(u, v) for v in range(n) for u in range(n) if preds[v] >> u & 1]


def random_rooted(rng, n):
    """Random DAG on ``0..n-1`` whose only source is ``0`` and only sink ``n - 1``."""
    n_, edges = random_single_sink(rng, n)
    have_pred = {v for _, v in edges}
    extra = [(0, v) for v in range(1, n_ - 1) if v not in have_pred]
    return n_, sorted(set(edges) | set(extra))


def glue(first, second):
    """Identify the sink of ``first`` with the source (vertex 0) of ``second``."""
    n1, e1 = first
    n2, e2 = second
    shift = n1 - 1
    mapped = [(u, v) for u, v in e1]
    mapped += [(u + shift, v + shift) for u, v in e2]
    return n1 + n2 - 1, sorted(set(mapped)), n1 - 1


class SPGeneratorTests(unittest.TestCase):
    def test_counts_match_the_census_and_known_totals(self):
        counts = [len(sp_trees(n)) for n in range(2, 9)]
        self.assertEqual(counts, [1, 2, 8, 38, 208, 1220, 7592])
        census = series_parallel_dags(9)
        by_n = {}
        for n, _ in census:
            by_n[n] = by_n.get(n, 0) + 1
        # The census is complete for n <= 6 (at most nine edges).
        for n in range(2, 7):
            self.assertEqual(by_n[n], counts[n - 2])

    def test_trees_are_pairwise_non_isomorphic_two_terminal_dags(self):
        for n in range(2, 7):
            dags = sp_dags(n)
            for size, edges in dags:
                self.assertEqual(size, n)
                self.assertEqual(sink_pebbling_number(size, edges, True) >= 1, True)
                self.assertTrue(all(u < v for u, v in edges))
                self.assertEqual(len({v for _, v in edges} | {0}), n)  # unique source 0
                self.assertEqual({u for u, _ in edges} | {n - 1}, set(range(n)))  # unique sink
            for i in range(len(dags)):
                for j in range(i + 1, len(dags)):
                    if len(dags[i][1]) == len(dags[j][1]):
                        self.assertFalse(_isomorphic(n, dags[i][1], dags[j][1]))

    def test_materialise_small_cases(self):
        self.assertEqual(sp_tree_dag(("e",)), (2, [(0, 1)]))
        self.assertEqual(sp_tree_dag(("s", (("e",), ("e",)))), (3, [(0, 1), (1, 2)]))
        n, edges = sp_tree_dag(("p", (("e",), ("s", (("e",), ("e",))))))
        self.assertEqual((n, edges), (3, [(0, 1), (0, 2), (1, 2)]))

    def test_invalid_arguments(self):
        for bad in (1, 0, -3, True, 2.5):
            with self.assertRaises(ValueError):
                sp_trees(bad)
        with self.assertRaises(ValueError):
            sequential_component_bound(("s", (("e",), ("e",))))
        with self.assertRaises(ValueError):
            two_phase_component_bound(("e",))


class ThresholdGameTests(unittest.TestCase):
    def test_zero_cost_is_the_ordinary_game(self):
        rng = random.Random(3)
        for _ in range(60):
            n, edges = random_rooted(rng, rng.randint(3, 8))
            for sliding in (True, False):
                self.assertEqual(
                    threshold_pebbling_number(n, edges, 0, 0, sliding),
                    sink_pebbling_number(n, edges, sliding),
                )

    def test_monotone_in_cost_and_lower_bounded_by_cost(self):
        rng = random.Random(4)
        for _ in range(40):
            n, edges = random_rooted(rng, rng.randint(3, 8))
            for sliding in (True, False):
                values = [threshold_pebbling_number(n, edges, 0, c, sliding) for c in range(6)]
                self.assertEqual(values, sorted(values))
                for c, val in enumerate(values):
                    self.assertGreaterEqual(val, c)

    def test_invalid_arguments(self):
        edges = [(0, 1), (1, 2)]
        with self.assertRaises(ValueError):
            threshold_pebbling_number(3, edges, 1, 1)  # not a source
        with self.assertRaises(ValueError):
            threshold_pebbling_number(3, edges, 0, -1)
        with self.assertRaises(ValueError):
            threshold_pebbling_number(3, edges, 7, 1)
        with self.assertRaises(ValueError):
            threshold_pebbling_number(3, edges, 0, 1.5)

    def test_path_values(self):
        # path 0>1>2 with the source thresholded at cost c: place 0 needs k >= c + 1... the
        # sliding run holds one pebble, the plain run two.
        edges = [(0, 1), (1, 2)]
        for c in range(5):
            self.assertEqual(threshold_pebbling_number(3, edges, 0, c, True), max(c, 1))
            self.assertEqual(threshold_pebbling_number(3, edges, 0, c, False), max(c, 1, 2))


class SeriesReductionTests(unittest.TestCase):
    """Theorem 1 and Theorem 2 against exhaustive search."""

    def test_all_sp_dags_up_to_eight_vertices(self):
        for n in range(2, 9):
            for size, edges in sp_dags(n):
                for sliding in (True, False):
                    self.assertEqual(
                        series_block_pebbling_number(size, edges, sliding),
                        pebbling_number_exact(size, edges, sliding),
                        (size, edges, sliding),
                    )

    def test_random_nine_vertex_sp_dags(self):
        rng = random.Random(11)
        for n, sample in ((9, 40),):
            for tree in rng.sample(sp_trees(n), sample):
                size, edges = sp_tree_dag(tree)
                for sliding in (True, False):
                    self.assertEqual(
                        series_block_pebbling_number(size, edges, sliding),
                        pebbling_number_exact(size, edges, sliding),
                    )

    def test_a_few_nine_vertex_sp_dags_against_the_older_search(self):
        rng = random.Random(12)
        for tree in rng.sample(sp_trees(9), 6):
            size, edges = sp_tree_dag(tree)
            for sliding in (True, False):
                self.assertEqual(
                    series_block_pebbling_number(size, edges, sliding),
                    sink_pebbling_number(size, edges, sliding),
                )

    def test_random_glued_dags_not_series_parallel(self):
        rng = random.Random(5)
        checked = 0
        for _ in range(150):
            first = random_single_sink(rng, rng.randint(2, 6))
            second = random_rooted(rng, rng.randint(2, 6))
            n, edges, m = glue(first, second)
            self.assertIn(m, cut_vertices(n, edges))
            for sliding in (True, False):
                self.assertEqual(
                    series_block_pebbling_number(n, edges, sliding),
                    sink_pebbling_number(n, edges, sliding),
                    (n, edges, sliding),
                )
            checked += 1
        self.assertEqual(checked, 150)

    def test_single_application_of_theorem_one(self):
        # p(G) = T(G2; p(G1)) for a glued pair, both conventions.
        rng = random.Random(6)
        for _ in range(80):
            first = random_single_sink(rng, rng.randint(2, 6))
            second = random_rooted(rng, rng.randint(3, 7))
            n, edges, m = glue(first, second)
            for sliding in (True, False):
                c = sink_pebbling_number(first[0], first[1], sliding)
                self.assertEqual(
                    threshold_pebbling_number(second[0], second[1], 0, c, sliding),
                    sink_pebbling_number(n, edges, sliding),
                )

    def test_replacement_corollary(self):
        # p(G1 . G2) depends on G1 only through p(G1): swap G1 for a path or fan with equal p.
        rng = random.Random(9)
        for _ in range(60):
            second = random_rooted(rng, rng.randint(3, 7))
            first = random_single_sink(rng, rng.randint(2, 6))
            for sliding in (True, False):
                c = sink_pebbling_number(first[0], first[1], sliding)
                # a star with c - 1 (sliding) or c - 2 sources feeding the sink has p equal to c
                leaves = c if sliding else c - 1
                star = (leaves + 1, [(i, leaves) for i in range(leaves)])
                if leaves < 1:
                    continue
                self.assertEqual(sink_pebbling_number(star[0], star[1], sliding), c)
                n1, e1, _ = glue(first, second)
                n2, e2, _ = glue(star, second)
                self.assertEqual(
                    sink_pebbling_number(n1, e1, sliding), sink_pebbling_number(n2, e2, sliding)
                )

    def test_blocks_and_cut_vertices(self):
        n, edges = transformer_dag(3, 1)
        cuts = cut_vertices(n, edges)
        self.assertEqual(len(cuts), 6)  # x_0, x_1, x_2 and y_1, y_2, y_3
        found, blocks = series_blocks(n, edges)
        self.assertEqual(found, cuts)
        self.assertEqual(len(blocks), 7)
        self.assertEqual(sum(len(b) for b, _ in blocks) - len(cuts), n)
        # A parallel composition has only its source as a cut vertex.
        self.assertEqual(cut_vertices(*sp_tree_dag(("p", (("s", (("e",), ("e",))),) * 2))), [0])
        self.assertEqual(series_blocks(3, [(0, 1), (1, 2)])[0], [0, 1])

    def test_transformer_values_of_result_four_for_many_layers(self):
        for heads in (1, 2, 3):
            for layers in (2, 3, 5, 12):
                n, edges = transformer_dag(layers, heads)
                self.assertEqual(series_block_pebbling_number(n, edges, True), heads + 3)
                self.assertEqual(series_block_pebbling_number(n, edges, False), heads + 4)
        n, edges = transformer_dag(1, 3)
        self.assertEqual(series_block_pebbling_number(n, edges, True), 5)

    def test_block_size_guard_and_trivial_graph(self):
        n, edges = sp_tree_dag(("e",))
        self.assertEqual(series_block_pebbling_number(n, edges, True), 1)
        self.assertEqual(series_block_pebbling_number(n, edges, False), 2)
        with self.assertRaises(ValueError):
            series_block_pebbling_number(5, [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)], True, 3)


class SlidingOffsetTests(unittest.TestCase):
    """Sliding saves exactly one pebble: ``p = p_s + 1`` whenever the sink has a predecessor
    (proved in Lean as ``pebblingNumber_nosl_eq_sl_add_one``; these are sanity checks)."""

    def test_single_vertex_is_the_only_degenerate_case(self):
        self.assertEqual(pebbling_number_exact(1, [], True), 1)
        self.assertEqual(pebbling_number_exact(1, [], False), 1)

    def test_all_sp_dags_up_to_seven_vertices(self):
        for n in range(2, 8):
            for size, edges in sp_dags(n):
                self.assertEqual(
                    pebbling_number_exact(size, edges, False),
                    pebbling_number_exact(size, edges, True) + 1,
                    (size, edges),
                )

    def test_random_single_sink_dags(self):
        rng = random.Random(11)
        for _ in range(120):
            n, edges = random_single_sink(rng, rng.randint(2, 9))
            self.assertEqual(
                pebbling_number_exact(n, edges, False),
                pebbling_number_exact(n, edges, True) + 1,
                (n, edges),
            )


class ComponentBoundTests(unittest.TestCase):
    """The refuted conjectures: valid upper bounds that are not always tight."""

    def test_sequential_bound_is_an_upper_bound_and_fails_exactly_four_times_up_to_eight(self):
        failures = 0
        parallel = 0
        for n in range(3, 9):
            for tree in sp_trees(n):
                if tree[0] != "p":
                    continue
                size, edges = sp_tree_dag(tree)
                exact = pebbling_number_exact(size, edges, True)
                bound = sequential_component_bound(tree, True)
                self.assertGreaterEqual(bound, exact)
                parallel += 1
                failures += bound != exact
        self.assertEqual(parallel, 1 + 5 + 23 + 129 + 759 + 4773)
        self.assertEqual(failures, 4)

    def test_two_phase_bound_still_fails_at_nine_vertices(self):
        size, edges = sp_tree_dag(STAGE_COUNTEREXAMPLE_TREE)
        self.assertEqual(size, 9)
        self.assertEqual(pebbling_number_exact(size, edges, True), 3)
        self.assertEqual(sequential_component_bound(STAGE_COUNTEREXAMPLE_TREE, True), 4)
        self.assertEqual(two_phase_component_bound(STAGE_COUNTEREXAMPLE_TREE, True), 4)

    def test_two_phase_bound_repairs_the_eight_vertex_failures(self):
        repaired = 0
        for tree in sp_trees(8):
            if tree[0] != "p":
                continue
            size, edges = sp_tree_dag(tree)
            exact = pebbling_number_exact(size, edges, True)
            if sequential_component_bound(tree, True) != exact:
                self.assertEqual(two_phase_component_bound(tree, True), exact)
                repaired += 1
        self.assertEqual(repaired, 4)


class CertificateTests(unittest.TestCase):
    def test_stored_certificate_matches(self):
        stored = json.loads(CERTIFICATE.read_text())
        self.assertEqual(json.loads(json.dumps(certificate())), stored)
        self.assertTrue(all(r["series_block_mismatches"] == 0 for r in stored["census"]))
        self.assertTrue(all(r["p_noslide_not_p_slide_plus_one"] == 0 for r in stored["census"]))


if __name__ == "__main__":
    unittest.main()
