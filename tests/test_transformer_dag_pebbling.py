import itertools
import json
import random
import unittest
from pathlib import Path

from solved.adjoint_chain import BREAKERS, LOSS, training_min_time
from solved.dag_pebbling import (
    one_shot_peak,
    pebbling_number,
    pebbling_schedule,
    replay_schedule,
    residual_chain_dag,
    series_parallel_dags,
    single_sink,
    sink_pebbling_number,
    transformer_dag,
    transformer_schedule,
    validate_dag,
)

CERTIFICATE = (
    Path(__file__).resolve().parents[1] / "checks" / "expected" / "transformer-dag-pebbling.json"
)
SP_EXAMPLE = (5, [(0, 1), (1, 2), (1, 3), (2, 3), (0, 4), (3, 4)])


def predicted(heads, layers):
    return heads + 2 if layers == 1 else heads + 3


def numbers(n, edges):
    return (
        sink_pebbling_number(n, edges, True),
        sink_pebbling_number(n, edges, False),
        one_shot_peak(n, edges, True),
        one_shot_peak(n, edges, False),
    )


def independent_sink_pebbling(n, edges, sliding):
    """Independent oracle: iterative deepening over frozensets of pebbled vertices."""
    preds = {v: frozenset(u for u, w in edges if w == v) for v in range(n)}
    sink = n - 1
    for k in range(1, n + 1):
        seen = {frozenset()}
        frontier = [frozenset()]
        while frontier:
            new = []
            for held in frontier:
                if sink in held:
                    return k
                options = [held - {v} for v in held]
                for v in range(n):
                    if v not in held and preds[v] <= held:
                        if len(held) < k:
                            options.append(held | {v})
                        if sliding:
                            options.extend((held - {u}) | {v} for u in preds[v])
                for option in options:
                    if option not in seen:
                        seen.add(option)
                        new.append(option)
            frontier = new
    raise AssertionError("no schedule")


def independent_one_shot(n, edges, sliding, weights):
    """Independent oracle: enumerate every topological order and simulate it."""
    preds = {v: {u for u, w in edges if w == v} for v in range(n)}
    succ = {v: {w for u, w in edges if u == v} for v in range(n)}
    sink = n - 1
    best = None
    for order in itertools.permutations(range(n)):
        pos = {v: i for i, v in enumerate(order)}
        if any(pos[u] > pos[v] for u, v in edges):
            continue
        live, peak = set(), 0
        for i, v in enumerate(order):
            done = set(order[: i + 1])
            dying = {u for u in preds[v] if u != sink and succ[u] <= done}
            held = sum(weights[u] for u in live)
            freed = sum(weights[u] for u in dying) if sliding else 0
            peak = max(peak, held, held - freed + weights[v])
            live = {u for u in done if u == sink or succ[u] - done}
        best = peak if best is None else min(best, peak)
    return best


def random_single_sink(rng, n):
    preds = [[]]
    for v in range(1, n):
        preds.append(sorted(rng.sample(range(v), min(v, rng.randint(1, 3)))))
    used = {u for p in preds for u in p}
    last = n - 1
    for v in range(n - 1):
        if v not in used:
            preds[last] = sorted(set(preds[last]) | {v})
    return n, [(u, v) for v in range(n) for u in preds[v]]


def random_single_source_sink(rng, n):
    """Random DAG on n >= 2 vertices whose only source is 0 and whose only sink is n-1."""
    preds = [[]]
    for v in range(1, n):
        preds.append(sorted(rng.sample(range(v), min(v, rng.randint(1, 2)))))
    used = {u for p in preds for u in p}
    for v in range(n - 1):
        if v not in used:
            preds[n - 1] = sorted(set(preds[n - 1]) | {v})
    return n, [(u, v) for v in range(n) for u in preds[v]]


def glue(first, second):
    """Identify the sink of ``first`` with the source (vertex 0) of ``second``."""
    n1, e1 = first
    n2, e2 = second
    cut = n1 - 1

    def image(v):
        return cut if v == 0 else n1 + v - 1

    return n1 + n2 - 1, e1 + [(image(u), image(v)) for u, v in e2], cut


class ModelFamilyTests(unittest.TestCase):
    def test_vertex_counts(self):
        for heads, layers in itertools.product((1, 2, 3), (1, 2, 3)):
            n, edges = transformer_dag(layers, heads)
            self.assertEqual(n, 1 + layers * (4 * heads + 8))
            self.assertEqual(single_sink(n, edges), n - 1)
        n, edges = residual_chain_dag(3, 2)
        self.assertEqual((n, len(edges)), (1 + 3 * 3, 3 * 4))
        self.assertEqual(single_sink(n, edges), n - 1)

    def test_invalid_family_arguments(self):
        for bad in ((0, 1), (1, 0)):
            with self.assertRaises(ValueError):
                transformer_dag(*bad)
        with self.assertRaises(ValueError):
            residual_chain_dag(0)
        with self.assertRaises(ValueError):
            residual_chain_dag(1, 0)
        with self.assertRaises(ValueError):
            series_parallel_dags(0)

    def test_single_sink_checks(self):
        with self.assertRaises(ValueError):
            single_sink(3, [(0, 2)])  # vertex 1 is a second sink... and isolated
        with self.assertRaises(ValueError):
            single_sink(4, [(0, 1), (2, 3)])  # two sinks
        with self.assertRaises(ValueError):
            single_sink(2, [])  # two sinks
        self.assertEqual(single_sink(1, []), 0)
        with self.assertRaises(ValueError):
            single_sink(65, [])  # above the default cap
        with self.assertRaises(ValueError):
            validate_dag(11, [])  # the original cap is unchanged
        self.assertEqual(validate_dag(11, [], 11), [])


class SolverAgreementTests(unittest.TestCase):
    def test_sink_solver_matches_entry_solver_and_oracles(self):
        rng = random.Random(3)
        cases = [random_single_sink(rng, rng.randint(1, 7)) for _ in range(60)]
        cases += [(4, [(0, 1), (0, 2), (1, 3), (2, 3)]), (1, [])]
        for n, edges in cases:
            for sliding in (False, True):
                got = sink_pebbling_number(n, edges, sliding)
                self.assertEqual(got, independent_sink_pebbling(n, edges, sliding), (n, edges))
                if n <= 7:
                    self.assertEqual(got, pebbling_number(n, edges, sliding), (n, edges))

    def test_one_shot_matches_exhaustive_orders_with_weights(self):
        rng = random.Random(4)
        for _ in range(60):
            n, edges = random_single_sink(rng, rng.randint(1, 7))
            weights = [rng.randint(0, 5) for _ in range(n)]
            ones = [1] * n
            for sliding in (False, True):
                self.assertEqual(
                    one_shot_peak(n, edges, sliding, weights),
                    independent_one_shot(n, edges, sliding, weights),
                    (n, edges, weights),
                )
                self.assertEqual(
                    one_shot_peak(n, edges, sliding), independent_one_shot(n, edges, sliding, ones)
                )

    def test_one_shot_is_an_upper_bound_and_slide_never_hurts(self):
        rng = random.Random(5)
        for _ in range(80):
            n, edges = random_single_sink(rng, rng.randint(1, 9))
            p_s, p_n, o_s, o_n = numbers(n, edges)
            self.assertLessEqual(p_s, p_n)
            self.assertLessEqual(o_s, o_n)
            self.assertLessEqual(p_s, o_s)
            self.assertLessEqual(p_n, o_n)
            self.assertLessEqual(p_n, p_s + 1)

    def test_invalid_pins_and_weights(self):
        n, edges = transformer_dag(1, 1)
        for bad in (-1, n, True, 1):  # 1 is not a source
            with self.assertRaises(ValueError):
                sink_pebbling_number(n, edges, True, pinned=bad)
            with self.assertRaises(ValueError):
                one_shot_peak(n, edges, True, pinned=bad)
        with self.assertRaises(ValueError):
            one_shot_peak(n, edges, True, weights=[1] * (n - 1))
        with self.assertRaises(ValueError):
            one_shot_peak(n, edges, True, weights=[-1] + [1] * (n - 1))

    def test_edge_cases(self):
        self.assertEqual(numbers(1, []), (1, 1, 1, 1))
        # path: 1 pebble slide-only, 2 otherwise
        self.assertEqual(numbers(4, [(0, 1), (1, 2), (2, 3)]), (1, 2, 1, 2))
        # one-shot with zero weights everywhere
        self.assertEqual(one_shot_peak(3, [(0, 1), (1, 2)], False, [0, 0, 0]), 0)


class TransformerTests(unittest.TestCase):
    def test_theorem_three_values(self):
        for heads, layers in [(1, 1), (1, 2), (1, 3), (2, 1)]:
            n, edges = transformer_dag(layers, heads)
            p_s, p_n, o_s, o_n = numbers(n, edges)
            h = predicted(heads, layers)
            self.assertEqual((p_s, p_n), (h, h + 1), (heads, layers))
            self.assertEqual((o_s, o_n), (heads + 3, heads + 4), (heads, layers))

    def test_single_block_one_head_recompute_beats_one_shot(self):
        n, edges = transformer_dag(1, 1)
        self.assertEqual((n, numbers(n, edges)), (13, (3, 4, 4, 5)))

    def test_variants_without_norm_or_mlp_follow_the_same_pattern(self):
        for norm, mlp, heads in [(False, True, 1), (True, False, 1), (False, False, 1)]:
            for layers in (1, 2, 3):
                n, edges = transformer_dag(layers, heads, norm=norm, mlp=mlp)
                self.assertEqual(
                    sink_pebbling_number(n, edges, True), predicted(heads, layers), (norm, mlp)
                )
        n, edges = transformer_dag(2, 2, norm=False, mlp=False)
        self.assertEqual(sink_pebbling_number(n, edges, True), 5)

    def test_explicit_schedules_reach_the_upper_bound_beyond_brute_force_range(self):
        for heads, layers in itertools.product((1, 2, 3, 4), (1, 2, 3, 6)):
            n, edges = transformer_dag(layers, heads)
            for sliding in (True, False):
                moves = transformer_schedule(layers, heads, sliding)
                peak, complete = replay_schedule(n, edges, moves, sliding, max_vertices=400)
                self.assertTrue(complete)
                self.assertEqual(peak, predicted(heads, layers) + (0 if sliding else 1))

    def test_schedule_peak_equals_the_exact_number_for_two_blocks(self):
        n, edges = transformer_dag(2, 1)
        moves = transformer_schedule(2, 1)
        peak, _ = replay_schedule(n, edges, moves, True, max_vertices=400)
        self.assertEqual(peak, 4)
        self.assertEqual(sink_pebbling_number(n, edges, True), peak)  # 3 pebbles do not suffice

    def test_residual_chains_need_two_pebbles(self):
        for layers in (1, 2, 4):
            for path in (1, 2, 3):
                n, edges = residual_chain_dag(layers, path)
                self.assertEqual(numbers(n, edges), (2, 3, 2, 3), (layers, path))

    def test_stored_certificate(self):
        stored = json.loads(CERTIFICATE.read_text())
        for row in stored["transformer"]:
            self.assertEqual(row["p_slide"], row["predicted_p_slide"])
            self.assertEqual(row["p_noslide"], row["p_slide"] + 1)
            self.assertEqual(row["one_shot_slide"], row["heads"] + 3)
        n, edges = transformer_dag(2, 1)
        row = next(r for r in stored["transformer"] if (r["heads"], r["layers"]) == (1, 2))
        self.assertEqual(
            (row["n"], row["p_slide"], row["p_noslide"], row["one_shot_slide"]),
            (n, *numbers(n, edges)[:3]),
        )


class SeriesSandwichTests(unittest.TestCase):
    def check(self, first, second):
        n, edges, cut = glue(first, second)
        n1, e1 = first
        n2, e2 = second
        for sliding in (False, True):
            p = sink_pebbling_number(n, edges, sliding)
            p1 = sink_pebbling_number(n1, e1, sliding)
            p2 = sink_pebbling_number(n2, e2, sliding)
            pinned = sink_pebbling_number(n2, e2, sliding, pinned=0)
            self.assertLessEqual(max(p1, p2), p)
            self.assertLessEqual(p, max(p1, pinned))
            self.assertLessEqual(p2, pinned)
        return n, edges

    def test_random_gluings_sandwich_and_one_shot_equality_with_weights(self):
        rng = random.Random(11)
        for _ in range(60):
            first = random_single_sink(rng, rng.randint(1, 6))
            second = random_single_source_sink(rng, rng.randint(2, 6))
            n, edges = self.check(first, second)
            n1, e1 = first
            n2, e2 = second
            weights = [rng.randint(0, 6) for _ in range(n)]
            w1 = weights[:n1]
            w2 = [weights[n1 - 1]] + weights[n1:]
            for sliding in (False, True):
                whole = one_shot_peak(n, edges, sliding, weights)
                parts = max(
                    one_shot_peak(n1, e1, sliding, w1),
                    one_shot_peak(n2, e2, sliding, w2, pinned=0),
                )
                self.assertEqual(whole, parts, (first, second, weights, sliding))

    def test_both_inequalities_are_strict_somewhere(self):
        block = transformer_dag(1, 1)
        # upper side: cut at the source x_0 of one block; p = 3 < max(1, p_pin) = 4
        single = ((1, []), block)
        n, edges, _ = glue(*single)
        self.assertEqual(sink_pebbling_number(n, edges, True), 3)
        self.assertEqual(sink_pebbling_number(*block, True, pinned=0), 4)
        # lower side: cut at z_1 of two blocks; max(p1, p2) = 3 < p = 4
        n, edges, _ = glue(block, block)
        self.assertEqual(
            (
                sink_pebbling_number(*block, True),
                sink_pebbling_number(n, edges, True),
            ),
            (3, 4),
        )
        self.assertEqual(sink_pebbling_number(n, edges, True), 4)

    def test_pinned_source_is_counted_and_kept(self):
        # path 0 > 1 > 2 with the source pinned: 0 stays, so 2 pebbles with sliding
        edges = [(0, 1), (1, 2)]
        self.assertEqual(sink_pebbling_number(3, edges, True), 1)
        self.assertEqual(sink_pebbling_number(3, edges, True, pinned=0), 2)
        self.assertEqual(one_shot_peak(3, edges, True), 1)
        # one-shot pinning only fixes the first computed vertex, which may be freed at once
        self.assertEqual(one_shot_peak(3, edges, True, pinned=0), 1)


class SeriesParallelTests(unittest.TestCase):
    def test_example_recompute_beats_one_shot(self):
        n, edges = SP_EXAMPLE
        self.assertEqual(numbers(n, edges), (2, 3, 3, 4))
        self.assertEqual(independent_sink_pebbling(n, edges, True), 2)
        self.assertEqual(independent_one_shot(n, edges, True, [1] * n), 3)
        k, moves = pebbling_schedule(n, edges, sliding=True)
        self.assertEqual((k, replay_schedule(n, edges, moves, sliding=True)), (2, (2, True)))

    def test_enumeration_is_duplicate_free_and_series_parallel_up_to_six_edges(self):
        classes = series_parallel_dags(6)
        self.assertEqual(len({(n, tuple(e)) for n, e in classes}), len(classes))
        for n, edges in classes:
            self.assertEqual(single_sink(n, edges), n - 1)
            self.assertTrue(all(u < v for u, v in edges))
            sources = [v for v in range(n) if not any(w == v for _, w in edges)]
            self.assertEqual(sources, [0])
        counts = {}
        for n, edges in classes:
            counts[n] = counts.get(n, 0) + 1
        self.assertEqual(counts[2], 1)
        self.assertEqual(counts[3], 2)
        self.assertEqual(counts[4], 8)  # includes the diamond and the path with a chord

    def test_gap_census_up_to_seven_edges(self):
        classes = series_parallel_dags(7)
        gaps = {}
        for n, edges in classes:
            p_s, p_n, o_s, o_n = numbers(n, edges)
            self.assertLessEqual(p_s, o_s)
            self.assertLessEqual(p_n, o_n)
            # the two conventions agree on whether recomputation helps
            self.assertEqual(p_s < o_s, p_n < o_n)
            gaps[n] = gaps.get(n, 0) + (p_s < o_s)
        self.assertEqual(gaps.get(4, 0), 0)
        self.assertEqual(gaps[5], 2)
        self.assertGreater(gaps[6], 0)  # partial for n = 6 at seven edges; see the entry

    def test_stored_census(self):
        stored = json.loads(CERTIFICATE.read_text())["series_parallel_census"]
        self.assertEqual(stored["classes"], 1397)
        self.assertEqual(stored["classes_with_recompute_gap_slide"], 278)
        self.assertEqual(
            sum(v["classes"] for v in stored["by_vertices"].values()), stored["classes"]
        )
        example = json.loads(CERTIFICATE.read_text())["series_parallel_example"]
        self.assertTrue(example["schedule_complete"])
        self.assertEqual((example["p_slide"], example["one_shot_slide"]), (2, 3))


class AdjointChainTests(unittest.TestCase):
    def test_breaker_instances_have_the_recorded_optimum(self):
        for name, (blocks, cap, optimum) in BREAKERS.items():
            self.assertEqual(training_min_time(blocks, cap), optimum, name)

    def test_more_memory_never_costs_time_and_the_cost_saturates(self):
        blocks, cap, _ = BREAKERS["regeneration_from_stored_set"]
        times = [training_min_time(blocks, c) for c in range(cap - 4, cap + 4)]
        finite = [t for t in times if t is not None]
        self.assertEqual(finite, sorted(finite, reverse=True))
        self.assertEqual(training_min_time(blocks, 200), training_min_time(blocks, 400))

    def test_single_loss_block_and_infeasible_cap(self):
        blocks = [(2, [LOSS])]
        self.assertEqual(training_min_time(blocks, 0), None)
        self.assertIsNotNone(training_min_time(blocks, 10))


if __name__ == "__main__":
    unittest.main()
