"""Tests of the series-parallel census certificate emitter (solved/lean_pebble_census.py)."""

import functools
import random
import unittest

from scripts.lean_pebble_census import DIR
from solved.dag_pebbling import one_shot_peak, sink_pebbling_number
from solved.lean_pebble_census import (
    bucket_layout,
    census,
    census_graphs,
    check_closed,
    check_ideals,
    check_order,
    check_schedule,
    closure_rows,
    compose,
    derivations,
    find_iso,
    glue_valid,
    inv_key,
    pre_masks,
    render_all,
    row_layout,
)


@functools.cache
def graphs_():
    return census_graphs()


@functools.cache
def rows_():
    return closure_rows(graphs_())


@functools.cache
def records_():
    return census(graphs_())


FIVE = (5, [(0, 1), (1, 2), (1, 3), (2, 3), (0, 4), (3, 4)])


class CensusCertificates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graphs = graphs_()
        cls.records = records_()

    def test_totals_match_the_entry(self):
        self.assertEqual(len(self.records), 1397)
        for index in (0, 1):
            gains = sum(r[3][index][0] < r[3][index][3] for r in self.records)
            worse = sum(r[3][index][0] > r[3][index][3] for r in self.records)
            self.assertEqual((gains, worse), (278, 0))

    def test_sorted_by_edge_count_with_terminals(self):
        counts = [len(e) for _, e in self.graphs]
        self.assertEqual(counts, sorted(counts))
        for n, edges in self.graphs:
            self.assertTrue(all(0 <= u < v < n for u, v in edges))
            self.assertEqual({v for _, v in edges}, set(range(1, n)))
            self.assertEqual({u for u, _ in edges}, set(range(n - 1)))

    def test_every_witness_passes_the_python_mirror_of_the_lean_checks(self):
        for n, pre, edges, certs in self.records:
            self.assertEqual(pre, pre_masks(n, edges))
            self.assertEqual(edges, sorted(edges))
            for sl, (p, sched, low_p, pi, order, low_pi) in zip((True, False), certs):
                self.assertTrue(check_schedule(n, pre, sl, p, sched))
                self.assertTrue(check_closed(n, pre, sl, p - 1, low_p))
                self.assertTrue(check_order(n, pre, sl, pi, order))
                self.assertTrue(check_ideals(n, pre, sl, pi - 1, low_pi))

    def test_values_agree_with_the_independent_searches(self):
        step = 7
        for n, pre, edges, certs in self.records[::step]:
            for sl, cert in zip((True, False), certs):
                self.assertEqual(cert[0], sink_pebbling_number(n, edges, sl))
                self.assertEqual(cert[3], one_shot_peak(n, edges, sl))

    def test_five_vertex_example(self):
        n, edges = FIVE
        pre = pre_masks(n, edges)
        rec = next(r for r in self.records if r[0] == n and r[1] == pre)
        self.assertEqual((rec[3][0][0], rec[3][0][3]), (2, 3))

    def test_corrupted_witnesses_are_rejected(self):
        n, pre, _, certs = next(r for r in self.records if r[0] == 5 and r[3][0][0] < r[3][0][3])
        p, sched, low_p, pi, order, low_pi = certs[0]
        self.assertFalse(check_schedule(n, pre, True, p - 1, sched))
        self.assertFalse(check_schedule(n, pre, True, p, sched[:-1]))
        self.assertFalse(check_closed(n, pre, True, p - 1, 1))
        self.assertFalse(check_closed(n, pre, True, p, low_p))
        self.assertFalse(check_order(n, pre, True, pi - 1, order))
        self.assertFalse(check_order(n, pre, True, pi, order[:-1]))
        self.assertFalse(check_ideals(n, pre, True, pi, low_pi))
        self.assertFalse(check_ideals(n, pre, True, pi - 1, low_pi & ~2))


class Completeness(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graphs = graphs_()
        cls.rows = rows_()

    def test_row_shapes(self):
        by_edges = {}
        for _, edges in self.graphs:
            by_edges[len(edges)] = by_edges.get(len(edges), 0) + 1
        for a in range(1, 9):
            self.assertEqual(len(self.rows[a]), by_edges[a])
            partners = sum(by_edges[b] for b in range(1, 10 - a))
            self.assertTrue(all(len(row) == 2 * partners for row in self.rows[a]))

    def test_every_witness_is_a_valid_glueing(self):
        total = 0
        for a in range(1, 9):
            partners = [g for g in self.graphs if len(g[1]) <= 9 - a]
            sources = [g for g in self.graphs if len(g[1]) == a]
            for source, row in zip(sources, self.rows[a]):
                it = iter(row)
                for other in partners:
                    for series in (True, False):
                        e_c, idx, f, g = next(it)
                        target = [x for x in self.graphs if len(x[1]) == e_c][idx]
                        self.assertTrue(glue_valid(source, other, target, f, g, series))
                        total += 1
        self.assertEqual(total, 3254)

    def test_glue_valid_rejects_a_wrong_target(self):
        a = self.graphs[0]
        n, edges, f, g = compose(a, a, True)
        path3 = next(x for x in self.graphs if x[0] == 3 and len(x[1]) == 2)
        self.assertTrue(glue_valid(a, a, path3, f, g, True))
        self.assertFalse(glue_valid(a, a, path3, f, g, False))
        self.assertFalse(glue_valid(a, a, a, f, g, True))

    def test_compose_and_iso(self):
        a = self.graphs[0]
        n, edges, _, _ = compose(a, a, False)
        self.assertEqual((n, edges), (2, [(0, 1)]))
        self.assertEqual(find_iso(2, [(0, 1)], 2, [(0, 1)]), [0, 1])
        self.assertIsNone(find_iso(3, [(0, 1), (1, 2)], 3, [(0, 1), (0, 2)]))


class Derivations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graphs = graphs_()
        cls.rows = rows_()
        cls.ders = derivations(cls.graphs, cls.rows)

    def test_every_graph_is_a_glueing_of_two_smaller_ones_without_collapse(self):
        by_bucket = {}
        for g in self.graphs:
            by_bucket.setdefault(len(g[1]), []).append(g)
        self.assertEqual(len(self.ders), 1397)
        for graph, (series, ea, ia, eb, ib, f, g) in zip(self.graphs, self.ders):
            if len(graph[1]) == 1:
                self.assertEqual(ea, 0)
                continue
            a, b = by_bucket[ea][ia], by_bucket[eb][ib]
            self.assertEqual(ea + eb, len(graph[1]))
            self.assertTrue(glue_valid(a, b, graph, f, g, series))

    def test_tiles_cover_the_partner_lists(self):
        by_edges = {}
        for _, edges in self.graphs:
            by_edges[len(edges)] = by_edges.get(len(edges), 0) + 1
        for (a, _), tiles in row_layout(self.graphs).items():
            partners = sum(by_edges[b] for b in range(1, 10 - a))
            self.assertEqual(sum(length for _, length in tiles), partners)
            self.assertEqual(
                [s for s, _ in tiles], [sum(le for _, le in tiles[:i]) for i in range(len(tiles))]
            )


class Invariant(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graphs = graphs_()

    def test_keys_are_distinct_and_increase_within_a_bucket(self):
        keys = [inv_key(*g) for g in self.graphs]
        self.assertEqual(len(set(keys)), 1397)
        layout = bucket_layout(self.graphs)
        for i in range(1, len(keys)):
            if layout[i][0] == layout[i - 1][0]:
                self.assertLess(keys[i - 1], keys[i])

    def test_key_is_invariant_under_relabelling(self):
        rng = random.Random(7)
        for n, edges in self.graphs[::5]:
            # shuffle the inner vertices; the terminals stay 0 and n - 1
            order = [0, *rng.sample(range(1, n - 1), n - 2), n - 1] if n > 2 else [0, 1]
            relabelled = [(order[u], order[v]) for u, v in edges]
            self.assertEqual(inv_key(n, edges), inv_key(n, relabelled))


class GeneratedFiles(unittest.TestCase):
    def test_generated_lean_data_is_current(self):
        for name, text in render_all().items():
            self.assertEqual((DIR / name).read_text(), text, name)


if __name__ == "__main__":
    unittest.main()
