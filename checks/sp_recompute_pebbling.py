"""Certificate for the ``sp-recompute-pebbling`` entry.

Prints JSON with, for every two-terminal series-parallel DAG on at most eight vertices (each
isomorphism class once): the number of graphs, the number on which the exact series-block
algorithm (Theorem 2) disagrees with exhaustive search (expected 0, both conventions), the number
on which ``p = p_s + 1`` fails (expected 0), and the number on which recomputation beats every
one-shot order (all vertex counts checked); the failures of the
one-stage retention bound on parallel compositions; the nine-vertex graph on which both the
one-stage and the two-stage retention bounds fail; and the series-block values of the stacked
transformer DAGs for many layers.
"""

import json

from solved.dag_pebbling import one_shot_peak, transformer_dag
from solved.sp_pebbling import (
    pebbling_number_exact,
    sequential_component_bound,
    series_block_pebbling_number,
    sp_dags,
    sp_tree_dag,
    sp_trees,
    two_phase_component_bound,
)

MAX_N = 8
ONE_SHOT_MAX_N = 8
STAGE_COUNTEREXAMPLE = (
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


def certificate():
    rows = []
    for n in range(2, MAX_N + 1):
        count = 0
        reduction_bad = 0
        offset_bad = 0
        beats = 0
        for size, edges in sp_dags(n):
            count += 1
            p_slide = pebbling_number_exact(size, edges, True)
            p_plain = pebbling_number_exact(size, edges, False)
            offset_bad += p_plain != p_slide + 1
            reduction_bad += series_block_pebbling_number(size, edges, True) != p_slide
            reduction_bad += series_block_pebbling_number(size, edges, False) != p_plain
            if n <= ONE_SHOT_MAX_N:
                shot = one_shot_peak(size, edges, True)
                if shot < p_slide:
                    raise AssertionError("one-shot below recompute")
                beats += shot > p_slide
        rows.append(
            {
                "n": n,
                "graphs": count,
                "series_block_mismatches": reduction_bad,
                "p_noslide_not_p_slide_plus_one": offset_bad,
                "recompute_beats_one_shot": beats if n <= ONE_SHOT_MAX_N else None,
            }
        )
    parallel = []
    for n in range(3, MAX_N + 1):
        total = 0
        failures = 0
        for tree in sp_trees(n):
            if tree[0] != "p":
                continue
            size, edges = sp_tree_dag(tree)
            total += 1
            failures += sequential_component_bound(tree, True) != pebbling_number_exact(
                size, edges, True
            )
        parallel.append({"n": n, "parallel_roots": total, "one_stage_bound_not_tight": failures})
    size, edges = sp_tree_dag(STAGE_COUNTEREXAMPLE)
    transformer = []
    for heads, layers in [(1, 12), (2, 12), (3, 12), (1, 40)]:
        n, dag = transformer_dag(layers, heads)
        transformer.append(
            {
                "heads": heads,
                "layers": layers,
                "n": n,
                "p_slide": series_block_pebbling_number(n, dag, True),
                "p_noslide": series_block_pebbling_number(n, dag, False),
            }
        )
    return {
        "census": rows,
        "parallel_roots": parallel,
        "stage_counterexample": {
            "n": size,
            "edges": edges,
            "p_slide": pebbling_number_exact(size, edges, True),
            "one_stage_bound": sequential_component_bound(STAGE_COUNTEREXAMPLE, True),
            "two_stage_bound": two_phase_component_bound(STAGE_COUNTEREXAMPLE, True),
        },
        "transformer_series_blocks": transformer,
    }


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2, sort_keys=True))
