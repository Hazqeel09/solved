"""Certificate for the ``transformer-dag-pebbling`` entry.

Prints JSON with exact brute-force pebbling numbers (recomputation allowed) and one-shot
optima, each with and without sliding, for stacked pre-norm transformer DAGs, their variants
and residual chains; the census of all two-terminal series-parallel DAGs with at most nine
edges (recompute against one-shot); and a replayed two-pebble schedule for the five-vertex
series-parallel DAG on which recomputation beats every one-shot order.
"""

import json

from solved.dag_pebbling import (
    one_shot_peak,
    pebbling_schedule,
    replay_schedule,
    residual_chain_dag,
    series_parallel_dags,
    sink_pebbling_number,
    transformer_dag,
)

TRANSFORMER_CASES = [(1, 1), (2, 1), (3, 1), (4, 1), (1, 2), (2, 2), (3, 2)]
VARIANT_CASES = [(1, 1), (2, 1), (3, 1), (1, 2), (2, 2)]
SP_MAX_EDGES = 9
SP_EXAMPLE = (5, [(0, 1), (1, 2), (1, 3), (2, 3), (0, 4), (3, 4)])


def _numbers(n, edges):
    return {
        "n": n,
        "p_slide": sink_pebbling_number(n, edges, True),
        "p_noslide": sink_pebbling_number(n, edges, False),
        "one_shot_slide": one_shot_peak(n, edges, True),
        "one_shot_noslide": one_shot_peak(n, edges, False),
    }


def certificate():
    transformer = []
    for heads, layers in TRANSFORMER_CASES:
        n, edges = transformer_dag(layers, heads)
        row = {"heads": heads, "layers": layers, **_numbers(n, edges)}
        row["predicted_p_slide"] = heads + 2 if layers == 1 else heads + 3
        transformer.append(row)
    variants = []
    for norm, mlp in [(False, True), (True, False), (False, False)]:
        for heads, layers in VARIANT_CASES:
            if (norm, mlp) != (False, False) and heads > 1:
                continue
            n, edges = transformer_dag(layers, heads, norm=norm, mlp=mlp)
            variants.append(
                {"norm": norm, "mlp": mlp, "heads": heads, "layers": layers, **_numbers(n, edges)}
            )
    residual = []
    for layers in (1, 2, 3, 4):
        for path in (1, 2, 3):
            n, edges = residual_chain_dag(layers, path)
            residual.append({"layers": layers, "path_length": path, **_numbers(n, edges)})

    by_n = {}
    first_gap = None
    for n, edges in series_parallel_dags(SP_MAX_EDGES):
        row = _numbers(n, edges)
        entry = by_n.setdefault(n, {"classes": 0, "gap_slide": 0, "gap_noslide": 0})
        entry["classes"] += 1
        entry["gap_slide"] += row["p_slide"] < row["one_shot_slide"]
        entry["gap_noslide"] += row["p_noslide"] < row["one_shot_noslide"]
        if row["p_slide"] > row["one_shot_slide"] or row["p_noslide"] > row["one_shot_noslide"]:
            raise AssertionError("one-shot optimum below the pebbling number")
        if first_gap is None and row["p_slide"] < row["one_shot_slide"]:
            first_gap = (n, edges)
    census = {
        "max_edges": SP_MAX_EDGES,
        "classes": sum(v["classes"] for v in by_n.values()),
        "classes_with_recompute_gap_slide": sum(v["gap_slide"] for v in by_n.values()),
        "classes_with_recompute_gap_noslide": sum(v["gap_noslide"] for v in by_n.values()),
        "by_vertices": {str(n): by_n[n] for n in sorted(by_n)},
    }

    n, edges = SP_EXAMPLE
    k, moves = pebbling_schedule(n, edges, sliding=True)
    peak, complete = replay_schedule(n, edges, moves, sliding=True)
    example = {
        "n": n,
        "edges": [list(e) for e in edges],
        **_numbers(n, edges),
        "schedule": [list(m) for m in moves],
        "schedule_peak": peak,
        "schedule_complete": complete and peak == k,
    }
    return {
        "transformer": transformer,
        "transformer_variants": variants,
        "residual_chains": residual,
        "series_parallel_census": census,
        "series_parallel_example": example,
    }


def main():
    print(json.dumps(certificate(), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
