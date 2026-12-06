"""Certificate for the seven-vertex DAG whose pebbling number exceeds max_r b_r + 1.

Prints JSON: pebbling numbers (both conventions), the exact count of rule behaviours in the
whole of Definition 1 and the maximum of b_r over them, the same without empty enablers, and
a replayed optimal schedule. The full enumeration (728,271 behaviours) is split over processes.
"""

import json
from multiprocessing import Pool

from solved.dag_pebbling import (
    max_boundary_complexity,
    pebbling_number,
    pebbling_schedule,
    replay_schedule,
    top_boundary_complexity,
)

N = 7
EDGES = [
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
PARTS = 8


def _job(index):
    return max_boundary_complexity(N, EDGES, True, (index, PARTS))


def certificate():
    with Pool(PARTS) as pool:
        parts = pool.map(_job, range(PARTS))
    best = max(b for b, _ in parts)
    total = sum(c for _, c in parts)
    reduced = max_boundary_complexity(N, EDGES, False)
    k, moves = pebbling_schedule(N, EDGES)
    peak, complete = replay_schedule(N, EDGES, moves)
    return {
        "n": N,
        "edges": [list(e) for e in EDGES],
        "pebbling_number": pebbling_number(N, EDGES),
        "pebbling_number_sliding": pebbling_number(N, EDGES, True),
        "max_boundary_complexity_full_definition_1": best,
        "rule_behaviours_full_definition_1": total,
        "max_boundary_complexity_without_empty_enablers": reduced[0],
        "rule_behaviours_without_empty_enablers": reduced[1],
        "top_rule_boundary_complexity": top_boundary_complexity(N, EDGES),
        "schedule": [list(m) for m in moves],
        "schedule_peak": peak,
        "schedule_complete": complete and peak == k,
    }


def main():
    print(json.dumps(certificate(), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
