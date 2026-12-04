"""Exact rational and numerical oracles for taped DAG pebbling and Griewank checkpointing."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def strahler_complete_binary(height: int) -> int:
    """Return Sethi-Ullman / Strahler pebble count for a complete binary tree of height h."""
    if height < 0:
        raise ValueError("height must be nonnegative")
    if height == 0:
        return 1
    sub = strahler_complete_binary(height - 1)
    return max(sub, sub) + 1


def cut_memory_lower_bound(sizes: Sequence[Fraction]) -> tuple[Fraction, Fraction]:
    """Return (min_item_bound = len * min, exact_cut_sum) for live buffer sizes."""
    if not sizes:
        raise ValueError("sizes must be nonempty")
    if any(s <= 0 for s in sizes):
        raise ValueError("all sizes must be positive")
    return Fraction(len(sizes), 1) * min(sizes), sum(sizes, Fraction(0, 1))


def griewank_cost(total_steps: float, checkpoints: float) -> tuple[float, float]:
    """Return (cost = M + T/M, optimal_floor = 2*sqrt(T))."""
    if total_steps <= 0.0 or checkpoints <= 0.0:
        raise ValueError("total_steps and checkpoints must be positive")
    return checkpoints + total_steps / checkpoints, 2.0 * math.sqrt(total_steps)


def copy_discard_occupancy(initial: int, allocs: int, copies: int, discards: int) -> int:
    """Return exact net live slot count L0 + n_alloc + n_copy - n_disc."""
    if min(initial, allocs, copies, discards) < 0:
        raise ValueError("counts must be nonnegative")
    return initial + allocs + copies - discards
