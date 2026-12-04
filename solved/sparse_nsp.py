"""Exact rational and numerical oracles for compressed sensing NSP and RIP barriers."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def check_nsp_ratio(h: Sequence[Fraction], support_idx: Sequence[int]) -> Fraction:
    """Return exact NSP ratio ||h_S||_1 / ||h_{S^c}||_1."""
    n = len(h)
    if n == 0:
        raise ValueError("h must be nonempty")
    s_set = set(support_idx)
    if any(i < 0 or i >= n for i in s_set):
        raise ValueError("support indices out of range")
    l1_s = sum((abs(h[i]) for i in range(n) if i in s_set), Fraction(0, 1))
    l1_sc = sum((abs(h[i]) for i in range(n) if i not in s_set), Fraction(0, 1))
    if l1_sc == 0:
        raise ValueError("complement norm ||h_{S^c}||_1 must be positive")
    return l1_s / l1_sc


def robust_nsp_error_ceiling(rho: Fraction, tail_l1: Fraction) -> Fraction:
    """Return Cohen-Dahmen-DeVore robust NSP error ceiling ((1 + rho) / (1 - rho)) * 2 * tail_l1."""
    if not (0 < rho < 1) or tail_l1 < 0:
        raise ValueError("require rho in (0, 1) and tail_l1 >= 0")
    return ((Fraction(1, 1) + rho) / (Fraction(1, 1) - rho)) * Fraction(2, 1) * tail_l1


def l1_l2_ratio_check(vec: Sequence[float]) -> tuple[float, float]:
    """Return (||vec||_1, sqrt(len(vec)) * ||vec||_2)."""
    if not vec:
        raise ValueError("vec must be nonempty")
    l1 = sum(abs(v) for v in vec)
    l2 = math.sqrt(sum(v * v for v in vec))
    return l1, math.sqrt(float(len(vec))) * l2
