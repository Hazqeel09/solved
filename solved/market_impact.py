"""Exact rational and numerical oracles for Newsvendor, Cournot, TWAP, and Kelly growth."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def newsvendor_critical_fractile(cu: Fraction, co: Fraction) -> Fraction:
    """Return exact critical fractile cu / (cu + co)."""
    if cu <= 0 or co <= 0:
        raise ValueError("cu and co must be positive")
    return cu / (cu + co)


def cournot_equilibrium(
    a: Fraction, b: Fraction, c: Fraction, n_firms: int
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (q_star, industry_profit, monopoly_to_cournot_ratio) for linear Cournot market."""
    if a <= c or b <= 0 or n_firms < 1:
        raise ValueError("require a > c, b > 0, and n_firms >= 1")
    n = Fraction(n_firms, 1)
    q_star = (a - c) / ((n + 1) * b)
    ind_profit = n * b * q_star * q_star
    ratio = (n + 1) ** 2 / (Fraction(4, 1) * n)
    return q_star, ind_profit, ratio


def twap_quadratic_cost(volumes: Sequence[Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    """Return (total_cost, twap_floor, excess_variance_cost) for Almgren-Chriss temporary impact."""
    if not volumes:
        raise ValueError("volumes must be nonempty")
    total_q = sum(volumes, Fraction(0, 1))
    n = Fraction(len(volumes), 1)
    u = total_q / n
    cost = sum(v * v for v in volumes)
    floor = total_q * total_q / n
    excess = sum((v - u) * (v - u) for v in volumes)
    return cost, floor, excess


def kelly_binary_growth(win_p: float, stake_f: float) -> tuple[float, float]:
    """Return (f_star, expected_log_growth) for binary even-money Kelly criterion."""
    if not (0.5 < win_p < 1.0) or not (-1.0 < stake_f < 1.0):
        raise ValueError("require 0.5 < win_p < 1 and -1 < stake_f < 1")
    f_star = 2.0 * win_p - 1.0
    growth = win_p * math.log(1.0 + stake_f) + (1.0 - win_p) * math.log(1.0 - stake_f)
    return f_star, growth
