"""Exact oracles for the newsvendor, Cournot, quadratic-cost schedule, and Kelly facts.

Textbook sources: Arrow, Harris and Marschak (1951) for the newsvendor; Cournot (1838); Almgren and
Chriss (2001) for the equal-split quadratic-impact schedule; Kelly (1956). Nothing here claims any
market performance; these are arithmetic and optimisation facts.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def newsvendor_critical_fractile(cu: Fraction, co: Fraction) -> Fraction:
    """Return the critical ratio cu / (cu + co) for underage cost cu > 0 and overage cost co > 0."""
    if cu <= 0 or co <= 0:
        raise ValueError("cu and co must be positive")
    return cu / (cu + co)


def _check_pmf(pmf: Sequence[Fraction]) -> None:
    if not pmf or any(w < 0 for w in pmf) or sum(pmf, Fraction(0)) != 1:
        raise ValueError("pmf must be nonempty, nonnegative, and sum to 1")


def newsvendor_expected_profit(
    pmf: Sequence[Fraction], price: Fraction, cost: Fraction, q: int
) -> Fraction:
    """Return E[price * min(D, q) - cost * q] for demand D with P(D = d) = pmf[d], zero salvage."""
    _check_pmf(pmf)
    if q < 0:
        raise ValueError("order quantity must be nonnegative")
    return sum(
        (w * (price * min(d, q) - cost * q) for d, w in enumerate(pmf)),
        Fraction(0),
    )


def newsvendor_optimal_order(pmf: Sequence[Fraction], price: Fraction, cost: Fraction) -> int:
    """Return the smallest q with F(q) >= (price - cost) / price (critical-fractile rule).

    Requires price > 0. When price <= cost the ratio is <= 0 and the rule returns 0.
    """
    _check_pmf(pmf)
    if price <= 0:
        raise ValueError("price must be positive")
    ratio = (price - cost) / price
    cdf = Fraction(0)
    for q, w in enumerate(pmf):
        cdf += w
        if cdf >= ratio:
            return q
    return len(pmf) - 1  # pragma: no cover  (unreachable: the cdf reaches 1 >= ratio)


def _solve_linear(matrix: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    """Exact Gaussian elimination for a nonsingular square system."""
    n = len(rhs)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(matrix)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("singular system")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = 1 / aug[col][col]
        aug[col] = [v * inv for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [a - factor * b for a, b in zip(aug[r], aug[col])]
    return [aug[i][n] for i in range(n)]


def cournot_equilibrium(
    a: Fraction, b: Fraction, c: Fraction, n_firms: int
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (q_star, industry_profit, monopoly_to_cournot_ratio) for linear Cournot.

    Inverse demand P(Q) = a - b Q, constant marginal cost c < a, n_firms >= 1 symmetric firms.
    """
    if a <= c or b <= 0 or n_firms < 1:
        raise ValueError("require a > c, b > 0, and n_firms >= 1")
    n = Fraction(n_firms, 1)
    q_star = (a - c) / ((n + 1) * b)
    ind_profit = n * b * q_star * q_star
    ratio = (n + 1) ** 2 / (Fraction(4, 1) * n)
    return q_star, ind_profit, ratio


def cournot_first_order_solution(
    a: Fraction, b: Fraction, c: Fraction, n_firms: int
) -> list[Fraction]:
    """Solve the n_firms first-order conditions a - c - b*(Q + q_i) = 0 by Gaussian elimination.

    Independent of the closed form: used as an oracle for `cournot_equilibrium`.
    """
    if a <= c or b <= 0 or n_firms < 1:
        raise ValueError("require a > c, b > 0, and n_firms >= 1")
    matrix = [[b * (2 if i == j else 1) for j in range(n_firms)] for i in range(n_firms)]
    return _solve_linear(matrix, [a - c] * n_firms)


def twap_quadratic_cost(volumes: Sequence[Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    """Return (total_cost, equal_split_floor, excess) with total = floor + excess.

    cost = sum v_i^2 (quadratic temporary-impact cost, unit coefficient), floor = Q^2/n,
    excess = sum (v_i - Q/n)^2; the floor is attained exactly by the equal split.
    """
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
    """Return (f_star, g(stake_f)) for even-money binary Kelly; float, non-certificate."""
    if not (0.5 < win_p < 1.0) or not (-1.0 < stake_f < 1.0):
        raise ValueError("require 0.5 < win_p < 1 and -1 < stake_f < 1")
    f_star = 2.0 * win_p - 1.0
    growth = win_p * math.log(1.0 + stake_f) + (1.0 - win_p) * math.log(1.0 - stake_f)
    return f_star, growth


def kelly_growth_derivative(win_p: Fraction, stake_f: Fraction) -> Fraction:
    """Return the exact derivative g'(f) = p/(1+f) - (1-p)/(1-f) of the log-growth rate."""
    if not (Fraction(1, 2) < win_p < 1) or not (-1 < stake_f < 1):
        raise ValueError("require 1/2 < win_p < 1 and -1 < stake_f < 1")
    return win_p / (1 + stake_f) - (1 - win_p) / (1 - stake_f)
