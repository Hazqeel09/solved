"""Exact oracles for finite zero-sum games: saddle certificates, equilibrium search, replicator.

References: von Neumann (1928) for the minimax theorem; Nash (1950); Taylor and Jonker (1978) for
the replicator equation; Hofbauer and Sigmund (1998) for zero-sum bimatrix games (no section pinpoint verified).
"""

from __future__ import annotations

import itertools
from fractions import Fraction
from typing import Sequence

Matrix = Sequence[Sequence[Fraction]]
Vec = Sequence[Fraction]


def _validate_matrix(a: Matrix) -> None:
    if not a or not a[0] or any(len(row) != len(a[0]) for row in a):
        raise ValueError("payoff matrix must be nonempty and rectangular")


def _validate_mix(x: Vec, size: int) -> None:
    if len(x) != size or any(v < 0 for v in x) or sum(x, Fraction(0)) != 1:
        raise ValueError("mixed strategy must be a probability vector of the right length")


def payoff(a: Matrix, x: Vec, y: Vec) -> Fraction:
    """Return the row player's expected payoff x^T A y."""
    _validate_matrix(a)
    _validate_mix(x, len(a))
    _validate_mix(y, len(a[0]))
    return sum(
        (x[i] * a[i][j] * y[j] for i in range(len(a)) for j in range(len(a[0]))), Fraction(0)
    )


def best_responses(a: Matrix, x: Vec, y: Vec) -> tuple[Fraction, Fraction]:
    """Return (max_i (A y)_i, min_j (x^T A)_j), the two unilateral best-response values."""
    _validate_matrix(a)
    _validate_mix(x, len(a))
    _validate_mix(y, len(a[0]))
    row_best = max(sum((a[i][j] * y[j] for j in range(len(y))), Fraction(0)) for i in range(len(a)))
    col_best = min(sum((x[i] * a[i][j] for i in range(len(x))), Fraction(0)) for j in range(len(y)))
    return row_best, col_best


def exploitability(a: Matrix, x: Vec, y: Vec) -> Fraction:
    """Return max_i (A y)_i - min_j (x^T A)_j >= 0; it is 0 exactly at saddle points."""
    row_best, col_best = best_responses(a, x, y)
    return row_best - col_best


def saddle_value(a: Matrix, x: Vec, y: Vec) -> Fraction:
    """Return the game value if (x, y) is a saddle point, else raise ValueError."""
    if exploitability(a, x, y) != 0:
        raise ValueError("profile is not a saddle point")
    return payoff(a, x, y)


def _solve_square(m: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction] | None:
    """Gaussian elimination; return the unique solution or None if singular."""
    n = len(rhs)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(m)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = 1 / aug[col][col]
        aug[col] = [v * inv for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [u - f * w for u, w in zip(aug[r], aug[col])]
    return [aug[i][n] for i in range(n)]


def solve_zero_sum_by_support_enumeration(
    a: Matrix,
) -> tuple[list[Fraction], list[Fraction], Fraction]:
    """Find an exact saddle point by enumerating equal-size supports and solving the
    equalisation equations; every returned candidate is certified by `saddle_value`.

    This is an independent oracle for von Neumann's theorem on small games. It raises
    ValueError if no support pair with a nonsingular system yields a saddle point (possible only
    for degenerate games); it never returns an uncertified answer.
    """
    _validate_matrix(a)
    m, n = len(a), len(a[0])
    for k in range(1, min(m, n) + 1):
        for rows in itertools.combinations(range(m), k):
            for cols in itertools.combinations(range(n), k):
                # Unknowns: x_rows (k), v ; equations: sum_i x_i a[i][j] = v for j in cols,
                # sum x = 1.
                mx = [[a[i][j] for i in rows] + [Fraction(-1)] for j in cols]
                mx.append([Fraction(1)] * k + [Fraction(0)])
                sx = _solve_square(mx, [Fraction(0)] * k + [Fraction(1)])
                # Unknowns: y_cols (k), v ; equations: sum_j a[i][j] y_j = v for i in rows.
                my = [[a[i][j] for j in cols] + [Fraction(-1)] for i in rows]
                my.append([Fraction(1)] * k + [Fraction(0)])
                sy = _solve_square(my, [Fraction(0)] * k + [Fraction(1)])
                if sx is None or sy is None:
                    continue
                if any(v < 0 for v in sx[:k]) or any(v < 0 for v in sy[:k]):
                    continue
                x = [Fraction(0)] * m
                y = [Fraction(0)] * n
                for idx, i in enumerate(rows):
                    x[i] = sx[idx]
                for idx, j in enumerate(cols):
                    y[j] = sy[idx]
                if exploitability(a, x, y) == 0:
                    return x, y, payoff(a, x, y)
    raise ValueError("no saddle point found by support enumeration (degenerate game)")


def weak_minimax_gap(a: Matrix) -> Fraction:
    """Return min_j max_i a[i][j] - max_i min_j a[i][j] for the pure-strategy game.

    The row player maximises. The gap is always >= 0 (weak minimax inequality) and can be
    positive (matching pennies); mixed strategies close it (von Neumann).
    """
    _validate_matrix(a)
    maximin = max(min(row) for row in a)
    minimax = min(max(a[i][j] for i in range(len(a))) for j in range(len(a[0])))
    return minimax - maximin


def rps_payoff(
    p: tuple[Fraction, Fraction, Fraction], q: tuple[Fraction, Fraction, Fraction]
) -> Fraction:
    """Compute expected zero-sum Rock-Paper-Scissors payoff for row p vs column q."""
    p1, p2, p3 = p
    q1, q2, q3 = q
    return p1 * (q3 - q2) + p2 * (q1 - q3) + p3 * (q2 - q1)


def two_by_two_saddle(
    a: Fraction, b: Fraction, c: Fraction, d: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return exact mixed saddle (p_star, q_star, v_star) for [[a, -b], [-c, d]], entries > 0."""
    if min(a, b, c, d) <= 0:
        raise ValueError("all entries a, b, c, d must be positive")
    denom = a + b + c + d
    return (c + d) / denom, (b + d) / denom, (a * d - b * c) / denom


def replicator_kl_derivative(a: Matrix, xs: Vec, ys: Vec, x: Vec, y: Vec) -> Fraction:
    """Return d/dt [KL(xs || x) + KL(ys || y)] along the zero-sum replicator flow
    x_i' = x_i ((A y)_i - x^T A y), y_j' = y_j (x^T A y - (x^T A)_j), at interior points.

    Computed directly from KL'(c || u) = -sum_i c_i u_i'/u_i, without using any equilibrium
    simplification. Requires strictly positive x, y, xs, ys.
    """
    _validate_matrix(a)
    for v, size in ((xs, len(a)), (x, len(a)), (ys, len(a[0])), (y, len(a[0]))):
        _validate_mix(v, size)
        if any(t <= 0 for t in v):
            raise ValueError("interior (strictly positive) strategies required")
    m, n = len(a), len(a[0])
    p_val = payoff(a, x, y)
    total = Fraction(0)
    for i in range(m):
        grow = sum((a[i][j] * y[j] for j in range(n)), Fraction(0)) - p_val
        total -= xs[i] * grow  # x_i'/x_i = grow
    for j in range(n):
        grow = p_val - sum((x[i] * a[i][j] for i in range(m)), Fraction(0))
        total -= ys[j] * grow
    return total
