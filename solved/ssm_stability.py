"""Exact rational and floating-point oracles for SSM discretization stability, BIBO gain, and horizon."""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction


def discretize_scalar_decay(lam: float, dt: float) -> tuple[float, float, float]:
    """Return (ZOH exp(-lam*dt), Forward Euler 1 - lam*dt, Bilinear Tustin (1-x/2)/(1+x/2))."""
    if lam <= 0.0 or dt <= 0.0:
        raise ValueError("lam and dt must be positive")
    x = lam * dt
    return math.exp(-x), 1.0 - x, (1.0 - 0.5 * x) / (1.0 + 0.5 * x)


def ssm_bibo_gain_bound(
    a: Fraction, b: Fraction, u_max: Fraction, steps: int
) -> tuple[Fraction, Fraction]:
    """Return (finite-horizon BIBO gain |b| U (1 - |a|^T)/(1 - |a|), infinite-horizon |b| U/(1 - |a|))."""
    if abs(a) >= 1 or u_max < 0 or steps < 0:
        raise ValueError("require |a| < 1, u_max >= 0, steps >= 0")
    aa = abs(a)
    inf_gain = abs(b) * u_max / (1 - aa)
    fin_gain = inf_gain * (1 - aa**steps)
    return fin_gain, inf_gain


def ssm_memory_horizon_ceiling(decay: float, eps: float) -> tuple[float, float]:
    """Return (exact ceiling ln(1/eps)/ln(1/a), linearized upper bound ln(1/eps)/(1 - a))."""
    if not (0.0 < decay < 1.0) or not (0.0 < eps < 1.0):
        raise ValueError("decay and eps must lie strictly in (0, 1)")
    exact = math.log(1.0 / eps) / math.log(1.0 / decay)
    linear = math.log(1.0 / eps) / (1.0 - decay)
    return exact, linear


Matrix = list[list[Fraction]]


def mat_mul(a: Matrix, b: Matrix) -> Matrix:
    """Exact matrix product (rows of a times columns of b)."""
    if not a or not b or len(a[0]) != len(b):
        raise ValueError("incompatible matrix shapes")
    return [
        [sum((a[i][k] * b[k][j] for k in range(len(b))), Fraction(0)) for j in range(len(b[0]))]
        for i in range(len(a))
    ]


def mat_pow(a: Matrix, k: int) -> Matrix:
    """Exact k-th power of a square matrix (k >= 0)."""
    n = len(a)
    if k < 0 or any(len(r) != n for r in a):
        raise ValueError("require a square matrix and k >= 0")
    result = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for _ in range(k):
        result = mat_mul(result, a)
    return result


def markov_parameters(
    a: Matrix, b: Sequence[Fraction], c: Sequence[Fraction], count: int
) -> list[Fraction]:
    """Impulse response h_k = c . A^k b, k = 0..count-1, of x_t = A x_{t-1} + b u_t, y_t = c . x_t, x_0 = 0.

    h_k is the output k steps after a unit input (h_0 = c . b at the same step).
    """
    n = len(a)
    if len(b) != n or len(c) != n or count < 0:
        raise ValueError("dimension mismatch")
    out = []
    vec = list(b)
    for _ in range(count):
        out.append(sum((ci * vi for ci, vi in zip(c, vec, strict=True)), Fraction(0)))
        vec = [sum((a[i][j] * vec[j] for j in range(n)), Fraction(0)) for i in range(n)]
    return out


def hankel_matrix(h: Sequence[Fraction], rows: int, cols: int) -> Matrix:
    """Hankel matrix H[i][j] = h[i + j] (needs len(h) >= rows + cols - 1)."""
    if rows < 1 or cols < 1 or len(h) < rows + cols - 1:
        raise ValueError("not enough Markov parameters")
    return [[h[i + j] for j in range(cols)] for i in range(rows)]


def exact_rank(m: Matrix) -> int:
    """Rank over the rationals by fraction-exact Gaussian elimination."""
    work = [list(r) for r in m]
    rank = 0
    cols = len(work[0]) if work else 0
    for col in range(cols):
        pivot = next((r for r in range(rank, len(work)) if work[r][col] != 0), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        for r in range(len(work)):
            if r != rank and work[r][col] != 0:
                f = work[r][col] / work[rank][col]
                work[r] = [x - f * y for x, y in zip(work[r], work[rank], strict=True)]
        rank += 1
    return rank


def nullspace_vector(m: Matrix) -> list[Fraction] | None:
    """A nonzero rational vector v with m v = 0, or None if the columns are independent."""
    rows = [list(r) for r in m]
    ncols = len(rows[0])
    pivots: list[int] = []
    r = 0
    for col in range(ncols):
        pivot = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        lead = rows[r][col]
        rows[r] = [x / lead for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col] != 0:
                f = rows[i][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r], strict=True)]
        pivots.append(col)
        r += 1
    free = next((c for c in range(ncols) if c not in pivots), None)
    if free is None:
        return None
    v = [Fraction(0)] * ncols
    v[free] = Fraction(1)
    for row, pc in enumerate(pivots):
        v[pc] = -rows[row][free]
    return v


def controllability_matrix(a: Matrix, b: Sequence[Fraction], length: int) -> Matrix:
    """N x length matrix whose j-th column is A^j b."""
    n = len(a)
    cols = []
    vec = list(b)
    for _ in range(length):
        cols.append(vec)
        vec = [sum((a[i][j] * vec[j] for j in range(n)), Fraction(0)) for i in range(n)]
    return [[cols[j][i] for j in range(length)] for i in range(n)]


def simulate_scalar_ssm(
    a: Fraction, b: Fraction, h0: Fraction, inputs: Sequence[Fraction]
) -> Fraction:
    """Final state of h_{t+1} = a h_t + b u_t from h_0 = h0."""
    h = h0
    for u in inputs:
        h = a * h + b * u
    return h


def euler_is_stable(x: Fraction) -> bool:
    """Forward Euler factor 1 - x (x = lam*dt > 0) has modulus < 1 exactly when x < 2."""
    if x <= 0:
        raise ValueError("x must be positive")
    return abs(1 - x) < 1
