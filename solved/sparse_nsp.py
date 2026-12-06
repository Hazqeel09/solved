"""Exact oracles for sparse recovery with an explicit sensing matrix ``A``.

Everything certificate-like uses ``fractions.Fraction``: kernel/rank by Gaussian elimination,
spark by brute force over column subsets, the restricted isometry property by exact positive
semidefiniteness (all principal minors) of ``(1 +/- delta) I - / + Gram`` on every support, and
``l1`` minimisation over a one-dimensional affine solution set by its breakpoints.
"""

from __future__ import annotations

import math
from fractions import Fraction
from itertools import combinations, product
from typing import Sequence

Matrix = Sequence[Sequence[Fraction]]


def _shape(A: Matrix) -> tuple[int, int]:
    if not A or not A[0]:
        raise ValueError("A must be a nonempty matrix")
    n = len(A[0])
    if any(len(r) != n for r in A):
        raise ValueError("ragged matrix")
    return len(A), n


def mat_vec(A: Matrix, x: Sequence[Fraction]) -> list[Fraction]:
    """Exact ``A x``."""
    _, n = _shape(A)
    if len(x) != n:
        raise ValueError("dimension mismatch")
    return [sum((Fraction(a) * b for a, b in zip(row, x)), Fraction(0)) for row in A]


def support(x: Sequence[Fraction]) -> list[int]:
    """Indices where ``x`` is nonzero."""
    return [i for i, v in enumerate(x) if v != 0]


def l1_norm(x: Sequence[Fraction]) -> Fraction:
    """``sum |x_i|``."""
    return sum((abs(Fraction(v)) for v in x), Fraction(0))


def nullspace(A: Matrix) -> list[list[Fraction]]:
    """Exact basis of ``ker A`` by reduced row echelon form."""
    m, n = _shape(A)
    M = [[Fraction(v) for v in row] for row in A]
    pivots: list[int] = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        M[r] = [v / M[r][c] for v in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
        if r == m:
            break
    free = [c for c in range(n) if c not in pivots]
    basis = []
    for fc in free:
        v = [Fraction(0)] * n
        v[fc] = Fraction(1)
        for row, pc in zip(M, pivots):
            v[pc] = -row[fc]
        basis.append(v)
    return basis


def rank(A: Matrix) -> int:
    """Exact rank."""
    _, n = _shape(A)
    return n - len(nullspace(A))


def spark(A: Matrix) -> int | None:
    """Smallest number of linearly dependent columns (``None`` if all columns are independent)."""
    m, n = _shape(A)
    for k in range(1, n + 1):
        for cols in combinations(range(n), k):
            sub = [[A[i][j] for j in cols] for i in range(m)]
            if rank(sub) < k:
                return k
    return None


def l0_unique(A: Matrix, s: int) -> bool:
    """True iff every ``s``-sparse vector is determined by ``A x``, i.e. ``spark(A) > 2 s``."""
    if s < 0:
        raise ValueError("s must be nonnegative")
    k = spark(A)
    return k is None or k > 2 * s


def grid_collision_free(A: Matrix, s: int, bound: int) -> bool:
    """Brute-force oracle: are ``A x`` distinct over all ``s``-sparse integer ``x`` in ``[-bound, bound]``?"""
    _, n = _shape(A)
    seen: dict[tuple[Fraction, ...], tuple[int, ...]] = {}
    vals = [v for v in range(-bound, bound + 1)]
    for x in product(vals, repeat=n):
        if sum(1 for v in x if v != 0) > s:
            continue
        key = tuple(mat_vec(A, [Fraction(v) for v in x]))
        if key in seen and seen[key] != x:
            return False
        seen[key] = x
    return True


def _is_psd(M: list[list[Fraction]]) -> bool:
    """Exact PSD test: every principal minor is nonnegative."""
    n = len(M)
    for k in range(1, n + 1):
        for idx in combinations(range(n), k):
            if _det([[M[i][j] for j in idx] for i in idx]) < 0:
                return False
    return True


def _det(M: list[list[Fraction]]) -> Fraction:
    n = len(M)
    M = [row[:] for row in M]
    det = Fraction(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = -det
        det *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return det


def rip_holds(A: Matrix, s: int, delta: Fraction) -> bool:
    """Exact RIP of order ``s``: ``(1-d)|z|^2 <= |Az|^2 <= (1+d)|z|^2`` for all ``s``-sparse ``z``."""
    m, n = _shape(A)
    if s < 0 or delta < 0:
        raise ValueError("require s >= 0 and delta >= 0")
    for k in range(1, min(s, n) + 1):
        for cols in combinations(range(n), k):
            G = [
                [sum((Fraction(A[r][a]) * A[r][b] for r in range(m)), Fraction(0)) for b in cols]
                for a in cols
            ]
            hi = [[(1 + delta) * (i == j) - G[i][j] for j in range(k)] for i in range(k)]
            lo = [[G[i][j] - (1 - delta) * (i == j) for j in range(k)] for i in range(k)]
            if not (_is_psd(hi) and _is_psd(lo)):
                return False
    return True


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


def nsp_holds_strict(h: Sequence[Fraction], s: int) -> bool:
    """Strict NSP of order ``s`` for the single vector ``h``: ``||h_S||_1 < ||h_{S^c}||_1`` for
    every ``|S| <= s`` (``h != 0``)."""
    n = len(h)
    if not 0 <= s <= n or all(v == 0 for v in h):
        raise ValueError("require 0 <= s <= len(h) and h != 0")
    total = l1_norm(h)
    return all(
        2 * sum((abs(h[i]) for i in S), Fraction(0)) < total for S in combinations(range(n), s)
    )


def worst_nsp_ratio(h: Sequence[Fraction], s: int) -> Fraction | None:
    """``max_{|S| <= s} ||h_S||_1 / ||h_{S^c}||_1``; ``None`` if some complement is zero (ratio is
    infinite).  Attained by the ``s`` largest entries."""
    n = len(h)
    if not 0 <= s <= n or all(v == 0 for v in h):
        raise ValueError("require 0 <= s <= len(h) and h != 0")
    total = l1_norm(h)
    top = sum(sorted((abs(v) for v in h), reverse=True)[:s], Fraction(0))
    if top == total:
        return None
    return top / (total - top)


def l1_minimizers_on_line(
    x: Sequence[Fraction], v: Sequence[Fraction]
) -> tuple[Fraction, list[Fraction]]:
    """Minimise ``f(t) = ||x + t v||_1`` exactly; return (min value, minimising breakpoints).

    ``f`` is convex piecewise linear and coercive (``v != 0``), so a minimiser lies at a breakpoint
    ``t = -x_i / v_i``; all minimising breakpoints are returned.
    """
    if len(x) != len(v) or all(c == 0 for c in v):
        raise ValueError("need v != 0 and equal lengths")
    bps = sorted({-xi / vi for xi, vi in zip(x, v) if vi != 0})
    vals = [(l1_norm([a + t * b for a, b in zip(x, v)]), t) for t in bps]
    best = min(val for val, _ in vals)
    return best, [t for val, t in vals if val == best]


def is_unique_l1_minimizer_on_line(x: Sequence[Fraction], v: Sequence[Fraction]) -> bool:
    """Is ``x`` the unique ``l1`` minimiser of ``{x + t v}``?  (True iff ``f(t) > f(0)`` at every
    breakpoint ``t != 0``.)"""
    f0 = l1_norm(x)
    for xi, vi in zip(x, v):
        if vi != 0:
            t = -xi / vi
            if t != 0 and l1_norm([a + t * b for a, b in zip(x, v)]) <= f0:
                return False
    return True


def robust_nsp_error_ceiling(rho: Fraction, tail_l1: Fraction) -> Fraction:
    """Return the Cohen-Dahmen-DeVore bound ((1 + rho) / (1 - rho)) * 2 * tail_l1."""
    if not (0 <= rho < 1) or tail_l1 < 0:
        raise ValueError("require rho in [0, 1) and tail_l1 >= 0")
    return ((Fraction(1, 1) + rho) / (Fraction(1, 1) - rho)) * Fraction(2, 1) * tail_l1


def l1_l2_ratio_check(vec: Sequence[float]) -> tuple[float, float]:
    """Return (||vec||_1, sqrt(len(vec)) * ||vec||_2) (floats)."""
    if not vec:
        raise ValueError("vec must be nonempty")
    l1 = sum(abs(v) for v in vec)
    l2 = math.sqrt(sum(v * v for v in vec))
    return l1, math.sqrt(float(len(vec))) * l2
