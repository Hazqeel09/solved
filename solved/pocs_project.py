"""Exact rational oracles for alternating projections between subspaces and convex sets.

Subspaces of Q^n are given by spanning vectors. Orthogonal projections are computed exactly with
Fractions by Gram-Schmidt without normalization. The projection onto the intersection of two
subspaces is computed independently, from a rational null space of the matrix [V | -W]. The
operator norm of P_B P_A - P_{A cap B} (the convergence factor `c` of the Lean theorem
`alt_proj_geometric_rate`) is computed with mpmath at 50 digits; that value is not a certificate.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from fractions import Fraction

from mpmath import matrix, mp

Vec = list[Fraction]


def _dot(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v, strict=True)), Fraction(0))


def _sub(u: Sequence[Fraction], v: Sequence[Fraction]) -> Vec:
    return [a - b for a, b in zip(u, v, strict=True)]


def fejer_projection_margin(
    x: Sequence[Fraction], p: Sequence[Fraction], y: Sequence[Fraction]
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (||p - y||^2, ||x - p||^2, ||x - y||^2) for a convex projection step."""
    if not (len(x) == len(p) == len(y) and len(x) > 0):
        raise ValueError("x, p, y must be non-empty vectors of equal length")
    return _dot(_sub(p, y), _sub(p, y)), _dot(_sub(x, p), _sub(x, p)), _dot(_sub(x, y), _sub(x, y))


def geometric_decay_factor(q: Fraction, steps: int) -> Fraction:
    """q^steps for 0 <= q < 1: the bound e_k <= q^k e_0 of `geometric_decay_of_step`."""
    if not (0 <= q < 1) or steps < 0:
        raise ValueError("require 0 <= q < 1 and steps >= 0")
    return q**steps


def friedrichs_contraction_factor(cos_angle: Fraction, steps: int) -> Fraction:
    """c^(2 * steps) for 0 <= c < 1 (squared-error decay of two lines at cosine c)."""
    if not (0 <= cos_angle < 1) or steps < 0:
        raise ValueError("require 0 <= cos_angle < 1 and steps >= 0")
    return cos_angle ** (2 * steps)


def relaxed_descent_coefficient(omega: Fraction) -> Fraction:
    """Relaxed projection descent coefficient omega * (2 - omega) for omega in (0, 2)."""
    if not (0 < omega < 2):
        raise ValueError("omega must lie strictly in (0, 2)")
    return omega * (2 - omega)


def orthogonal_basis(vectors: Sequence[Sequence[Fraction]]) -> list[Vec]:
    """Exact orthogonal (unnormalized) basis of the span, dropping dependent vectors."""
    basis: list[Vec] = []
    for v in vectors:
        w = list(v)
        for u in basis:
            coeff = _dot(w, u) / _dot(u, u)
            w = [a - coeff * b for a, b in zip(w, u, strict=True)]
        if any(c != 0 for c in w):
            basis.append(w)
    return basis


def project_subspace(vectors: Sequence[Sequence[Fraction]], x: Sequence[Fraction]) -> Vec:
    """Exact orthogonal projection of x onto span(vectors)."""
    if len(vectors) > 0 and any(len(v) != len(x) for v in vectors):
        raise ValueError("vectors and x must share the ambient dimension")
    out = [Fraction(0)] * len(x)
    for u in orthogonal_basis(vectors):
        coeff = _dot(x, u) / _dot(u, u)
        out = [a + coeff * b for a, b in zip(out, u, strict=True)]
    return out


def _nullspace(rows: list[list[Fraction]], ncols: int) -> list[list[Fraction]]:
    """Exact rational null space of the matrix with the given rows (Gauss-Jordan)."""
    a = [list(r) for r in rows]
    pivots: list[int] = []
    r = 0
    for c in range(ncols):
        pr = next((i for i in range(r, len(a)) if a[i][c] != 0), None)
        if pr is None:
            continue
        a[r], a[pr] = a[pr], a[r]
        pv = a[r][c]
        a[r] = [e / pv for e in a[r]]
        for i in range(len(a)):
            if i != r and a[i][c] != 0:
                f = a[i][c]
                a[i] = [e - f * g for e, g in zip(a[i], a[r], strict=True)]
        pivots.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for fc in free:
        v = [Fraction(0)] * ncols
        v[fc] = Fraction(1)
        for i, pc in enumerate(pivots):
            v[pc] = -a[i][fc]
        basis.append(v)
    return basis


def intersection_basis(
    va: Sequence[Sequence[Fraction]], vb: Sequence[Sequence[Fraction]], dim: int
) -> list[Vec]:
    """Spanning vectors of span(va) cap span(vb) in Q^dim, from the null space of [VA | -VB]."""
    if any(len(v) != dim for v in list(va) + list(vb)):
        raise ValueError("vectors must have length dim")
    p, q = len(va), len(vb)
    if p == 0 or q == 0:
        return []
    rows = [[va[j][i] for j in range(p)] + [-vb[j][i] for j in range(q)] for i in range(dim)]
    out: list[Vec] = []
    for nv in _nullspace(rows, p + q):
        out.append([sum((nv[j] * va[j][i] for j in range(p)), Fraction(0)) for i in range(dim)])
    return out


def alternating_iterate(
    va: Sequence[Sequence[Fraction]],
    vb: Sequence[Sequence[Fraction]],
    x: Sequence[Fraction],
    steps: int,
) -> Vec:
    """x_k with x_0 = x and x_{k+1} = P_B P_A x_k (exact)."""
    if steps < 0:
        raise ValueError("steps must be nonnegative")
    cur = list(x)
    for _ in range(steps):
        cur = project_subspace(vb, project_subspace(va, cur))
    return cur


@mp.workdps(50)
def convergence_factor(
    va: Sequence[Sequence[Fraction]], vb: Sequence[Sequence[Fraction]], dim: int
) -> object:
    """Operator norm of P_B P_A - P_{A cap B} (mpmath, 50 digits; not a certificate)."""
    inter = intersection_basis(va, vb, dim)
    cols = []
    for i in range(dim):
        e = [Fraction(int(j == i)) for j in range(dim)]
        pa = project_subspace(va, e)
        pb = project_subspace(vb, pa)
        pm = project_subspace(inter, e)
        cols.append([pb[j] - pm[j] for j in range(dim)])
    t = matrix(dim, dim)
    for i in range(dim):
        for j in range(dim):
            t[j, i] = mp.mpf(cols[i][j].numerator) / mp.mpf(cols[i][j].denominator)
    ttt = t.T * t
    eigs = mp.eigsy(ttt, eigvals_only=True)
    return mp.sqrt(max(max(eigs), mp.mpf(0)))


def box_projection(lo: Sequence[Fraction], hi: Sequence[Fraction], x: Sequence[Fraction]) -> Vec:
    """Exact nearest point of the box prod [lo_i, hi_i] (coordinatewise clamp)."""
    if not (len(lo) == len(hi) == len(x)) or any(a > b for a, b in zip(lo, hi, strict=True)):
        raise ValueError("require lo <= hi coordinatewise and equal lengths")
    return [min(max(c, a), b) for a, b, c in zip(lo, hi, x, strict=True)]


def alternating_gap_sequence(
    proj_a: Callable[[Sequence[Fraction]], Vec],
    proj_b: Callable[[Sequence[Fraction]], Vec],
    b0: Sequence[Fraction],
    steps: int,
) -> list[Fraction]:
    """Squared gaps ||a_k - b_k||^2 for a_k = P_A b_k, b_{k+1} = P_B a_k, k = 0..steps."""
    if steps < 0:
        raise ValueError("steps must be nonnegative")
    b = list(b0)
    gaps = []
    for _ in range(steps + 1):
        a = proj_a(b)
        b = proj_b(a)
        gaps.append(_dot(_sub(a, b), _sub(a, b)))
    return gaps
