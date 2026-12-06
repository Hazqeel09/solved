"""Exact rational and numerical certificates for optimal transport and score blindness.

Covers Kantorovich weak duality and complementary slackness, Sinkhorn entropic
regularization bias sandwiches, Gibbs-kernel KL optimality, Wasserstein-TV metric
sandwiches, and exact non-asymptotic Gaussian-mixture score-matching blindness.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence


@dataclass(frozen=True)
class KantorovichCertificate:
    """Exact rational primal-dual Kantorovich comparison."""

    primal_cost: Fraction
    dual_value: Fraction
    duality_gap: Fraction
    complementary_slackness_holds: bool


def _as_fraction(x: int | Fraction) -> Fraction:
    if isinstance(x, bool):
        raise TypeError("boolean is not a valid numeric value")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    raise TypeError(f"expected int or Fraction, got {type(x).__name__}")


def kantorovich_duality_certificate_exact(
    a: Sequence[int | Fraction],
    b: Sequence[int | Fraction],
    cost: Sequence[Sequence[int | Fraction]],
    coupling: Sequence[Sequence[int | Fraction]],
    u: Sequence[int | Fraction],
    v: Sequence[int | Fraction],
) -> KantorovichCertificate:
    """Verify primal coupling, dual feasibility `u_i + v_j <= C_{ij}`, and exact gap."""
    m, n = len(a), len(b)
    if m == 0 or n == 0:
        raise ValueError("marginals must be non-empty")
    if len(u) != m or len(v) != n:
        raise ValueError("dual potential dimensions must match marginals")
    a_f = [_as_fraction(x) for x in a]
    b_f = [_as_fraction(x) for x in b]
    u_f = [_as_fraction(x) for x in u]
    v_f = [_as_fraction(x) for x in v]
    c_mat = [[_as_fraction(x) for x in row] for row in cost]
    pi = [[_as_fraction(x) for x in row] for row in coupling]
    if len(c_mat) != m or any(len(row) != n for row in c_mat):
        raise ValueError("cost matrix shape mismatch")
    if len(pi) != m or any(len(row) != n for row in pi):
        raise ValueError("coupling shape mismatch")
    if any(pi[i][j] < 0 for i in range(m) for j in range(n)):
        raise ValueError("coupling entries must be non-negative")
    for i in range(m):
        if sum((pi[i][j] for j in range(n)), Fraction(0)) != a_f[i]:
            raise ValueError(f"row marginal mismatch at row {i}")
    for j in range(n):
        if sum((pi[i][j] for i in range(m)), Fraction(0)) != b_f[j]:
            raise ValueError(f"column marginal mismatch at col {j}")
    for i in range(m):
        for j in range(n):
            if u_f[i] + v_f[j] > c_mat[i][j]:
                raise ValueError(f"dual infeasibility at ({i}, {j})")
    primal = sum((pi[i][j] * c_mat[i][j] for i in range(m) for j in range(n)), Fraction(0))
    dual = sum((a_f[i] * u_f[i] for i in range(m)), Fraction(0)) + sum(
        (b_f[j] * v_f[j] for j in range(n)), Fraction(0)
    )
    cs_ok = all(u_f[i] + v_f[j] == c_mat[i][j] for i in range(m) for j in range(n) if pi[i][j] > 0)
    return KantorovichCertificate(
        primal_cost=primal,
        dual_value=dual,
        duality_gap=primal - dual,
        complementary_slackness_holds=cs_ok,
    )


def sinkhorn_entropic_sandwich_numeric(
    a: Sequence[float],
    b: Sequence[float],
    cost: Sequence[Sequence[float]],
    coupling: Sequence[Sequence[float]],
    eps: float,
) -> tuple[float, float, float, float]:
    """Return `(raw_cost, entropic_cost, upper_sandwich, mutual_info)`."""
    if eps < 0.0:
        raise ValueError("eps must be non-negative")
    m, n = len(a), len(b)
    if m == 0 or n == 0 or any(x <= 0.0 for x in a) or any(y <= 0.0 for y in b):
        raise ValueError("marginals must be strictly positive")
    h_a = -sum(x * math.log(x) for x in a)
    h_b = -sum(y * math.log(y) for y in b)
    raw = sum(coupling[i][j] * cost[i][j] for i in range(m) for j in range(n))
    mi = 0.0
    for i in range(m):
        for j in range(n):
            pij = coupling[i][j]
            if pij < 0.0:
                raise ValueError("coupling entries must be non-negative")
            if pij > 0.0:
                mi += pij * math.log(pij / (a[i] * b[j]))
    entropic = raw + eps * mi
    upper = raw + eps * min(h_a, h_b)
    return raw, entropic, upper, mi


def total_variation_exact(a: Sequence[int | Fraction], b: Sequence[int | Fraction]) -> Fraction:
    """Return exact rational total variation distance `(1/2) sum_i |a_i - b_i|`."""
    if not a or len(a) != len(b):
        raise ValueError("distributions must be non-empty and have equal length")
    a_f = [_as_fraction(x) for x in a]
    b_f = [_as_fraction(x) for x in b]
    if any(x < 0 for x in a_f) or any(y < 0 for y in b_f):
        raise ValueError("probabilities must be non-negative")
    if sum(a_f, Fraction(0)) != 1 or sum(b_f, Fraction(0)) != 1:
        raise ValueError("distributions must sum to 1")
    return sum((abs(x - y) for x, y in zip(a_f, b_f)), Fraction(0)) / 2


def maximal_overlap_coupling_exact(
    a: Sequence[int | Fraction], b: Sequence[int | Fraction]
) -> list[list[Fraction]]:
    """Construct exact rational maximal-overlap coupling achieving `W_1 <= D_max * TV`."""
    tv = total_variation_exact(a, b)
    a_f = [_as_fraction(x) for x in a]
    b_f = [_as_fraction(x) for x in b]
    n = len(a_f)
    if tv == 0:
        return [[a_f[i] if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    pos = [max(Fraction(0), a_f[i] - b_f[i]) for i in range(n)]
    neg = [max(Fraction(0), b_f[j] - a_f[j]) for j in range(n)]
    return [
        [
            (min(a_f[i], b_f[i]) if i == j else Fraction(0)) + (pos[i] * neg[j]) / tv
            for j in range(n)
        ]
        for i in range(n)
    ]


def score_mode_blindness_bound(
    w: float, w_prime: float, mu: float, x: float
) -> tuple[float, float, float]:
    """Return `(exact_fisher_integrand, pointwise_upper_envelope, integrated_fisher_ceiling)`
    for two 1D unit-variance Gaussian mixtures `w N(-mu, 1) + (1 - w) N(+mu, 1)`."""
    if not (0.0 < w < 1.0 and 0.0 < w_prime < 1.0):
        raise ValueError("mixture weights must lie in (0, 1)")
    phi = math.exp(-(x * x) / 2.0) / math.sqrt(2.0 * math.pi)
    a_val = (1.0 - w) * math.exp(mu * x) + w * math.exp(-mu * x)
    a_prime = (1.0 - w_prime) * math.exp(mu * x) + w_prime * math.exp(-mu * x)
    p_w = phi * math.exp(-(mu * mu) / 2.0) * a_val
    score_diff = 2.0 * mu * (w_prime - w) / (a_val * a_prime)
    integrand = p_w * score_diff * score_diff
    prefactor = (mu * mu * (w_prime - w) ** 2) / (
        2.0 * math.sqrt(w * (1.0 - w)) * (w_prime * (1.0 - w_prime))
    )
    integrated_ceiling = prefactor * math.exp(-(mu * mu) / 2.0)
    return integrand, integrated_ceiling * phi, integrated_ceiling


# ---------------------------------------------------------------------------
# Exact finite transport LP (vertex enumeration), exact Sinkhorn scaling steps
# ---------------------------------------------------------------------------


def _solve_linear_exact(
    mat: Sequence[Sequence[Fraction]], rhs: Sequence[Fraction]
) -> list[Fraction] | None:
    """Solve `mat x = rhs` exactly when the solution is unique and exists, else return None."""
    rows = len(mat)
    cols = len(mat[0]) if rows else 0
    aug = [list(r) + [b] for r, b in zip(mat, rhs)]
    pivots: list[int] = []
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if aug[i][c] != 0), None)
        if piv is None:
            return None  # a free column: not unique
        aug[r], aug[piv] = aug[piv], aug[r]
        inv = 1 / aug[r][c]
        aug[r] = [v * inv for v in aug[r]]
        for i in range(rows):
            if i != r and aug[i][c] != 0:
                f = aug[i][c]
                aug[i] = [vi - f * vr for vi, vr in zip(aug[i], aug[r])]
        pivots.append(c)
        r += 1
    if any(aug[i][cols] != 0 for i in range(r, rows)):
        return None  # inconsistent
    return [aug[i][cols] for i in range(cols)]


def _validate_ot_inputs(a, b, cost):
    a_f = [_as_fraction(x) for x in a]
    b_f = [_as_fraction(x) for x in b]
    c_f = [[_as_fraction(x) for x in row] for row in cost]
    m, n = len(a_f), len(b_f)
    if m == 0 or n == 0:
        raise ValueError("marginals must be non-empty")
    if any(x < 0 for x in a_f) or any(y < 0 for y in b_f):
        raise ValueError("marginals must be non-negative")
    if sum(a_f, Fraction(0)) != sum(b_f, Fraction(0)):
        raise ValueError("marginals must have equal total mass")
    if len(c_f) != m or any(len(row) != n for row in c_f):
        raise ValueError("cost matrix shape mismatch")
    return a_f, b_f, c_f


def transport_lp_exact(
    a: Sequence[int | Fraction],
    b: Sequence[int | Fraction],
    cost: Sequence[Sequence[int | Fraction]],
) -> tuple[Fraction, list[list[Fraction]]]:
    """Exact optimum of the transport LP by enumerating basic feasible solutions.

    Every vertex of the transport polytope has a support of at most `m + n - 1` cells, so the
    minimum of the linear objective over the (bounded) polytope is attained at a basic solution
    obtained by solving the marginal equations on a support of exactly `m + n - 1` cells (cells
    not in the support are 0).  Intended for small `m, n` (an independent oracle, not an
    efficient solver).
    """
    a_f, b_f, c_f = _validate_ot_inputs(a, b, cost)
    m, n = len(a_f), len(b_f)
    cells = [(i, j) for i in range(m) for j in range(n)]
    k = m + n - 1
    best: tuple[Fraction, list[list[Fraction]]] | None = None
    for support in itertools.combinations(cells, k):
        rows = []
        rhs = []
        for i in range(m):
            rows.append([Fraction(int(c[0] == i)) for c in support])
            rhs.append(a_f[i])
        for j in range(n):
            rows.append([Fraction(int(c[1] == j)) for c in support])
            rhs.append(b_f[j])
        sol = _solve_linear_exact(rows, rhs)
        if sol is None or any(x < 0 for x in sol):
            continue
        plan = [[Fraction(0)] * n for _ in range(m)]
        for (i, j), val in zip(support, sol):
            plan[i][j] = val
        val = sum((plan[i][j] * c_f[i][j] for i, j in cells), Fraction(0))
        if best is None or val < best[0]:
            best = (val, plan)
    if best is None:
        raise ValueError("no feasible plan found")
    return best


def transport_dual_exact(
    a: Sequence[int | Fraction],
    b: Sequence[int | Fraction],
    cost: Sequence[Sequence[int | Fraction]],
) -> tuple[Fraction, list[Fraction], list[Fraction]]:
    """Exact optimum of the dual LP `max a.u + b.v s.t. u_i + v_j <= C_ij` by basis enumeration.

    The dual is invariant under `(u + t, v - t)`; fixing `v_{n-1} = 0` gives a pointed
    polyhedron whose vertices solve `u_i + v_j = C_ij` on `m + n - 1` cells forming a basis.
    """
    a_f, b_f, c_f = _validate_ot_inputs(a, b, cost)
    m, n = len(a_f), len(b_f)
    cells = [(i, j) for i in range(m) for j in range(n)]
    best: tuple[Fraction, list[Fraction], list[Fraction]] | None = None
    for support in itertools.combinations(cells, m + n - 1):
        rows = [
            [Fraction(int(c[0] == i)) for i in range(m)]
            + [Fraction(int(c[1] == j)) for j in range(n)]
            for c in support
        ]
        rhs = [c_f[c[0]][c[1]] for c in support]
        rows.append([Fraction(0)] * (m + n - 1) + [Fraction(1)])  # gauge v_{n-1} = 0
        rhs.append(Fraction(0))
        sol = _solve_linear_exact(rows, rhs)
        if sol is None:
            continue
        u, v = sol[:m], sol[m:]
        if any(u[i] + v[j] > c_f[i][j] for i, j in cells):
            continue
        val = sum((a_f[i] * u[i] for i in range(m)), Fraction(0)) + sum(
            (b_f[j] * v[j] for j in range(n)), Fraction(0)
        )
        if best is None or val > best[0]:
            best = (val, u, v)
    if best is None:
        raise ValueError("no dual vertex found")
    return best


def sinkhorn_exact_steps(
    kernel: Sequence[Sequence[int | Fraction]],
    a: Sequence[int | Fraction],
    b: Sequence[int | Fraction],
    steps: int,
) -> tuple[list[Fraction], list[Fraction]]:
    """Run `steps` rounds of Sinkhorn scaling `v = b / (K^T u)`, `u = a / (K v)` in exact rationals.

    Starts from `u = 1`.  After the column half-step the column marginals of `diag(u) K diag(v)`
    equal `b` exactly, and after the row half-step the row marginals equal `a` exactly (checked
    in the tests).  Convergence of the iteration is *not* certified here.
    """
    k = [[_as_fraction(x) for x in row] for row in kernel]
    a_f = [_as_fraction(x) for x in a]
    b_f = [_as_fraction(x) for x in b]
    m, n = len(a_f), len(b_f)
    if steps < 0 or m == 0 or n == 0 or len(k) != m or any(len(r) != n for r in k):
        raise ValueError("invalid dimensions or step count")
    if (
        any(x <= 0 for row in k for x in row)
        or any(x <= 0 for x in a_f)
        or any(y <= 0 for y in b_f)
    ):
        raise ValueError("kernel and marginals must be strictly positive")
    u = [Fraction(1)] * m
    v = [Fraction(1)] * n
    for _ in range(steps):
        v = [b_f[j] / sum(k[i][j] * u[i] for i in range(m)) for j in range(n)]
        u = [a_f[i] / sum(k[i][j] * v[j] for j in range(n)) for i in range(m)]
    return u, v


def scaled_plan_exact(
    kernel: Sequence[Sequence[int | Fraction]], u: Sequence[Fraction], v: Sequence[Fraction]
) -> list[list[Fraction]]:
    """The plan `diag(u) K diag(v)`."""
    return [
        [u[i] * _as_fraction(kernel[i][j]) * v[j] for j in range(len(v))] for i in range(len(u))
    ]


def entropic_objective_float(
    plan: Sequence[Sequence[float]],
    cost: Sequence[Sequence[float]],
    a: Sequence[float],
    b: Sequence[float],
    eps: float,
) -> float:
    """`F_eps(pi) = <C, pi> + eps * KL(pi || a (x) b)` in floating point (non-certificate)."""
    total = 0.0
    for i, row in enumerate(plan):
        for j, p in enumerate(row):
            total += p * cost[i][j]
            if p > 0.0:
                total += eps * p * math.log(p / (a[i] * b[j]))
    return total
