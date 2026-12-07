"""Interaction-aware certified bounds for mixed-precision bit allocation (quadratic MCKP).

Model (second order, see results/bit-allocation-interactions/PROOF.md): layer ``i`` has options
``k`` with integer cost ``c_ik``, first-order coefficient ``a_ik = <g_i, Delta_ik>`` and a
symmetric option-pair matrix ``Q_{(i,k),(j,l)} = Delta_ik^T H_ij Delta_jl``. A selection ``x`` has
model value ``f(x) = sum_i a_{i,x_i} + 1/2 sum_{i,j} Q_{(i,x_i),(j,x_j)}``; the problem is
``min f(x)`` subject to ``sum_i c_{i,x_i} <= B`` (a quadratic multiple-choice knapsack).

Lower bounds come from *certificates* ``(E, W, delta)``: the matrix
``S = Q - E - G_W - Diag(delta)`` must be positive semidefinite (checked exactly by rational LDL);
then ``f(x) >= sum_i (a + r + delta/2 + S zhat)_{i,x_i} - zhat^T S zhat / 2`` for every selection
and every tangent point ``zhat``, a *separable* multiple-choice
knapsack that ``solved.bit_allocation.core_solve`` solves exactly. Upper bounds come from exact
local search. The separable envelope of T10 (``solved.bit_allocation.separable_majorant``) is the
special case ``E = -gamma * Gram``, ``delta = -gamma * u^2``.
"""

from __future__ import annotations

import itertools
import math
import random
from collections.abc import Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import product

import numpy as np

from solved.bit_allocation import (
    CoreSolution,
    Instance,
    core_solve,
    majorant_regret_bound,
    separable_majorant,
)

Matrix = list[list[Fraction]]


@dataclass(frozen=True)
class QuadModel:
    """``costs[i][k]`` int, ``a[i][k]`` Fraction, ``q`` symmetric ``N x N`` over flat options."""

    costs: tuple[tuple[int, ...], ...]
    a: tuple[tuple[Fraction, ...], ...]
    q: tuple[tuple[Fraction, ...], ...]

    def __post_init__(self) -> None:
        if len(self.costs) != len(self.a) or any(
            len(c) != len(a) or len(c) == 0 for c, a in zip(self.costs, self.a, strict=True)
        ):
            raise ValueError("costs and a must have matching non-empty layers")
        if any(
            c < 0 or isinstance(c, bool) or not isinstance(c, int) for r in self.costs for c in r
        ):
            raise ValueError("costs must be non-negative ints")
        n = self.n_options
        if len(self.q) != n or any(len(r) != n for r in self.q):
            raise ValueError("q must be N x N")
        if any(self.q[p][r] != self.q[r][p] for p in range(n) for r in range(p)):
            raise ValueError("q must be symmetric")

    @property
    def n_options(self) -> int:
        return sum(len(r) for r in self.costs)

    @property
    def offsets(self) -> list[int]:
        out, s = [], 0
        for r in self.costs:
            out.append(s)
            s += len(r)
        return out

    @property
    def layer_of(self) -> list[int]:
        return [i for i, r in enumerate(self.costs) for _ in r]

    def flat(self, x: Sequence[int]) -> list[int]:
        off = self.offsets
        return [off[i] + k for i, k in enumerate(x)]

    def value(self, x: Sequence[int]) -> Fraction:
        """Exact second-order model value ``f(x)``."""
        fl = self.flat(x)
        lin = sum((self.a[i][k] for i, k in enumerate(x)), Fraction(0))
        quad = sum((self.q[p][r] for p in fl for r in fl), Fraction(0))
        return lin + quad / 2

    def cost(self, x: Sequence[int]) -> int:
        return sum(self.costs[i][k] for i, k in enumerate(x))

    def min_cost(self) -> int:
        return sum(min(r) for r in self.costs)


def hessian_model(
    costs: Sequence[Sequence[int]],
    deltas: Sequence[Sequence[Sequence[Fraction]]],
    g: Sequence[Fraction],
    h: Sequence[Sequence[Fraction]],
) -> QuadModel:
    """Build ``a_ik = <g, D_ik>`` and ``Q = D^T H D`` from full-length option vectors ``D_ik``."""
    flat = [d for layer in deltas for d in layer]
    n = len(g)
    hd = [[sum((h[r][c] * d[c] for c in range(n)), Fraction(0)) for r in range(n)] for d in flat]
    q = tuple(
        tuple(sum((hd[p][r] * flat[s][r] for r in range(n)), Fraction(0)) for s in range(len(flat)))
        for p in range(len(flat))
    )
    a = tuple(
        tuple(sum((Fraction(g[r]) * Fraction(d[r]) for r in range(n)), Fraction(0)) for d in layer)
        for layer in deltas
    )
    return QuadModel(tuple(tuple(c) for c in costs), a, q)


def brute_force_model(model: QuadModel, budget: int) -> tuple[Fraction, tuple[int, ...]] | None:
    """Exact optimum of the quadratic MCKP by enumeration (oracle). ``None`` if infeasible."""
    best: tuple[Fraction, tuple[int, ...]] | None = None
    for x in product(*(range(len(r)) for r in model.costs)):
        if model.cost(x) <= budget:
            v = model.value(x)
            if best is None or v < best[0]:
                best = (v, x)
    return best


# ---------------------------------------------------------------------------------------------
# Certificates
# ---------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Certificate:
    """``e[(p, r)]`` (p < r, same layer): free within-layer off-diagonal gauge, mirrored.
    ``w[i]``: per-layer gauge vector over flat options (or ``None``). ``delta[p]``: diagonal."""

    delta: tuple[Fraction, ...]
    e: dict[tuple[int, int], Fraction] = field(default_factory=dict)
    w: tuple[tuple[Fraction, ...], ...] | None = None
    zhat: tuple[Fraction, ...] | None = None  # tangent point of the convex part (any vector)


def gauge_linear(model: QuadModel, cert: Certificate) -> list[Fraction]:
    """``r_p = sum_i w^i_p`` (zero if no W gauge)."""
    n = model.n_options
    if cert.w is None:
        return [Fraction(0)] * n
    return [sum((cert.w[i][p] for i in range(len(cert.w))), Fraction(0)) for p in range(n)]


def certificate_matrix(model: QuadModel, cert: Certificate) -> Matrix:
    """``S = Q - E - G_W - Diag(delta)`` with ``G_W(p, r) = w^{layer p}_r + w^{layer r}_p``."""
    n = model.n_options
    lay = model.layer_of
    if len(cert.delta) != n:
        raise ValueError("delta must have one entry per option")
    s = [[Fraction(v) for v in row] for row in model.q]
    for (p, r), v in cert.e.items():
        if not (p < r and lay[p] == lay[r]):
            raise ValueError("E entries must be within-layer off-diagonal pairs p < r")
        s[p][r] -= Fraction(v)
        s[r][p] -= Fraction(v)
    if cert.w is not None:
        if len(cert.w) != len(model.costs):
            raise ValueError("w needs one vector per layer")
        for p in range(n):
            for r in range(n):
                s[p][r] -= Fraction(cert.w[lay[p]][r]) + Fraction(cert.w[lay[r]][p])
    for p in range(n):
        s[p][p] -= Fraction(cert.delta[p])
    return s


def is_psd_exact(s: Matrix) -> bool:
    """Exact rational LDL^T test for a symmetric matrix being positive semidefinite."""
    n = len(s)
    if any(s[i][j] != s[j][i] for i in range(n) for j in range(i)):
        return False
    a = [row[:] for row in s]
    for k in range(n):
        piv = a[k][k]
        if piv < 0:
            return False
        if piv == 0:
            if any(a[k][j] != 0 for j in range(k + 1, n)):
                return False
            continue
        for i in range(k + 1, n):
            if a[i][k] == 0:
                continue
            f = a[i][k] / piv
            for j in range(k + 1, n):
                a[i][j] -= f * a[k][j]
    return True


def tangent_terms(model: QuadModel, cert: Certificate) -> tuple[list[Fraction], Fraction]:
    """``(S zhat, zhat^T S zhat)``; both zero if no tangent point. ``S`` is the certificate matrix."""
    n = model.n_options
    if cert.zhat is None:
        return [Fraction(0)] * n, Fraction(0)
    s = certificate_matrix(model, cert)
    zh = [Fraction(v) for v in cert.zhat]
    sz = [sum((s[p][r] * zh[r] for r in range(n)), Fraction(0)) for p in range(n)]
    return sz, sum((zh[p] * sz[p] for p in range(n)), Fraction(0))


def separable_from_certificate(model: QuadModel, cert: Certificate) -> tuple[Instance, Fraction]:
    """MCKP instance with distortions ``a + r + delta/2 + S zhat`` and the constant ``-zhat^T S zhat/2``."""
    r = gauge_linear(model, cert)
    sz, const = tangent_terms(model, cert)
    off = model.offsets
    inst = [
        [
            (
                model.costs[i][k],
                model.a[i][k]
                + r[off[i] + k]
                + Fraction(cert.delta[off[i] + k]) / 2
                + sz[off[i] + k],
            )
            for k in range(len(model.costs[i]))
        ]
        for i in range(len(model.costs))
    ]
    return inst, -const / 2


def cert_bound(model: QuadModel, cert: Certificate, budget: int) -> Fraction | None:
    """Bound value of an (already verified) certificate."""
    inst, const = separable_from_certificate(model, cert)
    lo = sep_min(core_solve(inst, budget))
    return None if lo is None else lo + const


def sep_min(sol: CoreSolution) -> Fraction | None:
    """Exact lower bound of the separable optimum from a solver result."""
    if sol.status == "infeasible":
        return None
    return sol.upper if sol.status == "optimal" else sol.lower


def certified_lower_bound(model: QuadModel, cert: Certificate, budget: int) -> Fraction | None:
    """Lower bound on ``min f`` over feasible selections; raises if ``S`` is not PSD.

    ``None`` if no selection is feasible. Valid for every feasible selection (PROOF.md, T12).
    """
    if not is_psd_exact(certificate_matrix(model, cert)):
        raise ValueError("certificate matrix is not positive semidefinite")
    return cert_bound(model, cert, budget)


def shift_certificate(
    model: QuadModel,
    deltas: Sequence[Sequence[Sequence[Fraction]]],
    m: Sequence[Fraction],
) -> Certificate:
    """Spectral-shift certificate: ``delta_p = m_i u_p^2``, ``E_pr = m_i <D_p, D_r>`` (T13).

    ``S = D^T (H - blockdiag(m)) D``; it is PSD whenever ``H >= blockdiag(m_i I)``. ``m_i = -gamma_i``
    reproduces the T10 lower envelope.
    """
    off = model.offsets
    flat = [d for layer in deltas for d in layer]
    delta = [Fraction(0)] * len(flat)
    e: dict[tuple[int, int], Fraction] = {}
    for i, layer in enumerate(deltas):
        for k in range(len(layer)):
            p = off[i] + k
            delta[p] = Fraction(m[i]) * sum((x * x for x in flat[p]), Fraction(0))
            for k2 in range(k + 1, len(layer)):
                r = off[i] + k2
                e[(p, r)] = Fraction(m[i]) * sum(
                    (x * y for x, y in zip(flat[p], flat[r], strict=True)), Fraction(0)
                )
    return Certificate(tuple(delta), e)


def decoupled_certificate(model: QuadModel, delta: Sequence[Fraction]) -> Certificate:
    """``E`` = the within-layer off-diagonal part of ``Q`` (removes within-layer coupling)."""
    lay = model.layer_of
    n = model.n_options
    e = {(p, r): model.q[p][r] for p in range(n) for r in range(p + 1, n) if lay[p] == lay[r]}
    return Certificate(tuple(Fraction(d) for d in delta), e)


# ---------------------------------------------------------------------------------------------
# Float search for certificates (heuristic; every output is verified exactly before use)
# ---------------------------------------------------------------------------------------------


def _to_float(mat: Matrix) -> np.ndarray:
    return np.array([[float(v) for v in row] for row in mat], dtype=float)


def _rat(x: float) -> Fraction:
    return Fraction(x).limit_denominator(10**9)


def _lam_min_scaled(mat: np.ndarray, sigma: np.ndarray) -> float:
    d = 1.0 / np.sqrt(sigma)
    return float(np.linalg.eigvalsh(d[:, None] * mat * d[None, :])[0])


def _repair(model: QuadModel, build, budget: int) -> tuple[Fraction, Certificate] | None:
    """Back a float certificate off by growing margins until the exact PSD test passes."""
    for margin in [Fraction(0), *(Fraction(10) ** e for e in range(-14, 4))]:
        cert = build(margin)
        if is_psd_exact(certificate_matrix(model, cert)):
            lb = cert_bound(model, cert, budget)
            return None if lb is None else (lb, cert)
    return None


def _coordinate_search(evalf, s0: list[float], rounds: Sequence[float] = (0.8, 0.4, 0.15)):
    s = list(s0)
    best = evalf(s)
    for step in rounds:
        for i in range(len(s)):
            for sign in (1.0, -1.0):
                t = list(s)
                t[i] *= math.exp(sign * step)
                v = evalf(t)
                if v is not None and (best is None or v > best):
                    s, best = t, v
    return s, best


def search_shift_certificate(
    model: QuadModel,
    deltas: Sequence[Sequence[Sequence[Fraction]]],
    h: Sequence[Sequence[Fraction]],
    blocks: Sequence[Sequence[int]],
    budget: int,
) -> tuple[Fraction, Certificate] | None:
    """Best certified bound from spectral shifts ``m = tau s`` of ``H`` (parameter space)."""
    hf = np.array([[float(v) for v in row] for row in h], dtype=float)
    L = len(blocks)

    def shift_for(s: list[float]) -> np.ndarray:
        d = np.ones(len(hf))
        for i, blk in enumerate(blocks):
            d[list(blk)] = s[i]
        tau = _lam_min_scaled(hf, d)
        return np.array([tau * si for si in s])

    def make(s: list[float], margin: Fraction) -> Certificate:
        m = [_rat(v) - margin * _rat(si) for v, si in zip(shift_for(s), s, strict=True)]
        return shift_certificate(model, deltas, m)

    def evalf(s: list[float]) -> Fraction | None:
        return cert_bound(model, make(s, Fraction(0)), budget)

    s, _ = _coordinate_search(evalf, [1.0] * L)
    return _repair(model, lambda mg: make(s, mg), budget)


def search_option_certificate(
    model: QuadModel, budget: int, decouple: bool
) -> tuple[Fraction, Certificate] | None:
    """Best certified bound from ``delta = tau sigma`` in option space (no ``H`` needed)."""
    lay = model.layer_of
    n = model.n_options
    base = (
        decoupled_certificate(model, [Fraction(0)] * n)
        if decouple
        else Certificate((Fraction(0),) * n)
    )
    qf = _to_float(certificate_matrix(model, base))
    L = len(model.costs)

    def delta_for(s: list[float]) -> np.ndarray:
        sig = np.array([s[lay[p]] for p in range(n)])
        return _lam_min_scaled(qf, sig) * sig

    def make(s: list[float], margin: Fraction) -> Certificate:
        dl = [_rat(float(v)) - margin * _rat(s[lay[p]]) for p, v in enumerate(delta_for(s))]
        return Certificate(tuple(dl), dict(base.e))

    def evalf(s: list[float]) -> Fraction | None:
        return cert_bound(model, make(s, Fraction(0)), budget)

    s, _ = _coordinate_search(evalf, [1.0] * L)
    return _repair(model, lambda mg: make(s, mg), budget)


def refine_tangent(
    model: QuadModel, cert: Certificate, budget: int, start: Sequence[int], iters: int = 24
) -> tuple[Fraction, Certificate] | None:
    """Frank-Wolfe on the tangent point: each iterate gives a valid bound (PROOF.md, T12 (c))."""
    n = model.n_options
    zh = [Fraction(0)] * n
    for p in model.flat(start):
        zh[p] = Fraction(1)
    base = Certificate(cert.delta, cert.e, cert.w)
    best = cert_bound(model, base, budget)
    if best is None:
        return None
    best_c = base
    for t in range(iters):
        c = Certificate(cert.delta, cert.e, cert.w, tuple(zh))
        inst, const = separable_from_certificate(model, c)
        sol = core_solve(inst, budget)
        lo = sep_min(sol)
        assert lo is not None
        if lo + const > best:
            best, best_c = lo + const, c
        gam = Fraction(2, t + 3)
        zh = [(1 - gam) * v for v in zh]
        for p in model.flat(sol.selection):
            zh[p] += gam
    return best, best_c


def best_certified_bound(
    model: QuadModel,
    budget: int,
    param_space: tuple[Sequence, Sequence, Sequence] | None = None,
    start: Sequence[int] | None = None,
    gamma: Sequence[Fraction] | None = None,
) -> tuple[Fraction, Certificate] | None:
    """Max over the heuristics; ``param_space = (deltas, H, blocks)`` enables spectral shifts.
    With ``start`` (a feasible selection) every candidate is refined by tangent iterations.
    With ``gamma`` (valid T10 weights) the T10 lower envelope is a candidate, so the result is
    never below ``min Lw`` (T13)."""
    cands = [search_option_certificate(model, budget, d) for d in (False, True)]
    if param_space is not None:
        deltas, h, blocks = param_space
        cands.append(search_shift_certificate(model, deltas, h, blocks, budget))
        if gamma is not None:
            cert = shift_certificate(model, deltas, [-Fraction(v) for v in gamma])
            if is_psd_exact(certificate_matrix(model, cert)):
                lb = cert_bound(model, cert, budget)
                cands.append(None if lb is None else (lb, cert))
    cands = [c for c in cands if c is not None]
    if start is not None:
        cands += [r for c in cands if (r := refine_tangent(model, c[1], budget, start))]
    return max(cands, key=lambda c: c[0]) if cands else None


# ---------------------------------------------------------------------------------------------
# Feasible solutions (upper bounds)
# ---------------------------------------------------------------------------------------------


def diagonal_instance(model: QuadModel) -> Instance:
    """Separable model that keeps only the diagonal curvature (``a + Q_pp / 2``)."""
    off = model.offsets
    return [
        [
            (model.costs[i][k], model.a[i][k] + model.q[off[i] + k][off[i] + k] / 2)
            for k in range(len(model.costs[i]))
        ]
        for i in range(len(model.costs))
    ]


def local_search(
    model: QuadModel, budget: int, start: Sequence[int]
) -> tuple[tuple[int, ...], Fraction]:
    """Exact 1-swap then 2-swap descent on ``f`` from a feasible start."""
    x = list(start)
    if model.cost(x) > budget:
        raise ValueError("start must be feasible")
    cur = model.value(x)
    m = len(x)
    ks = [len(r) for r in model.costs]
    improved = True
    while improved:
        improved = False
        for i in range(m):
            for k in range(ks[i]):
                y = list(x)
                y[i] = k
                if k != x[i] and model.cost(y) <= budget and (v := model.value(y)) < cur:
                    x, cur, improved = y, v, True
        if improved:
            continue
        for i, j in itertools.combinations(range(m), 2):
            for k in range(ks[i]):
                for ell in range(ks[j]):
                    y = list(x)
                    y[i], y[j] = k, ell
                    if y != x and model.cost(y) <= budget and (v := model.value(y)) < cur:
                        x, cur, improved = y, v, True
    return tuple(x), cur


# ---------------------------------------------------------------------------------------------
# Third-order remainder (A3: Hessian Lipschitz) and the certified true loss increase
# ---------------------------------------------------------------------------------------------

REMAINDER_CONST = Fraction(1, 6)


def sqrt_up(w: Fraction) -> Fraction:
    """A rational ``s >= sqrt(w)`` (``w >= 0``)."""
    if w < 0:
        raise ValueError("negative")
    if w == 0:
        return Fraction(0)
    return Fraction(math.isqrt(w.numerator * w.denominator) + 1, w.denominator)


def remainder_bound(lip: Fraction, w: Fraction) -> Fraction:
    """``|R(x)| <= (M/6) ||Delta||^3 <= (M/6) w s`` for ``w = ||Delta(x)||^2``, ``s >= sqrt w``.

    Valid when ``||D^2 L(xi) - D^2 L(theta0)||_op <= M ||xi - theta0||`` on the segment (A3).
    """
    if lip < 0:
        raise ValueError("lip must be non-negative")
    return REMAINDER_CONST * Fraction(lip) * w * sqrt_up(w)


def max_squared_norm(sq: Sequence[Sequence[Fraction]], costs: Sequence[Sequence[int]], budget: int):
    """Exact ``max w(x)`` over feasible selections (an MCKP on ``-u^2``); ``None`` if infeasible."""
    inst = [
        [(c, -Fraction(u)) for c, u in zip(cr, ur, strict=True)]
        for cr, ur in zip(costs, sq, strict=True)
    ]
    sol = core_solve(inst, budget)
    lo = sep_min(sol)
    return None if lo is None else -lo


@dataclass(frozen=True)
class Certified:
    """Everything the interaction-aware certificate proves for one allocation."""

    selection: tuple[int, ...]
    value: Fraction  # f(x_hat)
    lower: Fraction  # certified lower bound on min f over feasible selections
    gap: Fraction  # value - lower
    true_interval: tuple[Fraction, Fraction] | None  # bounds on the true loss increase of x_hat
    true_regret: Fraction | None  # bound on true(x_hat) - true(x_star)


def certify(
    model: QuadModel,
    budget: int,
    param_space: tuple[Sequence, Sequence, Sequence] | None = None,
    squared_norms: Sequence[Sequence[Fraction]] | None = None,
    lip: Fraction | None = None,
    gamma: Sequence[Fraction] | None = None,
) -> Certified | None:
    """Local search (from the diagonal-model optimum) plus the best certificate; optional A3."""
    if model.min_cost() > budget:
        return None
    start = core_solve(diagonal_instance(model), budget).selection
    x, v = local_search(model, budget, start)
    got = best_certified_bound(model, budget, param_space, x, gamma)
    assert got is not None
    lb = got[0]
    interval = regret = None
    if lip is not None and squared_norms is not None:
        w = sum((squared_norms[i][k] for i, k in enumerate(x)), Fraction(0))
        r = remainder_bound(lip, w)
        wmax = max_squared_norm(squared_norms, model.costs, budget)
        assert wmax is not None
        rho = remainder_bound(lip, wmax)
        interval = (v - r, v + r)
        regret = v + r - (lb - rho)
    return Certified(x, v, lb, v - lb, interval, regret)


# ---------------------------------------------------------------------------------------------
# Comparison with the separable majorant of T10
# ---------------------------------------------------------------------------------------------


def block_opnorm_upper(b: Sequence[Sequence[Fraction]]) -> Fraction:
    """Exact rational upper bound ``sqrt(||B||_1 ||B||_inf) >= ||B||_op``."""
    rows = [sum((abs(v) for v in r), Fraction(0)) for r in b]
    cols = [sum((abs(r[j]) for r in b), Fraction(0)) for j in range(len(b[0]))] if b else []
    return sqrt_up(max(rows, default=Fraction(0)) * max(cols, default=Fraction(0)))


def gamma_from_hessian(
    h: Sequence[Sequence[Fraction]], blocks: Sequence[Sequence[int]]
) -> list[Fraction]:
    """``gamma_i = sum_j Gamma_ij`` (``p = 1``) with rigorous ``Gamma_ij >= ||H_ij||_op``."""
    gam = []
    for bi in blocks:
        tot = Fraction(0)
        for bj in blocks:
            tot += block_opnorm_upper([[h[r][c] for c in bj] for r in bi])
        gam.append(tot)
    return gam


def majorant_baseline(
    model: QuadModel,
    squared_norms: Sequence[Sequence[Fraction]],
    gamma: Sequence[Fraction],
    budget: int,
):
    """T10 on the model: ``(x_maj, f(x_maj), U(x_maj), min Lw, regret bound)``."""
    up, lo = separable_majorant(model.costs, model.a, squared_norms, gamma)
    res = majorant_regret_bound(up, lo, budget)
    if res is None:
        return None
    sol, regret = res
    lw = sep_min(core_solve(lo, budget))
    return sol.selection, model.value(sol.selection), sol.upper, lw, regret


# ---------------------------------------------------------------------------------------------
# Synthetic Hessians with known structure, and hardness constructions
# ---------------------------------------------------------------------------------------------


def synthetic_hessian(kind: str, blocks: Sequence[Sequence[int]], rng: random.Random):
    """Integer Hessian ``(n x n)`` of a known structure.

    ``psd``: ``J^T J`` (Gauss-Newton); ``chain``: PSD diagonal blocks plus coupling only between
    adjacent layers; ``shared``: ``lambda I + c v v^T`` (one shared direction, strong coupling);
    ``indef``: random symmetric (indefinite).
    """
    n = sum(len(b) for b in blocks)
    if kind == "psd":
        j = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(n + 2)]
        return [[sum(r[a] * r[b] for r in j) for b in range(n)] for a in range(n)]
    if kind == "shared":
        v = [rng.randint(1, 4) for _ in range(n)]
        return [[(4 if a == b else 0) + 3 * v[a] * v[b] for b in range(n)] for a in range(n)]
    if kind == "indef":
        s = [[0] * n for _ in range(n)]
        for a in range(n):
            for b in range(a, n):
                s[a][b] = s[b][a] = rng.randint(-6, 6)
        return s
    if kind == "chain":
        h = [[0] * n for _ in range(n)]
        for blk in blocks:
            for a in blk:
                h[a][a] = rng.randint(6, 10)
        for bi, bj in zip(blocks, blocks[1:], strict=False):
            for a in bi:
                for b in bj:
                    h[a][b] = h[b][a] = rng.randint(-2, 2)
        return h
    raise ValueError(kind)


def subset_sum_model(weights: Sequence[int], target: int) -> tuple[QuadModel, Fraction]:
    """Two options per layer (``Delta = 0`` or ``1``), ``g = -T a``, ``H = a a^T`` (PSD, rank one).

    ``f(x) = (a.x - T)^2 / 2 - T^2 / 2``; ``min f = -T^2/2`` iff some subset sums to ``T``.
    Returns the model (budget irrelevant: all costs zero) and the threshold ``-T^2/2``.
    """
    n = len(weights)
    costs = tuple((0, 0) for _ in range(n))
    a = tuple((Fraction(0), Fraction(-target * w)) for w in weights)
    flat = [(i, k) for i in range(n) for k in range(2)]
    q = tuple(
        tuple(Fraction(weights[i] * weights[j] * k * ell) for (j, ell) in flat) for (i, k) in flat
    )
    return QuadModel(costs, a, q), Fraction(-target * target, 2)


def maxcut_model(n: int, edges: Sequence[tuple[int, int]]) -> QuadModel:
    """``min f = -maxcut`` with ``Delta in {0, 1}``: ``g_i = -deg(i)``, ``H_ij = 2`` on edges."""
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    costs = tuple((0, 0) for _ in range(n))
    a = tuple((Fraction(0), Fraction(-deg[i])) for i in range(n))
    es = {(min(u, v), max(u, v)) for u, v in edges}
    flat = [(i, k) for i in range(n) for k in range(2)]
    q = tuple(
        tuple(
            Fraction(2 * k * ell) if (min(i, j), max(i, j)) in es and i != j else Fraction(0)
            for (j, ell) in flat
        )
        for (i, k) in flat
    )
    return QuadModel(costs, a, q)


def synthetic_instance(kind: str, seed: int, layers: int = 4, opts: int = 3, dim: int = 2):
    """Seeded instance ``(model, deltas, H, blocks, squared_norms, budget)``.

    Option ``k`` of a layer has cost ``k + 1`` and perturbation scale ``2^(opts-1-k)`` (cheaper is
    coarser); the budget is 60 percent of the largest total cost.
    """
    rng = random.Random(seed)
    blocks = [list(range(i * dim, (i + 1) * dim)) for i in range(layers)]
    n = layers * dim
    h = [[Fraction(v) for v in r] for r in synthetic_hessian(kind, blocks, rng)]
    g = [Fraction(rng.randint(-5, 5)) for _ in range(n)]
    deltas, costs = [], []
    for i in range(layers):
        lay, cs = [], []
        for k in range(opts):
            v = [Fraction(0)] * n
            for a in blocks[i]:
                v[a] = (
                    Fraction(2 ** (opts - 1 - k))
                    * rng.choice([-1, 1])
                    * Fraction(rng.randint(1, 3), 2)
                )
            lay.append(v)
            cs.append(k + 1)
        deltas.append(lay)
        costs.append(cs)
    model = hessian_model(costs, deltas, g, h)
    sq = [[sum(x * x for x in d) for d in lay] for lay in deltas]
    budget = int(sum(max(c) for c in costs) * 0.6)
    return model, deltas, h, blocks, sq, budget


def synthetic_study(
    kind: str, seeds: Sequence[int], layers: int = 5, opts: int = 3, dim: int = 2
) -> dict[str, float]:
    """Medians over seeds against the exact optimum (enumeration).

    ``gap``: certified ``UB - LB`` of this module; ``t10_regret_bound``: the T10 certified regret
    bound (rigorous ``Gamma_ij = sqrt(||H_ij||_1 ||H_ij||_inf)``, ``p = 1``); ``*_alloc_regret``:
    true model regret of the T10-optimal allocation and of the local-search allocation;
    ``closed``: fraction of ``OPT - min Lw`` recovered by the certified lower bound.
    """
    rows: dict[str, list[float]] = {
        k: []
        for k in (
            "opt",
            "ub",
            "lb",
            "gap",
            "t10_regret_bound",
            "t10_lw",
            "t10_alloc_regret",
            "int_alloc_regret",
            "closed",
        )
    }
    for seed in seeds:
        model, deltas, h, blocks, sq, budget = synthetic_instance(kind, seed, layers, opts, dim)
        opt = brute_force_model(model, budget)[0]
        gam = gamma_from_hessian(h, blocks)
        base = majorant_baseline(model, sq, gam, budget)
        res = certify(model, budget, (deltas, h, blocks), gamma=gam)
        row = {
            "opt": opt,
            "ub": res.value,
            "lb": res.lower,
            "gap": res.gap,
            "t10_regret_bound": base[4],
            "t10_lw": base[3],
            "t10_alloc_regret": base[1] - opt,
            "int_alloc_regret": res.value - opt,
            "closed": (res.lower - base[3]) / (opt - base[3]),
        }
        for k, v in row.items():
            rows[k].append(float(v))
    return {k: float(np.median(v)) for k, v in rows.items()}
