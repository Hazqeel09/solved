"""Exact rational and numerical certificates for orthogonal gauge invariance and transfer.

Covers RMSNorm orthogonal equivariance, scaled Procrustes optimal global scale and
Pythagorean excess, N-model universe cycle consistency, FFN-to-GLU exact morphism
equivalence, and representation-similarity vs. functional-transfer decoupling.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def _as_fraction(x: int | Fraction) -> Fraction:
    if isinstance(x, bool):
        raise TypeError("boolean is not a valid numeric value")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    raise TypeError(f"expected int or Fraction, got {type(x).__name__}")


def _mat_mul(
    a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    m, k, n = len(a), len(a[0]), len(b[0])
    return [
        [sum((a[i][t] * b[t][j] for t in range(k)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def _transpose(mat: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    return [[mat[i][j] for i in range(len(mat))] for j in range(len(mat[0]))]


def rmsnorm_numeric(vec: Sequence[float], eps: float = 1e-6) -> list[float]:
    """Compute RMSNorm `x / sqrt(eps + (1/d) sum x_i^2)`."""
    if not vec:
        raise ValueError("vec must be non-empty")
    if eps <= 0.0:
        raise ValueError("eps must be positive")
    mean_sq = sum(x * x for x in vec) / len(vec)
    scale = 1.0 / math.sqrt(eps + mean_sq)
    return [x * scale for x in vec]


def scaled_procrustes_optimal_scale_exact(
    u: Sequence[int | Fraction], y: Sequence[int | Fraction]
) -> tuple[Fraction, Fraction]:
    """Return `(s_star, min_sq_residual)` minimizing `||s * u - y||_2^2`."""
    if not u or len(u) != len(y):
        raise ValueError("u and y must be non-empty and have equal length")
    uf = [_as_fraction(v) for v in u]
    yf = [_as_fraction(v) for v in y]
    u_sq = sum((a * a for a in uf), Fraction(0))
    if u_sq == 0:
        raise ValueError("u must be non-zero")
    dot = sum((a * b for a, b in zip(uf, yf)), Fraction(0))
    s_star = dot / u_sq
    resid = sum(((s_star * a - b) ** 2 for a, b in zip(uf, yf)), Fraction(0))
    return s_star, resid


def universe_pairwise_map_exact(
    omega_src: Sequence[Sequence[int | Fraction]],
    omega_dst: Sequence[Sequence[int | Fraction]],
) -> list[list[Fraction]]:
    """Return universe-consistent pairwise map `T_{src -> dst} = Omega_dst * Omega_src^T`."""
    d = len(omega_src)
    if (
        d == 0
        or len(omega_dst) != d
        or any(len(r) != d for r in omega_src)
        or any(len(r) != d for r in omega_dst)
    ):
        raise ValueError("orthogonal frames must be non-empty square matrices of equal size")
    o1 = [[_as_fraction(v) for v in r] for r in omega_src]
    o2 = [[_as_fraction(v) for v in r] for r in omega_dst]
    return _mat_mul(o2, _transpose(o1))


def glu_morph_output_exact(
    w_val: Sequence[Sequence[int | Fraction]],
    b_val: Sequence[int | Fraction],
    x: Sequence[int | Fraction],
    gate_scale: int | Fraction,
) -> tuple[list[Fraction], list[Fraction]]:
    """Return `(ffn_output, glu_morphed_output)` verifying exact FFN-to-GLU equivalence."""
    if not w_val or not w_val[0]:
        raise ValueError("w_val must be non-empty")
    m, n = len(w_val), len(w_val[0])
    if len(b_val) != m or len(x) != n or any(len(r) != n for r in w_val):
        raise ValueError("dimension mismatch in GLU morphism")
    g = _as_fraction(gate_scale)
    if g == 0:
        raise ValueError("gate_scale sigma(c) must be non-zero")
    wf = [[_as_fraction(v) for v in r] for r in w_val]
    bf = [_as_fraction(v) for v in b_val]
    xf = [_as_fraction(v) for v in x]
    ffn = [sum((wf[i][j] * xf[j] for j in range(n)), Fraction(0)) + bf[i] for i in range(m)]
    glu = [
        g * (sum(((wf[i][j] / g) * xf[j] for j in range(n)), Fraction(0)) + bf[i] / g)
        for i in range(m)
    ]
    return ffn, glu


def cka_transfer_decoupling_witness_exact(
    shared_dim: int,
) -> tuple[Fraction, Fraction]:
    """Return `(cosine_similarity, task_readout_product)` for the exact `(d + 1)` witness."""
    if shared_dim < 1:
        raise ValueError("shared_dim must be at least 1")
    return Fraction(shared_dim - 1, shared_dim + 1), Fraction(-1)
