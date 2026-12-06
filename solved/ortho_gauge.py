"""Exact rational and numerical certificates for orthogonal gauge invariance and transfer.

Covers RMSNorm orthogonal equivariance, least-squares optimal scalar rescaling with
Pythagorean excess, N-model universe cycle consistency, FFN-to-GLU morphism equivalence,
and exact linear CKA (Kornblith et al. 2019) with its invariances and direct-transfer error.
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


def optimal_scalar_scale_exact(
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


Matrix = Sequence[Sequence[int | Fraction]]


def _frac_matrix(mat: Matrix, name: str) -> list[list[Fraction]]:
    if not mat or not mat[0]:
        raise ValueError(f"{name} must be non-empty")
    width = len(mat[0])
    if any(len(r) != width for r in mat):
        raise ValueError(f"{name} must be rectangular")
    return [[_as_fraction(x) for x in r] for r in mat]


def frobenius_sq_exact(mat: Matrix) -> Fraction:
    """Return the exact squared Frobenius norm."""
    m = _frac_matrix(mat, "matrix")
    return sum((x * x for r in m for x in r), Fraction(0))


def is_column_centered(x: Matrix) -> bool:
    """Return True iff every column of `x` sums to exactly zero."""
    m = _frac_matrix(x, "x")
    return all(sum((m[i][j] for i in range(len(m))), Fraction(0)) == 0 for j in range(len(m[0])))


def linear_cka_squared_exact(x: Matrix, y: Matrix) -> Fraction:
    """Return `CKA(X, Y)^2` for linear CKA on column-centred `X (n x p)`, `Y (n x q)`.

    CKA = ||X^T Y||_F^2 / (||X^T X||_F ||Y^T Y||_F), so its square is rational.  Raises if the
    data are not column-centred or if either Gram matrix vanishes.
    """
    xf, yf = _frac_matrix(x, "x"), _frac_matrix(y, "y")
    if len(xf) != len(yf):
        raise ValueError("X and Y must have the same number of rows")
    if not is_column_centered(xf) or not is_column_centered(yf):
        raise ValueError("data matrices must be column-centred")
    xtx = frobenius_sq_exact(_mat_mul(_transpose(xf), xf))
    yty = frobenius_sq_exact(_mat_mul(_transpose(yf), yf))
    if xtx == 0 or yty == 0:
        raise ValueError("CKA is undefined for a zero representation")
    xty = frobenius_sq_exact(_mat_mul(_transpose(xf), yf))
    return xty * xty / (xtx * yty)


def linear_cka_squared_via_kernels_exact(x: Matrix, y: Matrix) -> Fraction:
    """Independent derivation: `tr(KL)^2 / (tr(K K) tr(L L))` with `K = X X^T`, `L = Y Y^T`."""
    xf, yf = _frac_matrix(x, "x"), _frac_matrix(y, "y")
    if len(xf) != len(yf):
        raise ValueError("X and Y must have the same number of rows")
    k = _mat_mul(xf, _transpose(xf))
    l_mat = _mat_mul(yf, _transpose(yf))
    n = len(k)
    hsic = sum((k[i][j] * l_mat[i][j] for i in range(n) for j in range(n)), Fraction(0))
    kk = sum((k[i][j] ** 2 for i in range(n) for j in range(n)), Fraction(0))
    ll = sum((l_mat[i][j] ** 2 for i in range(n) for j in range(n)), Fraction(0))
    if kk == 0 or ll == 0:
        raise ValueError("CKA is undefined for a zero representation")
    return hsic * hsic / (kk * ll)


def direct_transfer_error_exact(x: Matrix, y: Matrix) -> Fraction:
    """Return the direct-transfer squared error `||X - Y||_F^2` (same shape required)."""
    xf, yf = _frac_matrix(x, "x"), _frac_matrix(y, "y")
    if len(xf) != len(yf) or len(xf[0]) != len(yf[0]):
        raise ValueError("direct transfer needs matrices of equal shape")
    return sum(((a - b) ** 2 for ra, rb in zip(xf, yf) for a, b in zip(ra, rb)), Fraction(0))


def transform_representation_exact(
    x: Matrix, q: Matrix, scale: int | Fraction
) -> list[list[Fraction]]:
    """Return `scale * X Q` after checking `Q^T Q = I` exactly."""
    xf, qf = _frac_matrix(x, "x"), _frac_matrix(q, "q")
    p = len(qf)
    if len(xf[0]) != p or any(len(r) != p for r in qf):
        raise ValueError("q must be square with size equal to the feature dimension")
    gram = _mat_mul(_transpose(qf), qf)
    if gram != [[Fraction(int(i == j)) for j in range(p)] for i in range(p)]:
        raise ValueError("q must be exactly orthogonal")
    s = _as_fraction(scale)
    return [[s * v for v in r] for r in _mat_mul(xf, qf)]
