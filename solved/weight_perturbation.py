"""Exact rational and numerical certificates for compositional weight-perturbation barriers.

Covers exact Schur spectral-norm bounds, single-layer ReLU error decomposition,
depth-L perturbation telescoping, uniform quantization Frobenius/Schur bounds,
function-preserving Net2WiderNet widening, and discrete argmax margin stability.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence


@dataclass(frozen=True)
class SchurSpectralCertificate:
    """Exact rational matrix norms and Schur spectral bound `sqrt(||A||_1 ||A||_inf)`."""

    rows: int
    cols: int
    l1_norm: Fraction
    linf_norm: Fraction
    schur_sq_bound: Fraction
    frobenius_sq: Fraction


def _as_fraction(x: int | Fraction) -> Fraction:
    if isinstance(x, bool):
        raise TypeError("boolean is not a valid numeric value")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    raise TypeError(f"expected int or Fraction, got {type(x).__name__}")


def schur_spectral_certificate_exact(
    matrix: Sequence[Sequence[int | Fraction]],
) -> SchurSpectralCertificate:
    """Compute exact rational `||A||_1`, `||A||_inf`, `||A||_1 ||A||_inf`, and `||A||_F^2`."""
    if not matrix or not matrix[0]:
        raise ValueError("matrix must be non-empty")
    m = len(matrix)
    n = len(matrix[0])
    mat = [[_as_fraction(x) for x in row] for row in matrix]
    if any(len(row) != n for row in mat):
        raise ValueError("matrix must be rectangular")
    linf = max((sum((abs(x) for x in row), Fraction(0)) for row in mat), default=Fraction(0))
    l1 = max(
        (sum((abs(mat[i][j]) for i in range(m)), Fraction(0)) for j in range(n)),
        default=Fraction(0),
    )
    frob_sq = sum((mat[i][j] * mat[i][j] for i in range(m) for j in range(n)), Fraction(0))
    return SchurSpectralCertificate(
        rows=m,
        cols=n,
        l1_norm=l1,
        linf_norm=linf,
        schur_sq_bound=l1 * linf,
        frobenius_sq=frob_sq,
    )


def deep_composition_bound_exact(
    lipschitz_constants: Sequence[int | Fraction],
    layer_errors: Sequence[int | Fraction],
) -> Fraction:
    """Return exact telescoping drift ceiling `sum_l eps_l * prod_{j > l} L_j`."""
    if len(lipschitz_constants) != len(layer_errors):
        raise ValueError("lipschitz_constants and layer_errors must have equal length")
    ls = [_as_fraction(x) for x in lipschitz_constants]
    es = [_as_fraction(x) for x in layer_errors]
    if any(x < 0 for x in ls) or any(x < 0 for x in es):
        raise ValueError("Lipschitz constants and layer errors must be non-negative")
    n = len(ls)
    total = Fraction(0)
    for idx in range(n):
        prod = Fraction(1)
        for j in range(idx + 1, n):
            prod *= ls[j]
        total += es[idx] * prod
    return total


def residual_amplification_exact(alphas: Sequence[int | Fraction]) -> tuple[Fraction, float]:
    """Return `(exact_product, exp_sum_ceiling)` for `prod (1 + alpha_j) <= exp(sum alpha_j)`."""
    vals = [_as_fraction(a) for a in alphas]
    if any(a < 0 for a in vals):
        raise ValueError("residual alphas must be non-negative")
    prod = Fraction(1)
    for a in vals:
        prod *= 1 + a
    return prod, math.exp(float(sum(vals, Fraction(0))))


def uniform_quantization_ceiling_exact(
    rows: int, cols: int, step_delta: int | Fraction
) -> Fraction:
    """Return exact worst-case Frobenius^2 and Schur-product ceiling `m * n * delta^2 / 4`."""
    if rows <= 0 or cols <= 0:
        raise ValueError("matrix dimensions must be positive")
    d = _as_fraction(step_delta)
    if d < 0:
        raise ValueError("step_delta must be non-negative")
    return Fraction(rows * cols, 4) * d * d


def argmax_margin_certificate_exact(
    logits: Sequence[int | Fraction], delta: int | Fraction
) -> tuple[int, Fraction, bool]:
    """Return `(argmax_index, top1_minus_top2_margin, strictly_stable_under_delta)`."""
    if len(logits) < 2:
        raise ValueError("logits must have at least 2 classes")
    zs = [_as_fraction(z) for z in logits]
    d = _as_fraction(delta)
    if d < 0:
        raise ValueError("delta must be non-negative")
    order = sorted(range(len(zs)), key=lambda i: zs[i], reverse=True)
    y_star = order[0]
    margin = zs[y_star] - zs[order[1]]
    return y_star, margin, margin > 2 * d


def net2wider_exact(
    replication: Sequence[int],
    incoming: Sequence[Sequence[int | Fraction]],
    bias: Sequence[int | Fraction],
    outgoing: Sequence[Sequence[int | Fraction]],
    x: Sequence[int | Fraction],
    activation,
) -> tuple[list[Fraction], list[Fraction]]:
    """Return `(original_output, widened_output)` of a one-hidden-layer network.

    `replication[i]` is the original unit copied by new unit `i` (surjective onto the original
    units).  New unit `i` copies that unit's incoming weights and bias and its outgoing weight is
    divided by the number of copies (Net2WiderNet).  `activation` maps `Fraction -> Fraction`.
    """
    n = len(incoming)
    if n == 0 or len(bias) != n or any(len(r) != len(x) for r in incoming):
        raise ValueError("incoming, bias and x have inconsistent shapes")
    if any(len(r) != n for r in outgoing) or not outgoing:
        raise ValueError("outgoing must have one column per hidden unit")
    if any(g < 0 or g >= n for g in replication) or set(replication) != set(range(n)):
        raise ValueError("replication must be a surjection onto the original hidden units")
    xf = [_as_fraction(v) for v in x]
    w = [[_as_fraction(v) for v in r] for r in incoming]
    b = [_as_fraction(v) for v in bias]
    u = [[_as_fraction(v) for v in r] for r in outgoing]
    hidden = [sum((w[j][k] * xf[k] for k in range(len(xf))), Fraction(0)) + b[j] for j in range(n)]
    cnt = [sum(1 for g in replication if g == j) for j in range(n)]
    orig = [
        sum((u[a][j] * activation(hidden[j]) for j in range(n)), Fraction(0)) for a in range(len(u))
    ]
    wide = []
    for a in range(len(u)):
        total = Fraction(0)
        for g in replication:
            pre = sum((w[g][k] * xf[k] for k in range(len(xf))), Fraction(0)) + b[g]
            total += (u[a][g] / cnt[g]) * activation(pre)
        wide.append(total)
    return orig, wide
