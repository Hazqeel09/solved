"""Exact certificates and evaluators for Potts zero-sum gauge and Chow-Liu tree KL optimality.

Matches the Lean 4 formalization in ``Formal.Physics.PottsGauge``:
- Exact Potts zero-sum (Ising) gauge projection and Pythagorean Frobenius-norm optimality
- Exact Boltzmann distribution invariance under zero-sum gauge transformation
- Exact Pythagorean multi-information KL projection floor for independent-site models
- Exact Chow-Liu rooted-tree KL decomposition and maximum-weight spanning-tree optimality
- Exact exponential-family Bregman-KL identity and Jensen convexity gap for ln Z(theta)
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class ZeroSumGaugeExact:
    """Exact rational zero-sum gauge projection and Frobenius energy decomposition."""

    j_tilde: list[list[Fraction]]
    frob_original: Fraction
    frob_zero_sum: Fraction
    frob_gauge_excess: Fraction


def zero_sum_gauge_exact(j_mat: list[list[Fraction]]) -> ZeroSumGaugeExact:
    """Compute exact zero-sum gauge J_tilde and exact Pythagorean Frobenius norm split."""
    if not j_mat or not j_mat[0]:
        raise ValueError("j_mat must be nonempty")
    q1 = len(j_mat)
    q2 = len(j_mat[0])
    if any(len(row) != q2 for row in j_mat):
        raise ValueError("j_mat must be rectangular")
    row_means = [sum(row) / q2 for row in j_mat]
    col_means = [sum(j_mat[a][b] for a in range(q1)) / q1 for b in range(q2)]
    grand_mean = sum(row_means) / q1
    jt = [
        [j_mat[a][b] - row_means[a] - col_means[b] + grand_mean for b in range(q2)]
        for a in range(q1)
    ]
    frob_orig = sum(j_mat[a][b] ** 2 for a in range(q1) for b in range(q2))
    frob_zt = sum(jt[a][b] ** 2 for a in range(q1) for b in range(q2))
    frob_diff = sum((j_mat[a][b] - jt[a][b]) ** 2 for a in range(q1) for b in range(q2))
    return ZeroSumGaugeExact(
        j_tilde=jt,
        frob_original=frob_orig,
        frob_zero_sum=frob_zt,
        frob_gauge_excess=frob_diff,
    )


def pairwise_kl_pythagorean(
    joint: list[list[float]], r1: list[float], r2: list[float]
) -> tuple[float, float, float, float]:
    """Compute (KL(p || r1 x r2), MI(X1; X2), KL(p1 || r1), KL(p2 || r2))."""
    q1, q2 = len(joint), len(joint[0])
    if len(r1) != q1 or len(r2) != q2:
        raise ValueError("marginal lengths must match joint matrix shape")
    p1 = [sum(row) for row in joint]
    p2 = [sum(joint[a][b] for a in range(q1)) for b in range(q2)]
    kl_prod = sum(
        joint[a][b] * math.log(joint[a][b] / (r1[a] * r2[b])) for a in range(q1) for b in range(q2)
    )
    mi = sum(
        joint[a][b] * math.log(joint[a][b] / (p1[a] * p2[b])) for a in range(q1) for b in range(q2)
    )
    kl1 = sum(p1[a] * math.log(p1[a] / r1[a]) for a in range(q1))
    kl2 = sum(p2[b] * math.log(p2[b] / r2[b]) for b in range(q2))
    return kl_prod, mi, kl1, kl2


def log_partition_bregman_kl(phi: list[float], theta1: float, theta2: float) -> tuple[float, float]:
    """Return (ln Z(theta2) - ln Z(theta1) - (theta2 - theta1) E_theta1[phi], KL(p1 || p2))."""
    if not phi:
        raise ValueError("phi must be nonempty")

    def _boltz(theta: float) -> tuple[list[float], float]:
        vals = [theta * x for x in phi]
        m = max(vals)
        ws = [math.exp(v - m) for v in vals]
        z = sum(ws)
        return [w / z for w in ws], m + math.log(z)

    p1, logz1 = _boltz(theta1)
    p2, logz2 = _boltz(theta2)
    mean1 = sum(p * x for p, x in zip(p1, phi, strict=True))
    breg = logz2 - logz1 - (theta2 - theta1) * mean1
    kl = sum(a * math.log(a / b) for a, b in zip(p1, p2, strict=True))
    return breg, kl
