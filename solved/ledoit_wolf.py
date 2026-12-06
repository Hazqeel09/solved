"""Exact oracles for Ledoit-Wolf oracle shrinkage on finite probability spaces.

Reference: Ledoit and Wolf (2004), "A well-conditioned estimator for large-dimensional covariance
matrices", J. Multivariate Anal. 88, Theorem 2.1 (oracle intensity; the plug-in estimator is not
implemented here). The Marchenko-Pastur law is not implemented; `mp_edge_ratio` is only algebra.
"""

from __future__ import annotations

import itertools
from fractions import Fraction
from typing import Sequence

Matrix = list[list[Fraction]]


def _check_square(m: Sequence[Sequence[Fraction]]) -> None:
    if not m or any(len(row) != len(m) for row in m):
        raise ValueError("matrix must be nonempty and square")


def frobenius_sq(m: Sequence[Sequence[Fraction]]) -> Fraction:
    """Return the squared Frobenius norm."""
    return sum((v * v for row in m for v in row), Fraction(0))


def mat_sub(a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]) -> Matrix:
    """Return a - b."""
    return [[x - y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def scaled_identity(dim: int, mu: Fraction) -> Matrix:
    """Return mu * I of size dim."""
    return [[mu if i == j else Fraction(0) for j in range(dim)] for i in range(dim)]


def expected_matrix(outcomes: Sequence[tuple[Fraction, Matrix]]) -> Matrix:
    """Return E[S] for a finite law given as (weight, matrix) pairs."""
    _validate_law(outcomes)
    dim = len(outcomes[0][1])
    return [
        [sum((w * s[i][j] for w, s in outcomes), Fraction(0)) for j in range(dim)]
        for i in range(dim)
    ]


def _validate_law(outcomes: Sequence[tuple[Fraction, Matrix]]) -> None:
    if not outcomes or any(w < 0 for w, _ in outcomes) or sum(w for w, _ in outcomes) != 1:
        raise ValueError("weights must be nonnegative, nonempty, and sum to 1")
    for _, s in outcomes:
        _check_square(s)
        if len(s) != len(outcomes[0][1]):
            raise ValueError("all outcome matrices must have the same size")


def shrinkage_risk(
    outcomes: Sequence[tuple[Fraction, Matrix]],
    sigma: Matrix,
    mu: Fraction,
    rho: Fraction,
) -> Fraction:
    """Return E || rho*mu*I + (1-rho)*S - Sigma ||_F^2 by direct enumeration of the law of S."""
    _validate_law(outcomes)
    dim = len(sigma)
    _check_square(sigma)
    total = Fraction(0)
    for w, s in outcomes:
        est = [
            [rho * (mu if i == j else 0) + (1 - rho) * s[i][j] for j in range(dim)]
            for i in range(dim)
        ]
        total += w * frobenius_sq(mat_sub(est, sigma))
    return total


def oracle_shrinkage(
    outcomes: Sequence[tuple[Fraction, Matrix]], sigma: Matrix, mu: Fraction
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Return (alpha2, beta2, rho_star, risk_star) of Ledoit-Wolf's oracle (Theorem 2.1).

    alpha2 = ||mu I - Sigma||^2, beta2 = E||S - Sigma||^2, rho_star = beta2/(alpha2+beta2),
    risk_star = alpha2*beta2/(alpha2+beta2). Requires E[S] = Sigma (unbiased) and
    alpha2 + beta2 > 0.
    """
    _validate_law(outcomes)
    if expected_matrix(outcomes) != [list(r) for r in sigma]:
        raise ValueError("S must be unbiased: E[S] == Sigma")
    dim = len(sigma)
    alpha2 = frobenius_sq(mat_sub(scaled_identity(dim, mu), sigma))
    beta2 = sum((w * frobenius_sq(mat_sub(s, sigma)) for w, s in outcomes), Fraction(0))
    if alpha2 + beta2 == 0:
        raise ValueError("alpha2 + beta2 must be positive")
    return alpha2, beta2, beta2 / (alpha2 + beta2), alpha2 * beta2 / (alpha2 + beta2)


def iid_sample_covariance_law(
    points: Sequence[tuple[Fraction, ...]], probs: Sequence[Fraction], n: int
) -> tuple[list[tuple[Fraction, Matrix]], Matrix]:
    """Return (law of the unbiased sample covariance of n iid draws, true covariance).

    `points` are vectors in R^d with probabilities `probs`; the sample covariance uses the
    1/(n-1) normalisation. The law is enumerated over all len(points)**n ordered samples.
    """
    if n < 2:
        raise ValueError("n must be at least 2")
    if not points or len(points) != len(probs) or any(p < 0 for p in probs):
        raise ValueError("points and probs must be nonempty, equal length, nonnegative")
    if sum(probs) != 1:
        raise ValueError("probs must sum to 1")
    dim = len(points[0])
    if any(len(pt) != dim for pt in points):
        raise ValueError("points must have equal dimension")
    mean = [sum((p * pt[k] for p, pt in zip(probs, points)), Fraction(0)) for k in range(dim)]
    true_cov = [
        [
            sum((p * (pt[i] - mean[i]) * (pt[j] - mean[j]) for p, pt in zip(probs, points)), 0)
            for j in range(dim)
        ]
        for i in range(dim)
    ]
    law: list[tuple[Fraction, Matrix]] = []
    for idx in itertools.product(range(len(points)), repeat=n):
        weight = Fraction(1)
        for t in idx:
            weight *= probs[t]
        if weight == 0:
            continue
        sample = [points[t] for t in idx]
        xbar = [sum((s[k] for s in sample), Fraction(0)) / n for k in range(dim)]
        cov = [
            [
                sum(((s[i] - xbar[i]) * (s[j] - xbar[j]) for s in sample), Fraction(0)) / (n - 1)
                for j in range(dim)
            ]
            for i in range(dim)
        ]
        law.append((weight, cov))
    return law, [[Fraction(v) for v in row] for row in true_cov]


def matrix_rank(m: Sequence[Sequence[Fraction]]) -> int:
    """Exact rank by Gaussian elimination over the rationals."""
    a = [list(map(Fraction, row)) for row in m]
    if not a:
        return 0
    rows, cols = len(a), len(a[0])
    rank = 0
    for col in range(cols):
        piv = next((r for r in range(rank, rows) if a[r][col] != 0), None)
        if piv is None:
            continue
        a[rank], a[piv] = a[piv], a[rank]
        for r in range(rows):
            if r != rank and a[r][col] != 0:
                f = a[r][col] / a[rank][col]
                a[r] = [u - f * w for u, w in zip(a[r], a[rank])]
        rank += 1
        if rank == rows:
            break
    return rank


def gram_rank(x: Sequence[Sequence[Fraction]]) -> int:
    """Return rank of X X^T for a p x n matrix X (rank <= min(p, n))."""
    gram = [[sum((a * b for a, b in zip(ri, rj)), Fraction(0)) for rj in x] for ri in x]
    return matrix_rank(gram)


def shrunk_condition_number(
    lmin: Fraction, lmax: Fraction, target_mu: Fraction, alpha: Fraction
) -> Fraction:
    """Return ((1-a) lmax + a mu) / ((1-a) lmin + a mu) for 0 < lmin < lmax, lmin <= mu <= lmax."""
    if lmin <= 0 or lmax <= lmin or not (lmin <= target_mu <= lmax) or not (0 < alpha < 1):
        raise ValueError("invalid eigenvalue or shrinkage inputs")
    one_m = Fraction(1, 1) - alpha
    return (one_m * lmax + alpha * target_mu) / (one_m * lmin + alpha * target_mu)


def mp_edge_ratio(sqrt_gamma: Fraction) -> Fraction:
    """Return ((1+s)/(1-s))^2 for s = sqrt(gamma) in (0, 1): the ratio of the Marchenko-Pastur
    support edges (1+s)^2 and (1-s)^2. Algebra only; the Marchenko-Pastur law is not used."""
    if not (0 < sqrt_gamma < 1):
        raise ValueError("sqrt_gamma must lie in (0, 1)")
    return ((1 + sqrt_gamma) / (1 - sqrt_gamma)) ** 2


def ridge_ratio(delta: Fraction, eig_lam: Fraction, reg_alpha: Fraction) -> Fraction:
    """Return delta^2 / (eig_lam + reg_alpha) for delta != 0, eig_lam >= 0, reg_alpha > 0."""
    if delta == 0 or eig_lam < 0 or reg_alpha <= 0:
        raise ValueError("require delta != 0, eig_lam >= 0, reg_alpha > 0")
    return (delta * delta) / (eig_lam + reg_alpha)
