"""Exact LLL reduction and independent oracles for integer lattices (Fractions only)."""

from __future__ import annotations

from fractions import Fraction
from math import isqrt
from typing import Sequence

IntVec = Sequence[int]


def _dot(u: Sequence, v: Sequence):
    return sum(a * b for a, b in zip(u, v))


def _check_basis(basis: Sequence[IntVec]) -> None:
    if not basis:
        raise ValueError("basis must be nonempty")
    n = len(basis[0])
    if any(len(b) != n for b in basis):
        raise ValueError("basis vectors must have equal length")
    if len(basis) > n:
        raise ValueError("more vectors than dimensions: linearly dependent")
    if any(not isinstance(x, int) for b in basis for x in b):
        raise ValueError("integer entries required")


def _check_delta(delta: Fraction) -> None:
    if not Fraction(1, 4) < delta <= 1:
        raise ValueError("delta must lie in (1/4, 1]")


def gram_schmidt(basis: Sequence[IntVec]):
    """Return ``(bs, mu, norms_sq)``: exact Gram-Schmidt vectors, coefficients
    ``mu[i][k] = <b_i, b*_k> / <b*_k, b*_k>`` and squared norms. Raises on dependence."""
    _check_basis(basis)
    bs: list[list[Fraction]] = []
    mu: list[list[Fraction]] = []
    nsq: list[Fraction] = []
    for i, b in enumerate(basis):
        v = [Fraction(x) for x in b]
        row = []
        for k in range(i):
            m = _dot(b, bs[k]) / nsq[k]
            row.append(m)
            v = [x - m * y for x, y in zip(v, bs[k])]
        n2 = _dot(v, v)
        if n2 == 0:
            raise ValueError("basis vectors are linearly dependent")
        bs.append(v)
        mu.append(row)
        nsq.append(n2)
    return bs, mu, nsq


def is_lll_reduced(basis: Sequence[IntVec], delta: Fraction = Fraction(3, 4)) -> bool:
    """Size-reduction ``|mu_ik| <= 1/2`` and Lovasz ``delta |b*_i|^2 <= |b*_{i+1} + mu b*_i|^2``
    in the exact form ``(delta - mu_{i+1,i}^2) |b*_i|^2 <= |b*_{i+1}|^2``."""
    _check_delta(delta)
    _, mu, nsq = gram_schmidt(basis)
    for i in range(len(basis)):
        if any(abs(m) > Fraction(1, 2) for m in mu[i]):
            return False
    return all((delta - mu[i + 1][i] ** 2) * nsq[i] <= nsq[i + 1] for i in range(len(basis) - 1))


def _round(x: Fraction) -> int:
    return (2 * x.numerator + x.denominator) // (2 * x.denominator)  # floor(x + 1/2)


def lll_reduce(basis: Sequence[IntVec], delta: Fraction = Fraction(3, 4)) -> list[list[int]]:
    """Textbook LLL (Lenstra-Lenstra-Lovasz 1982) with exact rational Gram-Schmidt, recomputed
    after each change (slow but simple and certain). Returns a delta-LLL-reduced basis of the
    same lattice."""
    _check_delta(delta)
    b = [list(v) for v in basis]
    gram_schmidt(b)  # validates
    n = len(b)
    k = 1
    while k < n:
        _, mu, nsq = gram_schmidt(b)
        for j in range(k - 1, -1, -1):
            q = _round(mu[k][j])
            if q:
                b[k] = [x - q * y for x, y in zip(b[k], b[j])]
                _, mu, nsq = gram_schmidt(b)
        if (delta - mu[k][k - 1] ** 2) * nsq[k - 1] <= nsq[k]:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            k = max(k - 1, 1)
    return b


def lll_first_vector_factor(delta: Fraction, n: int) -> Fraction:
    """Squared approximation factor ``(4 / (4 delta - 1))^(n - 1)`` of the first vector."""
    _check_delta(delta)
    if n < 1:
        raise ValueError("n must be >= 1")
    return (Fraction(4) / (4 * delta - 1)) ** (n - 1)


def gram_det(basis: Sequence[IntVec]) -> int:
    """Exact determinant of the Gram matrix ``B B^T`` (integer), by fraction-free elimination
    of the exact rational matrix."""
    n = len(basis)
    g = [[Fraction(_dot(basis[i], basis[j])) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if g[r][c] != 0), None)
        if piv is None:
            return 0
        if piv != c:
            g[c], g[piv] = g[piv], g[c]
            det = -det
        det *= g[c][c]
        for r in range(c + 1, n):
            f = g[r][c] / g[c][c]
            g[r] = [x - f * y for x, y in zip(g[r], g[c])]
    return int(det)


def shortest_vector_sq(basis: Sequence[IntVec]) -> int:
    """Exact ``lambda_1^2`` of the lattice by exhaustive enumeration.

    Independent of LLL: any lattice vector ``v = sum z_i b_i`` with ``|v|^2 <= M`` has
    ``z_i^2 <= M (G^{-1})_{ii}`` (Cauchy-Schwarz with the dual basis), with ``M = min |b_i|^2``;
    all integer points in that box are enumerated.
    """
    _check_basis(basis)
    n = len(basis)
    gs, _, _ = gram_schmidt(basis)
    m = min(_dot(b, b) for b in basis)
    # inverse Gram matrix diagonal via exact Gauss-Jordan
    g = [[Fraction(_dot(basis[i], basis[j])) for j in range(n)] for i in range(n)]
    aug = [g[i] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if aug[r][c] != 0)
        aug[c], aug[p] = aug[p], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                f = aug[r][c]
                aug[r] = [x - f * y for x, y in zip(aug[r], aug[c])]
    bound = []
    for i in range(n):
        val = m * aug[i][n + i]
        bound.append(isqrt(val.numerator // val.denominator))
    best = m
    dim = len(basis[0])

    def rec(i: int, acc: list[int]) -> None:
        nonlocal best
        if i == n:
            if any(acc):
                best = min(best, _dot(acc, acc))
            return
        for z in range(-bound[i], bound[i] + 1):
            rec(i + 1, [a + z * x for a, x in zip(acc, basis[i])])

    rec(0, [0] * dim)
    del gs
    return best


def same_lattice(a: Sequence[IntVec], b: Sequence[IntVec]) -> bool:
    """True iff ``a`` and ``b`` generate the same lattice (square, full-rank case only):
    ``|det|`` equal and ``b A^{-1}`` integral."""
    n = len(a)
    if len(b) != n or any(len(r) != n for r in list(a) + list(b)):
        raise ValueError("square bases of equal size required")
    # solve X a = b over Q
    aug = [
        [Fraction(a[j][i]) for j in range(n)] + [Fraction(int(i == r)) for r in range(n)]
        for i in range(n)
    ]  # transpose of a, augmented with identity
    for c in range(n):
        p = next((r for r in range(c, n) if aug[r][c] != 0), None)
        if p is None:
            raise ValueError("singular basis")
        aug[c], aug[p] = aug[p], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                f = aug[r][c]
                aug[r] = [x - f * y for x, y in zip(aug[r], aug[c])]
    inv_at = [row[n:] for row in aug]  # (a^T)^{-1}
    # coefficients of each b-row in the a-basis: x = (a^T)^{-1} b_row
    for row in b:
        coeffs = [_dot(inv_at[i], row) for i in range(n)]
        if any(c.denominator != 1 for c in coeffs):
            return False
    return abs(round(_det(a))) == abs(round(_det(b)))


def _det(m: Sequence[IntVec]) -> Fraction:
    n = len(m)
    g = [[Fraction(x) for x in r] for r in m]
    det = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if g[r][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            g[c], g[p] = g[p], g[c]
            det = -det
        det *= g[c][c]
        for r in range(c + 1, n):
            f = g[r][c] / g[c][c]
            g[r] = [x - f * y for x, y in zip(g[r], g[c])]
    return det


def hadamard_holds(basis: Sequence[IntVec]) -> bool:
    """Exact check of Hadamard's inequality ``det(B)^2 <= prod |b_i|^2`` (square ``B``)."""
    n = len(basis)
    if any(len(r) != n for r in basis):
        raise ValueError("square basis required")
    prod = 1
    for b in basis:
        prod *= _dot(b, b)
    d = _det(basis)
    return d * d <= prod


def hadamard_gap(basis: Sequence[IntVec]) -> int:
    """Exact ``prod |b_i|^2 - det(B)^2`` (nonnegative; zero iff the rows are orthogonal)."""
    if any(len(r) != len(basis) for r in basis):
        raise ValueError("square basis required")
    prod = 1
    for b in basis:
        prod *= _dot(b, b)
    d = _det(basis)
    return int(prod - d * d)


def gauss_hermite_gap(g11: int, g12: int, g22: int) -> int:
    """Exact ``4 (g11 g22 - g12^2) - 3 g11^2`` (zero iff ``n1^2 = (2/sqrt3) covolume``)."""
    if not (g11 > 0 and abs(2 * g12) <= g11 <= g22):
        raise ValueError("Gram matrix is not Gauss reduced")
    return 4 * (g11 * g22 - g12 * g12) - 3 * g11 * g11


def gauss_hermite_holds(g11: int, g12: int, g22: int) -> bool:
    """For a Gram matrix with ``|2 g12| <= g11 <= g22`` (Gauss reduced), check
    ``3 g11^2 <= 4 (g11 g22 - g12^2)``, i.e. ``n1^2 <= (2/sqrt3) covolume``, exactly."""
    if not (g11 > 0 and abs(2 * g12) <= g11 <= g22):
        raise ValueError("Gram matrix is not Gauss reduced")
    return 3 * g11 * g11 <= 4 * (g11 * g22 - g12 * g12)


def lovasz_swap_ratio(n1_sq: Fraction, n2_proj_sq: Fraction) -> Fraction:
    """Ratio ``n2_proj_sq / n1_sq`` (division only; the swap-step rearrangement)."""
    if n1_sq <= 0 or n2_proj_sq < 0:
        raise ValueError("n1_sq > 0 and n2_proj_sq >= 0 required")
    return n2_proj_sq / n1_sq
