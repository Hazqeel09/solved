"""Exact weighted-graph Laplacian quantities, brute-force Cheeger constant, and an exact
eigenvalue oracle for the generalized problem ``L x = lambda D x`` (rational arithmetic only)."""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from typing import Sequence


def _validate_symmetric_weights(weights: Sequence[Sequence[Fraction]]) -> int:
    n = len(weights)
    if n == 0 or any(len(row) != n for row in weights):
        raise ValueError("weights must be a non-empty square matrix")
    for i in range(n):
        for j in range(n):
            if weights[i][j] < 0:
                raise ValueError("edge weights must be non-negative")
            if weights[i][j] != weights[j][i]:
                raise ValueError("edge weight matrix must be symmetric")
    return n


def laplacian_energy(
    weights: Sequence[Sequence[Fraction]], x: Sequence[Fraction]
) -> tuple[Fraction, Fraction]:
    """Compute exact (x^T L x, (1/2) sum_{i,j} w_{ij} (x_i - x_j)^2)."""
    n = _validate_symmetric_weights(weights)
    if len(x) != n:
        raise ValueError("x must match matrix dimension")
    quad = sum(x[i] * sum(weights[i][j] * (x[i] - x[j]) for j in range(n)) for i in range(n))
    half_diff = sum(weights[i][j] * (x[i] - x[j]) ** 2 for i in range(n) for j in range(n)) / 2
    return quad, half_diff


def degree_vector(weights: Sequence[Sequence[Fraction]]) -> list[Fraction]:
    """Exact vertex degrees d_i = sum_j w_{ij}."""
    n = _validate_symmetric_weights(weights)
    return [sum(weights[i][j] for j in range(n)) for i in range(n)]


def cut_conductance_rayleigh(
    weights: Sequence[Sequence[Fraction]], subset: set[int]
) -> dict[str, Fraction]:
    """Exact Easy Cheeger cut indicator, Rayleigh quotient, and 2*phi(S) bound."""
    n = _validate_symmetric_weights(weights)
    if not subset or len(subset) >= n or any(i < 0 or i >= n for i in subset):
        raise ValueError("subset must be a proper non-empty subset of vertices")
    deg = degree_vector(weights)
    comp = set(range(n)) - subset
    vol_s = sum(deg[i] for i in subset)
    vol_sc = sum(deg[i] for i in comp)
    if vol_s <= 0 or vol_sc <= 0:
        raise ValueError("both sides of the cut must have positive volume")
    cut_s = sum(weights[i][j] for i in subset for j in comp)
    x_s = [Fraction(1, 1) / vol_s if i in subset else -Fraction(1, 1) / vol_sc for i in range(n)]
    _, energy = laplacian_energy(weights, x_s)
    denom = sum(deg[i] * x_s[i] * x_s[i] for i in range(n))
    orth = sum(deg[i] * x_s[i] for i in range(n))
    phi = cut_s / min(vol_s, vol_sc)
    return {
        "orth": orth,
        "rayleigh": energy / denom,
        "exact_formula": cut_s * (Fraction(1, 1) / vol_s + Fraction(1, 1) / vol_sc),
        "conductance": phi,
        "easy_cheeger_bound": 2 * phi,
    }


def normalized_rayleigh_quotient(
    weights: Sequence[Sequence[Fraction]], x: Sequence[Fraction]
) -> Fraction:
    """Exact normalized Rayleigh quotient E(x) / sum_i d_i x_i^2."""
    n = _validate_symmetric_weights(weights)
    if len(x) != n:
        raise ValueError("x must match matrix dimension")
    deg = degree_vector(weights)
    denom = sum(deg[i] * x[i] * x[i] for i in range(n))
    if denom <= 0:
        raise ValueError("degree-weighted norm must be strictly positive")
    _, energy = laplacian_energy(weights, x)
    return energy / denom


def min_sweep_conductance(
    weights: Sequence[Sequence[Fraction]], f: Sequence[Fraction]
) -> tuple[Fraction, Fraction]:
    """For nonincreasing f >= 0 with f[-1] = 0, return (min_prefix_phi, rayleigh_quotient)."""
    n = _validate_symmetric_weights(weights)
    if n < 2 or len(f) != n:
        raise ValueError("n must be >= 2 and f must match matrix dimension")
    if f[-1] != 0 or any(v < 0 for v in f) or any(f[i] < f[i + 1] for i in range(n - 1)):
        raise ValueError("f must be nonnegative, nonincreasing, and end at 0")
    deg = degree_vector(weights)
    phis: list[Fraction] = []
    for k in range(n - 1):
        vol_k = sum(deg[i] for i in range(k + 1))
        if vol_k <= 0:
            raise ValueError("prefix volume must be positive")
        cut_k = sum(weights[i][j] for i in range(k + 1) for j in range(k + 1, n))
        phis.append(cut_k / vol_k)
    return min(phis), normalized_rayleigh_quotient(weights, f)


def _validate_positive_degrees(weights: Sequence[Sequence[Fraction]]) -> list[Fraction]:
    deg = degree_vector(weights)
    if any(d <= 0 for d in deg):
        raise ValueError("every vertex must have positive degree")
    return deg


def cheeger_constant(weights: Sequence[Sequence[Fraction]]) -> tuple[Fraction, frozenset[int]]:
    """Exact h = min cut(S)/vol(S) over all S with 0 < vol(S) and 2 vol(S) <= vol(V) (brute force).

    Returns (h, a minimising set). Raises ValueError if no admissible set exists.
    """
    n = _validate_symmetric_weights(weights)
    deg = degree_vector(weights)
    total = sum(deg)
    best: tuple[Fraction, frozenset[int]] | None = None
    for size in range(1, n + 1):
        for subset in combinations(range(n), size):
            vol = sum(deg[i] for i in subset)
            if vol <= 0 or 2 * vol > total:
                continue
            members = set(subset)
            cut = sum(weights[i][j] for i in members for j in range(n) if j not in members)
            value = cut / vol
            if best is None or value < best[0]:
                best = (value, frozenset(members))
    if best is None:
        raise ValueError("no set of positive volume at most half of the total volume")
    return best


def _charpoly(matrix: list[list[Fraction]]) -> list[Fraction]:
    """Coefficients (leading first) of det(t I - A) by Faddeev-LeVerrier, exact."""
    n = len(matrix)
    coeffs = [Fraction(1)]
    m = [[Fraction(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        # M_k = A M_{k-1} + c_{n-k+1} I
        am = [[sum(matrix[i][t] * m[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        for i in range(n):
            am[i][i] += coeffs[-1]
        m = am
        am2 = [[sum(matrix[i][t] * m[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        trace = sum(am2[i][i] for i in range(n))
        coeffs.append(-trace / k)
    return coeffs


def _sign_changes(coeffs: Sequence[Fraction]) -> int:
    signs = [c > 0 for c in coeffs if c != 0]
    return sum(1 for a, b in zip(signs, signs[1:], strict=False) if a != b)


def _num_positive_eigenvalues(matrix: list[list[Fraction]]) -> int:
    """Positive eigenvalues (with multiplicity) of a symmetric rational matrix.

    All roots of the characteristic polynomial are real, so Descartes' rule of signs is exact.
    """
    return _sign_changes(_charpoly(matrix))


def count_pencil_eigenvalues(
    weights: Sequence[Sequence[Fraction]], q: Fraction, strict: bool
) -> int:
    """Number of eigenvalues lambda (with multiplicity) of L x = lambda D x with lambda < q
    (strict=True) or lambda <= q (strict=False). Needs positive degrees; exact.

    By Sylvester's law of inertia this is the number of negative (resp. non-positive)
    eigenvalues of the symmetric matrix L - q D.
    """
    n = _validate_symmetric_weights(weights)
    deg = _validate_positive_degrees(weights)
    a = [
        [
            (deg[i] - weights[i][i] if i == j else -weights[i][j]) - (q * deg[i] if i == j else 0)
            for j in range(n)
        ]
        for i in range(n)
    ]
    neg_a = [[-v for v in row] for row in a]
    positive = _num_positive_eigenvalues(a)  # eigenvalues lambda > q
    negative = _num_positive_eigenvalues(neg_a)  # eigenvalues lambda < q
    if strict:
        return negative
    return n - positive


def lambda2_bracket(
    weights: Sequence[Sequence[Fraction]], width: Fraction = Fraction(1, 10**9)
) -> tuple[Fraction, Fraction]:
    """Rational interval [lo, hi] of length <= width containing the second smallest eigenvalue
    lambda_2 of L x = lambda D x (the variational lambda_2 of the Lean module, by Courant-Fischer).
    """
    n = _validate_symmetric_weights(weights)
    if n < 2:
        raise ValueError("need at least two vertices")
    _validate_positive_degrees(weights)
    lo, hi = Fraction(0), Fraction(2)  # eigenvalues of the pencil lie in [0, 2]
    # invariant: count(lambda <= lo-ish) < 2 <= count(lambda <= hi)
    while hi - lo > width:
        mid = (lo + hi) / 2
        if count_pencil_eigenvalues(weights, mid, strict=False) >= 2:
            hi = mid
        else:
            lo = mid
    return lo, hi


def cheeger_certificate(weights: Sequence[Sequence[Fraction]]) -> dict[str, object]:
    """Exactly decide lambda_2/2 <= h and h^2/2 <= lambda_2 for the given graph.

    ``h`` is the brute-force Cheeger constant, ``lambda_2`` is decided via eigenvalue counts
    (no floating point, no eigenvector). ``easy``: lambda_2 <= 2h. ``hard``: lambda_2 >= h^2/2.
    """
    h, subset = cheeger_constant(weights)
    easy = count_pencil_eigenvalues(weights, 2 * h, strict=False) >= 2
    hard = count_pencil_eigenvalues(weights, h * h / 2, strict=True) <= 1
    return {"h": h, "set": subset, "easy": easy, "hard": hard}
