"""Energy of an integral circulant graph from its actual adjacency spectrum.

This is an independent oracle for the Ramanujan-sum formula used elsewhere in the repository
(`solved.icg_energy.direct_energy`, `solved.lean_icg`). It never uses Ramanujan sums.

ICG(n, S) is the circulant graph on Z_n with x ~ y iff gcd(x - y, n) is in S, where S is a set of
proper divisors of n. Its adjacency matrix is circulant, so the vectors (exp(2 pi i j k / n))_j are
eigenvectors, with eigenvalue (for the symmetric connection set C = {j : gcd(j, n) in S})

    lambda_k = sum_{j in C} cos(2 pi j k / n)          (k = 0, ..., n - 1).

Each lambda_k is evaluated in `mpmath.iv` interval arithmetic at the default precision (the code never assigns the global precision). The graph is integral (So's theorem), and rounding an enclosure to an integer is valid only because
the true eigenvalue is an integer. The code therefore requires every enclosure to be narrower than 1/4
and to contain an integer, and raises otherwise; this guards the arithmetic, not the integrality. The energy is then the exact integer
sum_k |lambda_k|. The checks sum lambda_k = 0 and sum lambda_k^2 = n |C| (trace of A and of A^2)
are exact integer identities that guard the eigenvalue list itself.
"""

from math import gcd

from mpmath import iv


def _validate(n, divisors):
    if not isinstance(n, int) or isinstance(n, bool) or n < 2:
        raise ValueError("n must be an integer >= 2")
    out = set()
    for d in divisors:
        if not isinstance(d, int) or isinstance(d, bool) or d < 1 or d >= n or n % d:
            raise ValueError(f"{d!r} is not a proper divisor of {n}")
        out.add(d)
    return out


def _cos_table(n):
    """Interval enclosures of cos(2 pi r / n) for r = 0..n-1."""
    two_pi_over_n = 2 * iv.pi / n
    return [iv.cos(two_pi_over_n * r) for r in range(n)]


def _round_enclosure(x):
    lo, hi = x.a, x.b
    if hi - lo > 0.25:
        raise ArithmeticError("eigenvalue enclosure too wide")
    r = round(float(x.mid))
    if not (lo <= r <= hi):
        raise ArithmeticError("eigenvalue enclosure contains no integer")
    return r


def cell_eigenvalues(n):
    """For each divisor d of n (d < n) and each k in Z_n, the integer sum of cos(2 pi j k / n) over
    j in Z_n with gcd(j, n) = d. Returns a dict {d: [value for k in range(n)]}.

    The eigenvalue of ICG(n, S) at k is the sum of these over d in S, by linearity.
    """
    if not isinstance(n, int) or isinstance(n, bool) or n < 2:
        raise ValueError("n must be an integer >= 2")
    table = _cos_table(n)
    out = {}
    for d in range(1, n):
        if n % d:
            continue
        js = [j for j in range(n) if gcd(j, n) == d]
        row = []
        for k in range(n):
            acc = iv.mpf(0)
            for j in js:
                acc += table[(j * k) % n]
            row.append(_round_enclosure(acc))
        out[d] = row
    return out


def spectrum(n, divisors, cells=None):
    """The n eigenvalues (integers, in the order k = 0..n-1) of ICG(n, divisors)."""
    ds = _validate(n, divisors)
    cells = cell_eigenvalues(n) if cells is None else cells
    return [sum(cells[d][k] for d in ds) for k in range(n)]


def energy(n, divisors, cells=None):
    """sum_k |lambda_k| for ICG(n, divisors), after checking the trace identities."""
    ds = _validate(n, divisors)
    cells = cell_eigenvalues(n) if cells is None else cells
    lam = spectrum(n, ds, cells)
    degree = sum(1 for j in range(n) if gcd(j, n) in ds)
    if sum(lam) != 0 or sum(v * v for v in lam) != n * degree:
        raise ArithmeticError("spectrum fails the trace identities")
    return sum(abs(v) for v in lam)
