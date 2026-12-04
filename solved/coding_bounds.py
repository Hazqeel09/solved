"""Exact integer and rational oracles for Singleton, Plotkin, Hamming, and GV bounds."""

from __future__ import annotations

import math
from fractions import Fraction


def singleton_ceiling(q: int, n: int, d: int) -> int:
    """Return exact Singleton bound q^(n - d + 1)."""
    if q < 2 or not (1 <= d <= n):
        raise ValueError("require q >= 2 and 1 <= d <= n")
    return q ** (n - d + 1)


def plotkin_binary_ceiling(n: int, d: int) -> Fraction:
    """Return exact binary Plotkin bound 2d / (2d - n) when 2d > n."""
    if n < 1 or 2 * d <= n:
        raise ValueError("require n >= 1 and 2*d > n")
    return Fraction(2 * d, 2 * d - n)


def hamming_ball_volume(q: int, n: int, radius: int) -> int:
    """Return exact q-ary Hamming ball volume sum_{j=0}^radius C(n, j) (q - 1)^j."""
    if q < 2 or n < 0 or not (0 <= radius <= n):
        raise ValueError("require q >= 2 and 0 <= radius <= n")
    return sum(math.comb(n, j) * ((q - 1) ** j) for j in range(radius + 1))


def sphere_packing_and_gv_bounds(q: int, n: int, d: int) -> tuple[Fraction, Fraction]:
    """Return (gv_lower_bound = q^n / Vol(d - 1), hamming_upper_bound = q^n / Vol((d - 1)//2))."""
    if q < 2 or not (1 <= d <= n):
        raise ValueError("require q >= 2 and 1 <= d <= n")
    total = Fraction(q**n, 1)
    gv_lb = total / Fraction(hamming_ball_volume(q, n, d - 1), 1)
    ham_ub = total / Fraction(hamming_ball_volume(q, n, (d - 1) // 2), 1)
    return gv_lb, ham_ub
