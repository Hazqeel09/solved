"""Binary floating-point format oracles: Sterbenz's lemma and round-to-odd double rounding.

A format ``(p, emin)`` contains the numbers ``m * 2**e`` with integers ``|m| < 2**p`` and
``e >= emin`` (``p``-bit significands, gradual underflow, no overflow bound). All arithmetic is
exact (``fractions.Fraction``). The functions ``round_nearest_even`` and ``round_to_odd`` are
defined by enumerating the format's numbers and inspecting the two neighbours of ``x``; the
scaled integer-grid versions ``round_ne_scaled`` / ``round_odd_scaled`` follow the Lean
definitions and are cross-checked against the enumeration in the tests.
"""

from __future__ import annotations

import math
from bisect import bisect_left
from fractions import Fraction
from typing import Sequence


def _check_format(p: int, emin: int) -> None:
    if not isinstance(p, int) or p < 2:
        raise ValueError("precision p must be an integer >= 2")
    if not isinstance(emin, int):
        raise ValueError("emin must be an integer")


def is_float(x: Fraction, p: int, emin: int) -> bool:
    """Whether ``x = m * 2**e`` with integers ``|m| < 2**p`` and ``e >= emin``.

    Decided from the odd part of ``x``: write ``x = n * 2**e`` with ``n`` odd; then ``x`` is in
    the format iff ``e >= emin`` and ``|n| < 2**p`` (any other representation has a smaller
    exponent and a larger significand), or ``x = 0``.
    """
    _check_format(p, emin)
    x = Fraction(x)
    if x == 0:
        return True
    num, den = x.numerator, x.denominator
    if den & (den - 1):  # denominator not a power of two
        return False
    e = -(den.bit_length() - 1)
    num_abs = abs(num)
    tz = (num_abs & -num_abs).bit_length() - 1
    n_odd = num_abs >> tz
    e += tz
    return e >= emin and n_odd < 2**p


def float_values(p: int, emin: int, emax: int) -> list[Fraction]:
    """All nonnegative format numbers ``m * 2**e`` with ``emin <= e <= emax``, sorted."""
    _check_format(p, emin)
    if emax < emin:
        raise ValueError("emax must be >= emin")
    vals = {Fraction(m) * Fraction(2) ** e for e in range(emin, emax + 1) for m in range(2**p)}
    return sorted(vals)


def significand(v: Fraction, p: int, emin: int) -> int:
    """Integer significand of a positive format number in its normalized (or subnormal) form."""
    _check_format(p, emin)
    if v <= 0 or not is_float(v, p, emin):
        raise ValueError("v must be a positive format number")
    # floor(log2 v) from exact integer arithmetic
    fl = v.numerator.bit_length() - v.denominator.bit_length()
    if Fraction(2) ** fl > v:
        fl -= 1
    e = max(emin, fl - p + 1)
    m = v / Fraction(2) ** e
    assert m.denominator == 1
    return int(m)


def _neighbours(x: Fraction, values: Sequence[Fraction]) -> tuple[Fraction, Fraction]:
    if x < 0 or x > values[-1]:
        raise ValueError("x outside the enumerated range")
    i = bisect_left(values, x)
    if values[i] == x:
        return x, x
    return values[i - 1], values[i]


def round_nearest_even(x: Fraction, values: Sequence[Fraction], p: int, emin: int) -> Fraction:
    """Round-to-nearest, ties to the neighbour with even significand (enumeration oracle)."""
    lo, hi = _neighbours(Fraction(x), values)
    if lo == hi:
        return lo
    if x - lo < hi - x:
        return lo
    if hi - x < x - lo:
        return hi
    lo_even = lo == 0 or significand(lo, p, emin) % 2 == 0
    return lo if lo_even else hi


def round_to_odd(x: Fraction, values: Sequence[Fraction], p: int, emin: int) -> Fraction:
    """Round-to-odd: ``x`` if representable, else the neighbour with odd significand."""
    lo, hi = _neighbours(Fraction(x), values)
    if lo == hi:
        return lo
    if lo > 0 and significand(lo, p, emin) % 2 == 1:
        return lo
    return hi


def round_ne_scaled(t: Fraction) -> int:
    """Nearest integer to ``t``, ties to even (mirrors Lean ``roundNE``)."""
    t = Fraction(t)
    n = math.floor(t)
    frac = t - n
    if frac < Fraction(1, 2):
        return n
    if frac > Fraction(1, 2):
        return n + 1
    return n if n % 2 == 0 else n + 1


def round_odd_scaled(s: Fraction) -> int:
    """``s`` if an integer, else the odd one of ``floor(s), floor(s) + 1`` (Lean ``roundOdd``)."""
    s = Fraction(s)
    n = math.floor(s)
    if s == n:
        return n
    return n if n % 2 == 1 else n + 1


def double_round_scaled(t: Fraction, extra_bits: int) -> int:
    """``round_ne_scaled(round_odd_scaled(2**j * t) / 2**j)`` with ``j = extra_bits``."""
    if extra_bits < 0:
        raise ValueError("extra_bits must be nonnegative")
    scale = 2**extra_bits
    return round_ne_scaled(Fraction(round_odd_scaled(scale * Fraction(t)), scale))


def sterbenz_difference(x: Fraction, y: Fraction, p: int, emin: int) -> Fraction:
    """Return ``x - y`` for format numbers with ``y/2 <= x <= 2*y`` (Sterbenz); it is exact.

    Raises ``ValueError`` if an input is not a format number or the factor-two hypothesis fails.
    """
    x, y = Fraction(x), Fraction(y)
    if not (is_float(x, p, emin) and is_float(y, p, emin)):
        raise ValueError("x and y must be format numbers")
    if not (y / 2 <= x <= 2 * y):
        raise ValueError("Sterbenz hypothesis y/2 <= x <= 2y fails")
    return x - y


def round_to_nearest_grid(x: Fraction, grid_u: Fraction) -> tuple[int, Fraction]:
    """Return ``k = floor(x/u + 1/2)`` (ties upward) and the residual ``x - k*u``."""
    if grid_u <= 0:
        raise ValueError("grid_u must be positive")
    k = math.floor(x / grid_u + Fraction(1, 2))
    return k, x - Fraction(k, 1) * grid_u


def argmax_margin_preserved(
    scores: Sequence[Fraction], quantized: Sequence[Fraction], delta: Fraction
) -> bool:
    """Whether the strict unique top-1 index of ``scores`` stays top-1 in ``quantized``."""
    if len(scores) < 2 or len(scores) != len(quantized) or delta < 0:
        raise ValueError("require equal-length sequences of len >= 2 and delta >= 0")
    if any(abs(q - z) > delta for z, q in zip(scores, quantized)):
        raise ValueError("quantization error exceeds delta")
    best_idx = max(range(len(scores)), key=lambda i: scores[i])
    return all(quantized[i] < quantized[best_idx] for i in range(len(scores)) if i != best_idx)


def cancellation_condition_number(x: Fraction, y: Fraction) -> Fraction:
    """Return the addition condition number ``(|x| + |y|) / |x + y|``."""
    if x + y == 0:
        raise ValueError("x + y must be nonzero")
    return (abs(x) + abs(y)) / abs(x + y)
