"""Exact integer oracles for the Singleton, Plotkin, Hamming and Gilbert-Varshamov bounds.

Words are tuples over ``range(q)``.  Everything here is exact integer / ``Fraction``
arithmetic; the brute-force helpers enumerate the actual objects on small cases and are used
by the tests as independent oracles for the closed-form bounds.
"""

from __future__ import annotations

import itertools
import math
from fractions import Fraction

Word = tuple[int, ...]


def hamming_distance(u: Word, v: Word) -> int:
    """Return the number of coordinates in which equal-length words ``u`` and ``v`` differ."""
    if len(u) != len(v):
        raise ValueError("words must have equal length")
    return sum(1 for a, b in zip(u, v, strict=True) if a != b)


def all_words(q: int, n: int) -> list[Word]:
    """Return all ``q**n`` words of length ``n`` over ``range(q)`` (lexicographic order)."""
    if q < 1 or n < 0:
        raise ValueError("require q >= 1 and n >= 0")
    return list(itertools.product(range(q), repeat=n))


def min_distance(code: list[Word]) -> int | None:
    """Return the minimum pairwise distance of ``code`` (``None`` if fewer than 2 words)."""
    if len(set(code)) != len(code):
        raise ValueError("code words must be distinct")
    if len(code) < 2:
        return None
    return min(hamming_distance(u, v) for u, v in itertools.combinations(code, 2))


def singleton_ceiling(q: int, n: int, d: int) -> int:
    """Return the Singleton bound ``q**(n - d + 1)`` on ``|C|`` (``1 <= d <= n``, ``q >= 2``)."""
    if q < 2 or not (1 <= d <= n):
        raise ValueError("require q >= 2 and 1 <= d <= n")
    return q ** (n - d + 1)


def plotkin_binary_ceiling(n: int, d: int) -> Fraction:
    """Return the binary Plotkin bound ``2d / (2d - n)`` on ``|C|`` when ``2d > n``."""
    if n < 1 or 2 * d <= n:
        raise ValueError("require n >= 1 and 2*d > n")
    return Fraction(2 * d, 2 * d - n)


def hamming_ball_volume(q: int, n: int, radius: int) -> int:
    """Return ``sum_{i=0}^{radius} C(n, i) (q-1)^i`` (``C(n, i) = 0`` for ``i > n``)."""
    if q < 2 or n < 0 or radius < 0:
        raise ValueError("require q >= 2, n >= 0 and radius >= 0")
    return sum(math.comb(n, j) * ((q - 1) ** j) for j in range(radius + 1))


def hamming_ball(center: Word, q: int, radius: int) -> list[Word]:
    """Enumerate the Hamming ball of ``radius`` around ``center`` by brute force."""
    if radius < 0:
        raise ValueError("radius must be >= 0")
    return [w for w in all_words(q, len(center)) if hamming_distance(center, w) <= radius]


def sphere_packing_and_gv_bounds(q: int, n: int, d: int) -> tuple[Fraction, Fraction]:
    """Return ``(q^n / V(d-1), q^n / V((d-1)//2))``.

    The first is the Gilbert-Varshamov lower bound for the maximum size ``A_q(n, d)`` (a lower
    bound on the ideal quantity, so a code with at least this many words exists); the second
    is the Hamming sphere-packing upper bound on ``A_q(n, d)``.
    """
    if q < 2 or not (1 <= d <= n):
        raise ValueError("require q >= 2 and 1 <= d <= n")
    total = Fraction(q**n, 1)
    gv_lb = total / hamming_ball_volume(q, n, d - 1)
    ham_ub = total / hamming_ball_volume(q, n, (d - 1) // 2)
    return gv_lb, ham_ub


def max_code_size(q: int, n: int, d: int) -> int:
    """Return the exact maximum size ``A_q(n, d)`` of a code with minimum distance ``>= d``.

    Brute-force maximum clique (branch and bound on bitmasks) in the graph whose vertices are
    all words and whose edges join words at distance ``>= d``.  Exponential: intended for
    ``q**n`` up to about 64.
    """
    if q < 1 or n < 0 or d < 1:
        raise ValueError("require q >= 1, n >= 0, d >= 1")
    words = all_words(q, n)
    size = len(words)
    adj = [0] * size
    for i, u in enumerate(words):
        for j, v in enumerate(words):
            if i != j and hamming_distance(u, v) >= d:
                adj[i] |= 1 << j
    best = 0

    def extend(count: int, cand: int) -> None:
        nonlocal best
        if count > best:
            best = count
        while cand:
            if count + cand.bit_count() <= best:
                return
            low = cand & -cand
            i = low.bit_length() - 1
            cand &= ~low
            extend(count + 1, cand & adj[i])

    extend(0, (1 << size) - 1)
    return best


def greedy_lexicode(q: int, n: int, d: int) -> list[Word]:
    """Return the lexicographic greedy code: scan words in order, keep those at distance >= d.

    The result is a maximal code (no word can be added), which is exactly the
    Gilbert-Varshamov construction: every word is within distance ``d - 1`` of a codeword.
    """
    if q < 1 or n < 0 or d < 1:
        raise ValueError("require q >= 1, n >= 0, d >= 1")
    code: list[Word] = []
    for w in all_words(q, n):
        if all(hamming_distance(w, c) >= d for c in code):
            code.append(w)
    return code
