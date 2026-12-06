"""Exact multi-species equilibrium Hopfield barriers and occupancy-threshold limits.

Companion to ``results/equilibrium-hopfield-barrier/PROOF.md`` and the Lean 4 / Mathlib
formalization in ``formal/Formal/Biophysics/HopfieldBarrier.lean``.

Exact rational ``fractions.Fraction`` arithmetic is used for equilibrium polynomial evaluation,
semilog derivatives, superselectivity, and multi-species fold-change capacities; transcendental
quantities (``tanh``, ``sqrt``, ``log``) are evaluated for separation ceilings and minimum valency.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Mapping, Sequence
from fractions import Fraction


def _to_fraction(name: str, value: Fraction | int | float | str) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if isinstance(value, (int, str)):
        return Fraction(value)
    if isinstance(value, float):
        return Fraction(str(value))
    raise TypeError(f"{name} must be rational-convertible, got {type(value).__name__}")


def _check_1d_coeffs(
    alpha: Sequence[Fraction | int | float | str],
    beta: Sequence[Fraction | int | float | str],
) -> tuple[list[Fraction], list[Fraction]]:
    if not alpha or len(alpha) != len(beta):
        raise ValueError("alpha and beta must be non-empty sequences of equal length")
    af = [_to_fraction("alpha", v) for v in alpha]
    bf = [_to_fraction("beta", v) for v in beta]
    for i, (a, b) in enumerate(zip(af, bf)):
        if a < 0 or a > b:
            raise ValueError(
                f"equilibrium constraint 0 <= alpha_i <= beta_i failed at i={i}: {a}, {b}"
            )
    return af, bf


def poly_response(
    alpha: Sequence[Fraction | int | float | str],
    beta: Sequence[Fraction | int | float | str],
    x: Fraction | int | float | str,
) -> Fraction:
    """Exact 1D equilibrium response ``r(x) = (sum_i alpha_i x^i) / (sum_i beta_i x^i)``."""
    af, bf = _check_1d_coeffs(alpha, beta)
    xf = _to_fraction("x", x)
    if xf <= 0:
        raise ValueError(f"x must be positive, got {xf}")
    num = sum((a * (xf**i) for i, a in enumerate(af)), Fraction(0))
    den = sum((b * (xf**i) for i, b in enumerate(bf)), Fraction(0))
    if den <= 0:
        raise ValueError("denominator must be strictly positive at x")
    return num / den


def semilog_derivative(
    alpha: Sequence[Fraction | int | float | str],
    beta: Sequence[Fraction | int | float | str],
    x: Fraction | int | float | str,
) -> Fraction:
    """Exact semilog derivative ``x * r'(x)`` for a 1D equilibrium rational response."""
    af, bf = _check_1d_coeffs(alpha, beta)
    xf = _to_fraction("x", x)
    if xf <= 0:
        raise ValueError(f"x must be positive, got {xf}")
    den = sum((b * (xf**i) for i, b in enumerate(bf)), Fraction(0))
    if den <= 0:
        raise ValueError("denominator must be strictly positive at x")
    num_d = sum(
        (
            Fraction(i - j) * af[i] * (bf[j] - af[j]) * (xf ** (i + j))
            for i in range(len(af))
            for j in range(len(bf))
        ),
        Fraction(0),
    )
    return num_d / (den * den)


def superselectivity(
    alpha: Sequence[Fraction | int | float | str],
    beta: Sequence[Fraction | int | float | str],
    x: Fraction | int | float | str,
) -> Fraction:
    """Exact Martinez-Veracoechea–Frenkel superselectivity ``x * r'(x) / r(x)``."""
    r = poly_response(alpha, beta, x)
    if r <= 0:
        raise ValueError("superselectivity requires r(x) > 0")
    return semilog_derivative(alpha, beta, x) / r


def fold_capacity(
    capacities: Sequence[int],
    x: Sequence[Fraction | int | float | str],
    x_prime: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact multi-species fold capacity ``C(x, x'; cap) = prod_k max(x'_k/x_k, x_k/x'_k)^{cap_k}``."""
    caps = [int(c) for c in capacities]
    if len(caps) != len(x) or len(caps) != len(x_prime):
        raise ValueError("capacities, x, and x_prime must have the same length")
    if any(c < 0 for c in caps):
        raise ValueError("capacities must be non-negative")
    prod = Fraction(1)
    for cap_k, xk_raw, xpk_raw in zip(caps, x, x_prime):
        xk = _to_fraction("x", xk_raw)
        xpk = _to_fraction("x_prime", xpk_raw)
        if xk <= 0 or xpk <= 0:
            raise ValueError("all concentrations must be strictly positive")
        ratio = max(xpk / xk, xk / xpk)
        prod *= ratio**cap_k
    return prod


def multi_response(
    capacities: Sequence[int],
    alpha: Mapping[tuple[int, ...], Fraction | int | float | str],
    beta: Mapping[tuple[int, ...], Fraction | int | float | str],
    x: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact multi-species equilibrium response ``r(x)`` over the box ``prod_k {0, ..., cap_k}``."""
    caps = [int(c) for c in capacities]
    if len(caps) != len(x):
        raise ValueError("capacities and x must have the same length")
    xf = [_to_fraction("x", v) for v in x]
    if any(v <= 0 for v in xf):
        raise ValueError("all concentrations must be strictly positive")
    num = Fraction(0)
    den = Fraction(0)
    for idx in itertools.product(*(range(c + 1) for c in caps)):
        a = _to_fraction("alpha", alpha.get(idx, 0))
        b = _to_fraction("beta", beta.get(idx, 0))
        if a < 0 or a > b:
            raise ValueError(f"equilibrium constraint 0 <= alpha <= beta failed at {idx}: {a}, {b}")
        mon = Fraction(1)
        for xk, ik in zip(xf, idx):
            mon *= xk**ik
        num += a * mon
        den += b * mon
    if den <= 0:
        raise ValueError("denominator must be strictly positive at x")
    return num / den


def occupancy_separation_ceiling(
    capacities: Sequence[int],
    x: Sequence[Fraction | int | float | str],
    x_prime: Sequence[Fraction | int | float | str],
) -> float:
    """Theorem 4 sharp occupancy-separation ceiling ``(sqrt(C) - 1) / (sqrt(C) + 1)``."""
    c_val = float(fold_capacity(capacities, x, x_prime))
    t = math.sqrt(c_val)
    return (t - 1.0) / (t + 1.0)


def tanh_separation_ceiling(
    capacities: Sequence[int],
    x: Sequence[Fraction | int | float | str],
    x_prime: Sequence[Fraction | int | float | str],
) -> float:
    """Theorem 4b equivalent representation ``tanh((1/4) * sum_k cap_k * |ln(x'_k / x_k)|)``."""
    caps = [int(c) for c in capacities]
    if len(caps) != len(x) or len(caps) != len(x_prime):
        raise ValueError("capacities, x, and x_prime must have the same length")
    if any(c < 0 for c in caps):
        raise ValueError("capacities must be non-negative")
    log_c = 0.0
    for cap_k, xk_raw, xpk_raw in zip(caps, x, x_prime):
        xk = float(_to_fraction("x", xk_raw))
        xpk = float(_to_fraction("x_prime", xpk_raw))
        if xk <= 0.0 or xpk <= 0.0:
            raise ValueError("all concentrations must be strictly positive")
        log_c += cap_k * abs(math.log(xpk / xk))
    return math.tanh(0.25 * log_c)


def therapeutic_window_log_odds(
    theta_on: Fraction | int | float | str,
    theta_off: Fraction | int | float | str,
) -> float:
    """Required log-odds ratio ``ln((theta_on * (1 - theta_off)) / (theta_off * (1 - theta_on)))``."""
    on = _to_fraction("theta_on", theta_on)
    off = _to_fraction("theta_off", theta_off)
    if not (Fraction(0) < off < Fraction(1) and Fraction(0) < on < Fraction(1)):
        raise ValueError("theta_on and theta_off must lie strictly in (0, 1)")
    return math.log(float((on * (1 - off)) / (off * (1 - on))))


def min_single_species_valency(
    fold_ratio: Fraction | int | float | str,
    theta_on: Fraction | int | float | str,
    theta_off: Fraction | int | float | str,
) -> int:
    """Minimum integer equilibrium binding-site count ``n`` needed for a 1D occupancy-threshold pair.

    Returns the smallest integer ``n >= 0`` satisfying ``c^n >= odds(theta_on) / odds(theta_off)``
    with exact rational comparison (no floating-point boundary error).
    """
    c = _to_fraction("fold_ratio", fold_ratio)
    if c <= 1:
        raise ValueError(f"fold_ratio must exceed 1, got {c}")
    on = _to_fraction("theta_on", theta_on)
    off = _to_fraction("theta_off", theta_off)
    if not (Fraction(0) < off < on < Fraction(1)):
        raise ValueError("must satisfy 0 < theta_off < theta_on < 1")
    req_odds = (on * (1 - off)) / (off * (1 - on))
    n = 0
    power = Fraction(1)
    while power < req_odds:
        n += 1
        power *= c
    return n


def equilibrium_window_feasible(
    capacities: Sequence[int],
    x_off: Sequence[Fraction | int | float | str],
    x_on: Sequence[Fraction | int | float | str],
    theta_on: Fraction | int | float | str,
    theta_off: Fraction | int | float | str,
) -> bool:
    """Exact rational check whether Theorem 5 permits an occupancy-threshold pair."""
    on = _to_fraction("theta_on", theta_on)
    off = _to_fraction("theta_off", theta_off)
    if not (Fraction(0) < off < Fraction(1) and Fraction(0) < on < Fraction(1)):
        raise ValueError("theta_on and theta_off must lie strictly in (0, 1)")
    req_odds = (on * (1 - off)) / (off * (1 - on))
    return fold_capacity(capacities, x_off, x_on) >= req_odds


def multi_hopfield_witness(
    capacities: Sequence[int],
    x: Sequence[Fraction | int | float | str],
    x_prime: Sequence[Fraction | int | float | str],
) -> tuple[dict[tuple[int, ...], float], dict[tuple[int, ...], float]]:
    """Explicit two-corner equilibrium logic-gate Hill witness attaining Theorem 4c."""
    caps = [int(c) for c in capacities]
    xf = [float(_to_fraction("x", v)) for v in x]
    xpf = [float(_to_fraction("x_prime", v)) for v in x_prime]
    if len(caps) != len(xf) or len(caps) != len(xpf):
        raise ValueError("capacities, x, and x_prime must have the same length")
    if any(v <= 0.0 for v in xf) or any(v <= 0.0 for v in xpf):
        raise ValueError("all concentrations must be strictly positive")
    i_on = tuple(cap_k if xk <= xpk else 0 for cap_k, xk, xpk in zip(caps, xf, xpf))
    i_off = tuple(0 if xk <= xpk else cap_k for cap_k, xk, xpk in zip(caps, xf, xpf))
    if i_on == i_off:
        return {i_on: 1.0}, {i_on: 2.0}
    mon_on_x = math.prod(xk**ik for xk, ik in zip(xf, i_on))
    mon_off_x = math.prod(xk**ik for xk, ik in zip(xf, i_off))
    t = math.sqrt(float(fold_capacity(caps, x, x_prime)))
    c_on = 1.0 / (mon_on_x * t)
    c_off = 1.0 / mon_off_x
    alpha = {i_on: c_on}
    beta = {i_on: c_on, i_off: c_off}
    return alpha, beta
