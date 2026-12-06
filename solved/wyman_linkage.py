"""Exact rational and numerical checks for Wyman proton-linkage pH switches.

Implements the identities, the single-site optimal pKa placement, the multi-site
switch-versus-retention bound, and elementary weak-base solubility algebra corresponding to
``results/wyman-ph-switch-barriers`` and ``formal/Formal/Biophysics/WymanLinkage.lean``.
Functions taking ``Fraction`` arguments are exact; functions with ``float`` arguments are
numerical sanity helpers, not certificates.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

Number = Fraction | int


def _to_frac(value: Number) -> Fraction:
    return value if isinstance(value, Fraction) else Fraction(value)


def bind_poly_exact(coeffs: Sequence[Number], h: Number) -> Fraction:
    """Exact proton-binding polynomial ``P(c, h) = sum_j c_j h^j``."""
    if not coeffs:
        raise ValueError("coefficients must be non-empty")
    hf = _to_frac(h)
    if hf <= 0:
        raise ValueError("proton activity h must be > 0")
    total = Fraction(0)
    power = Fraction(1)
    for c in coeffs:
        cf = _to_frac(c)
        if cf < 0:
            raise ValueError("binding polynomial coefficients must be >= 0")
        total += cf * power
        power *= hf
    if total <= 0:
        raise ValueError("at least one coefficient must be strictly positive")
    return total


def mean_protons_exact(coeffs: Sequence[Number], h: Number) -> Fraction:
    """Exact mean bound proton count ``nu(c, h) = (sum_j j c_j h^j) / P(c, h)``."""
    p_val = bind_poly_exact(coeffs, h)
    hf = _to_frac(h)
    num = Fraction(0)
    power = Fraction(1)
    for j, c in enumerate(coeffs):
        num += Fraction(j) * _to_frac(c) * power
        power *= hf
    return num / p_val


def apparent_ka_ratio_exact(
    bound_coeffs: Sequence[Number],
    unbound_coeffs: Sequence[Number],
    h1: Number,
    h2: Number,
) -> Fraction:
    """Exact Wyman switch ratio ``K_app(h1) / K_app(h2)`` for coupled polynomials."""
    p_b1 = bind_poly_exact(bound_coeffs, h1)
    p_u1 = bind_poly_exact(unbound_coeffs, h1)
    p_b2 = bind_poly_exact(bound_coeffs, h2)
    p_u2 = bind_poly_exact(unbound_coeffs, h2)
    return (p_b1 / p_u1) / (p_b2 / p_u2)


def site_retention_exact(k_u: Number, k_b: Number, h: Number) -> Fraction:
    """Exact neutral-pH retention factor ``R(h; K_U, K_B) = (1 + h / K_B) / (1 + h / K_U)``."""
    kuf, kbf, hf = _to_frac(k_u), _to_frac(k_b), _to_frac(h)
    if kuf <= 0 or kbf <= 0 or hf <= 0:
        raise ValueError("K_U, K_B, and h must be strictly positive")
    return (Fraction(1) + hf / kbf) / (Fraction(1) + hf / kuf)


def site_switch_exact(k_u: Number, k_b: Number, h1: Number, h2: Number) -> Fraction:
    """Exact single-site switch ratio ``S = R(h1) / R(h2)``."""
    return site_retention_exact(k_u, k_b, h1) / site_retention_exact(k_u, k_b, h2)


@dataclass(frozen=True)
class OptimalSwitchAudit:
    """Exact optimal pKa midpoint and switch-vs-affinity Pareto audit."""

    window_ratio: float
    delta_pka_ratio: float
    optimal_ku: float
    optimal_kb: float
    optimal_pka_u: float
    optimal_pka_b: float
    optimal_switch: float
    retention_at_opt: float


def optimal_single_site_switch(
    ph_high: float, ph_low: float, delta_pka: float
) -> OptimalSwitchAudit:
    """Compute exact optimal single-site pH switch for a given ``Delta pK_a >= 0``.

    ``ph_high`` is blood/neutral pH (e.g. 7.4, lower ``[H+]``), ``ph_low`` is
    endosomal/acidic pH (e.g. 6.0, higher ``[H+]``), and ``delta_pka = pK_aU - pK_aB >= 0``.
    """
    if ph_low >= ph_high:
        raise ValueError("require ph_low < ph_high")
    if delta_pka < 0.0:
        raise ValueError("require delta_pka >= 0")
    h1 = 10.0 ** (-ph_high)
    h2 = 10.0 ** (-ph_low)
    r = h2 / h1
    rho = 10.0**delta_pka
    k_u_opt = math.sqrt(h1 * h2 / rho)
    k_b_opt = rho * k_u_opt
    opt_switch = ((1.0 + math.sqrt(rho * r)) / (math.sqrt(r) + math.sqrt(rho))) ** 2
    ret_opt = (1.0 + h1 / k_b_opt) / (1.0 + h1 / k_u_opt)
    return OptimalSwitchAudit(
        window_ratio=r,
        delta_pka_ratio=rho,
        optimal_ku=k_u_opt,
        optimal_kb=k_b_opt,
        optimal_pka_u=-math.log10(k_u_opt),
        optimal_pka_b=-math.log10(k_b_opt),
        optimal_switch=opt_switch,
        retention_at_opt=ret_opt,
    )


def max_multisite_switch_at_retention(
    k_sites: int,
    delta_ph: float,
    min_retention: float,
) -> float:
    """Upper bound ``(r - (r - 1) R^(1/k))^k`` on the k-site switch at total retention ``R``.

    This is the bound implied by ``S^(1/k) + (r-1) R^(1/k) <= r``; it is not claimed to be attained
    (float helper, not a certificate).
    """
    if k_sites < 1:
        raise ValueError("k_sites must be >= 1")
    if delta_ph < 0.0:
        raise ValueError("delta_ph must be >= 0")
    if not (0.0 < min_retention <= 1.0):
        raise ValueError("min_retention must lie in (0, 1]")
    r = 10.0**delta_ph
    per_site = r - (r - 1.0) * (min_retention ** (1.0 / k_sites))
    return per_site**k_sites


def min_sites_for_switch(target_switch: float, delta_ph: float) -> int:
    """Smallest k with ``10^(k Delta pH) >= S`` (float helper), i.e. ``ceil(log10(S)/Delta pH)``."""
    if target_switch < 1.0:
        raise ValueError("target_switch must be >= 1")
    if delta_ph <= 0.0:
        raise ValueError("delta_ph must be > 0")
    if target_switch == 1.0:
        return 0
    return math.ceil(math.log10(target_switch) / delta_ph)


def solubility_permeability_exact(
    k_a: Number,
    s0: Number,
    h1: Number,
    h2: Number,
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Return ``(S_tot(h1), f0(h1), S_tot(h2)/S_tot(h1), f0(h2)/f0(h1))``."""
    kaf, s0f, h1f, h2f = _to_frac(k_a), _to_frac(s0), _to_frac(h1), _to_frac(h2)
    if kaf <= 0 or s0f <= 0 or h1f <= 0 or h2f <= 0:
        raise ValueError("K_a, S0, h1, h2 must be strictly positive")
    s1 = s0f * (Fraction(1) + h1f / kaf)
    s2 = s0f * (Fraction(1) + h2f / kaf)
    f1 = kaf / (kaf + h1f)
    f2 = kaf / (kaf + h2f)
    return s1, f1, s2 / s1, f2 / f1


def independent_sites_poly(site_constants: Sequence[Number]) -> list[Fraction]:
    """Binding polynomial of independent sites with proton association constants ``1/K_i``.

    Each site contributes the factor ``1 + h / K_i``; the product is expanded exactly.
    """
    coeffs = [Fraction(1)]
    for k_i in site_constants:
        kf = _to_frac(k_i)
        if kf <= 0:
            raise ValueError("site dissociation constants must be > 0")
        new = [Fraction(0)] * (len(coeffs) + 1)
        for j, c in enumerate(coeffs):
            new[j] += c
            new[j + 1] += c / kf
        coeffs = new
    return coeffs


def enumerate_site_states_poly(site_constants: Sequence[Number], h: Number) -> Fraction:
    """Brute-force partition sum over all 2^k protonation microstates at activity ``h``."""
    hf = _to_frac(h)
    if hf <= 0:
        raise ValueError("proton activity h must be > 0")
    total = Fraction(0)
    n = len(site_constants)
    for mask in range(1 << n):
        weight = Fraction(1)
        for i in range(n):
            if mask >> i & 1:
                weight *= hf / _to_frac(site_constants[i])
        total += weight
    return total


def cooperative_unbound_coeffs(k: int, a: Number) -> list[Fraction]:
    """Unbound polynomial ``1 + A h^k`` (all-or-none k-proton site) as coefficients."""
    if k < 1:
        raise ValueError("k must be >= 1")
    af = _to_frac(a)
    if af <= 0:
        raise ValueError("A must be > 0")
    return [Fraction(1)] + [Fraction(0)] * (k - 1) + [af]


def switch_ratio_gap_cooperative(k: int, a: Number, h1: Number, h2: Number) -> Fraction:
    """Exact ``(h2/h1)^k - K_app(h1)/K_app(h2)`` for ``P_B = 1``, ``P_U = 1 + A h^k``.

    Equals ``((h2/h1)^k - 1) / (1 + A h1^k)`` (tends to 0 as A grows; positive when h1 < h2).
    """
    h1f, h2f = _to_frac(h1), _to_frac(h2)
    bound = [Fraction(1)] + [Fraction(0)] * k
    unbound = cooperative_unbound_coeffs(k, a)
    ratio = apparent_ka_ratio_exact(bound, unbound, h1f, h2f)
    return (h2f / h1f) ** k - ratio
