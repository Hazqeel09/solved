"""Exact certificates and evaluators for ternary Hook-effect and multivalent avidity barriers.

Matches the Lean 4 formalization in ``Formal.Biophysics.AvidityHook``:
- Ternary effective affinity K_eff(L) in FREE ligand, peak at sqrt(K1 K2), log-symmetry,
  Douglass quadratic root, ternary ceiling, species mass balance, symmetric (A = B) closed form
- Exact relative prozone/hook-effect cosh profile, FWHM window, and cooperativity rescue threshold
- Exact 4-state bivalent chelate avidity law, bounds around C_eff = 2 K_d, and chelate hook ceiling
- Exact bivalent selectivity amplification ceiling, off-target linear gain, and log-midpoint
- m-valent chelate recruitment threshold at C_eff = K_d (stepwise-closing model) and S_mono^m scaling
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


def keff_exact(alpha: Fraction, k1: Fraction, k2: Fraction, ligand: Fraction) -> Fraction:
    """Exact rational effective ternary association constant K_eff(L) = alpha*L/((K1+L)(K2+L))."""
    if alpha <= 0 or k1 <= 0 or k2 <= 0 or ligand <= 0:
        raise ValueError("alpha, k1, k2, and ligand must be strictly positive")
    return (alpha * ligand) / ((k1 + ligand) * (k2 + ligand))


def keff_peak_rational(alpha: Fraction, sqrt_k1: Fraction, sqrt_k2: Fraction) -> Fraction:
    """Exact rational peak ternary association constant alpha / (sqrt_k1 + sqrt_k2)^2."""
    if alpha <= 0 or sqrt_k1 <= 0 or sqrt_k2 <= 0:
        raise ValueError("alpha, sqrt_k1, and sqrt_k2 must be strictly positive")
    return alpha / ((sqrt_k1 + sqrt_k2) ** 2)


def ternary_conc_float(kappa: float, a_tot: float, b_tot: float) -> float:
    """Physical equilibrium ternary complex concentration solving x = kappa (A - x)(B - x)."""
    if kappa <= 0 or a_tot <= 0 or b_tot <= 0:
        raise ValueError("kappa, a_tot, and b_tot must be strictly positive")
    s = 1.0 + kappa * (a_tot + b_tot)
    disc = 1.0 + 2.0 * kappa * (a_tot + b_tot) + (kappa * (a_tot - b_tot)) ** 2
    return (s - math.sqrt(disc)) / (2.0 * kappa)


def ternary_universal_ceiling_exact(
    kappa_peak: Fraction, a_tot: Fraction, b_tot: Fraction
) -> Fraction:
    """Exact universal ceiling on x(L) / min(A, B): kappa* max(A, B) / (1 + kappa* max(A, B))."""
    if kappa_peak <= 0 or a_tot <= 0 or b_tot <= 0:
        raise ValueError("kappa_peak, a_tot, and b_tot must be strictly positive")
    m_max = max(a_tot, b_tot)
    return (kappa_peak * m_max) / (1 + kappa_peak * m_max)


def hook_asym_param_rational(sqrt_k1: Fraction, sqrt_k2: Fraction) -> Fraction:
    """Exact affinity-asymmetry parameter rho = (K1 + K2) / sqrt(K1 K2) >= 2."""
    if sqrt_k1 <= 0 or sqrt_k2 <= 0:
        raise ValueError("sqrt_k1 and sqrt_k2 must be strictly positive")
    k1 = sqrt_k1**2
    k2 = sqrt_k2**2
    return (k1 + k2) / (sqrt_k1 * sqrt_k2)


def hook_cosh_threshold_exact(sqrt_k1: Fraction, sqrt_k2: Fraction, tau: Fraction) -> Fraction:
    """Exact cosh(u) threshold 1 + ((1 - tau)/(2 tau)) * (rho + 2) for K_eff >= tau * K_eff*."""
    if tau <= 0 or tau > 1:
        raise ValueError("tau must lie in (0, 1]")
    rho = hook_asym_param_rational(sqrt_k1, sqrt_k2)
    return 1 + ((1 - tau) / (2 * tau)) * (rho + 2)


def cooperativity_threshold_exact(
    kappa_0: Fraction, sqrt_k1: Fraction, sqrt_k2: Fraction
) -> Fraction:
    """Minimum cooperativity alpha >= kappa_0 * (sqrt(K1) + sqrt(K2))^2 for peak K_eff >= kappa_0."""
    if kappa_0 <= 0 or sqrt_k1 <= 0 or sqrt_k2 <= 0:
        raise ValueError("kappa_0, sqrt_k1, and sqrt_k2 must be strictly positive")
    return kappa_0 * ((sqrt_k1 + sqrt_k2) ** 2)


@dataclass(frozen=True)
class BivalentAvidityExact:
    """Exact rational 4-state bivalent chelate summary."""

    kd_app: Fraction
    avidity_beta: Fraction
    chelate_peak: Fraction
    exceeds_half_chelate: bool


def bivalent_avidity_exact(kd: Fraction, ceff: Fraction) -> BivalentAvidityExact:
    """Compute exact bivalent apparent Kd, avidity enhancement beta, and chelate peak fraction."""
    if kd <= 0 or ceff <= 0:
        raise ValueError("kd and ceff must be strictly positive")
    kd_app = (kd**2) / (2 * kd + ceff)
    beta = 2 + ceff / kd
    chelate_peak = ceff / (ceff + 4 * kd)
    return BivalentAvidityExact(
        kd_app=kd_app,
        avidity_beta=beta,
        chelate_peak=chelate_peak,
        exceeds_half_chelate=ceff > 4 * kd,
    )


def chelate_fraction_exact(kd: Fraction, ceff: Fraction, ligand: Fraction) -> Fraction:
    """Exact rational chelate-crosslinked fraction in the 4-state bivalent binding box."""
    if kd <= 0 or ceff <= 0 or ligand <= 0:
        raise ValueError("kd, ceff, and ligand must be strictly positive")
    u = ligand / kd
    c_ratio = ceff / kd
    return (u * c_ratio) / (1 + (2 + c_ratio) * u + u**2)


@dataclass(frozen=True)
class BivalentSelectivityExact:
    """Exact rational bivalent selectivity amplification summary."""

    s_mono: Fraction
    s_biv: Fraction
    s_quad_ceiling: Fraction
    linear_gain_fraction: Fraction


def bivalent_selectivity_exact(
    k1: Fraction, k2: Fraction, ceff: Fraction
) -> BivalentSelectivityExact:
    """Compute exact bivalent selectivity ratio S_biv and off-target-governed linear gain fraction."""
    if k1 <= 0 or k2 <= 0 or ceff <= 0:
        raise ValueError("k1, k2, and ceff must be strictly positive")
    if k1 >= k2:
        raise ValueError("on-target k1 must be strictly less than off-target k2")
    s_mono = k2 / k1
    kd1_app = (k1**2) / (2 * k1 + ceff)
    kd2_app = (k2**2) / (2 * k2 + ceff)
    s_biv = kd2_app / kd1_app
    s_quad = s_mono**2
    gain = (s_biv - s_mono) / (s_quad - s_mono)
    return BivalentSelectivityExact(
        s_mono=s_mono,
        s_biv=s_biv,
        s_quad_ceiling=s_quad,
        linear_gain_fraction=gain,
    )


def multivalent_kd_exact(kd: Fraction, ceff: Fraction, m: int) -> Fraction:
    """Exact m-valent chelate dissociation constant K_d * (K_d / C_eff)^(m - 1)."""
    if m < 1:
        raise ValueError("m must be >= 1")
    if kd <= 0 or ceff <= 0:
        raise ValueError("kd and ceff must be strictly positive")
    return kd * ((kd / ceff) ** (m - 1))


def ternary_complex_bracket(
    alpha: Fraction,
    k1: Fraction,
    k2: Fraction,
    a_tot: Fraction,
    b_tot: Fraction,
    free_ligand: Fraction,
    iterations: int = 80,
) -> tuple[Fraction, Fraction]:
    """Exact rational bracket of the ternary complex x at FREE ligand concentration `L`.

    Bisection on `f(x) = x - K_eff(L) (A - x)(B - x)` over `[0, min(A, B)]`, where `f` is
    strictly increasing with `f(0) < 0 < f(min(A, B))`; independent of the quadratic formula.
    """
    kappa = keff_exact(alpha, k1, k2, free_ligand)
    if a_tot <= 0 or b_tot <= 0:
        raise ValueError("a_tot and b_tot must be strictly positive")
    lo, hi = Fraction(0), min(a_tot, b_tot)
    for _ in range(iterations):
        mid = (lo + hi) / 2
        if mid - kappa * (a_tot - mid) * (b_tot - mid) < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def total_ligand_from_free(
    alpha: Fraction,
    k1: Fraction,
    k2: Fraction,
    a_tot: Fraction,
    b_tot: Fraction,
    free_ligand: Fraction,
    iterations: int = 80,
) -> Fraction:
    """Total ligand `L + aL/K1 + bL/K2 + x` needed to hold free ligand `L` (mass balance).

    `a = (A - x) K1 / (K1 + L)` and `b = (B - x) K2 / (K2 + L)` are the free partner
    concentrations; `x` is taken as the midpoint of `ternary_complex_bracket` (error below
    `min(A, B) / 2^iterations` in `x`).
    """
    lo, hi = ternary_complex_bracket(alpha, k1, k2, a_tot, b_tot, free_ligand, iterations)
    x = (lo + hi) / 2
    a_free = (a_tot - x) * k1 / (k1 + free_ligand)
    b_free = (b_tot - x) * k2 / (k2 + free_ligand)
    return free_ligand + a_free * free_ligand / k1 + b_free * free_ligand / k2 + x


def bivalent_partition_exact(kd: Fraction, ceff: Fraction, ligand: Fraction) -> Fraction:
    """Partition function `1 + (2 + C_eff/K_d)(L/K_d) + (L/K_d)^2` of the 4-state bivalent box."""
    if kd <= 0 or ceff <= 0 or ligand < 0:
        raise ValueError("kd, ceff must be positive and ligand non-negative")
    u = ligand / kd
    return 1 + (2 + ceff / kd) * u + u**2


def multivalent_kd_stepwise(kd: Fraction, ceff: Fraction, m: int) -> Fraction:
    """`K_m` of the stepwise-closing model: one `K_d` binding, then `m - 1` closing steps each
    with association constant `C_eff / K_d` (modelling assumption, no statistical factors)."""
    if m < 1:
        raise ValueError("m must be >= 1")
    if kd <= 0 or ceff <= 0:
        raise ValueError("kd and ceff must be strictly positive")
    assoc = Fraction(1) / kd
    for _ in range(m - 1):
        assoc *= ceff / kd
    return 1 / assoc
