"""Exact certificates and evaluators for ternary Hook-effect and multivalent avidity barriers.

Matches the Lean 4 formalization in ``Formal.Biophysics.AvidityHook``:
- Exact three-body ternary effective affinity K_eff(L), peak at sqrt(K1 K2), log-symmetry,
  exact Douglass quadratic root, universal ternary ceiling, and symmetric (A = B) closed form
- Exact relative prozone/hook-effect cosh profile, FWHM window, and cooperativity rescue threshold
- Exact 4-state bivalent chelate avidity law, C_eff = 2 K_d phase transition, and chelate hook ceiling
- Exact bivalent selectivity amplification ceiling, off-target linear gain, and log-midpoint
- Exact m-valent chelate recruitment phase transition at C_eff = K_d and S_mono^m scaling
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
