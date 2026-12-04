"""Exact rational oracles for Little's Law, Pollaczek-Khinchine M/G/1, and Kingman G/G/1."""

from __future__ import annotations

from fractions import Fraction


def pollaczek_khinchine_wait(rho: Fraction, mean_service: Fraction, cs_sq: Fraction) -> Fraction:
    """Return exact M/G/1 waiting time rho * E[S] * (1 + cs^2) / (2 * (1 - rho))."""
    if not (0 < rho < 1) or mean_service <= 0 or cs_sq < 0:
        raise ValueError("require rho in (0, 1), mean_service > 0, cs_sq >= 0")
    return rho * mean_service * (Fraction(1, 1) + cs_sq) / (Fraction(2, 1) * (Fraction(1, 1) - rho))


def kingman_gg1_wait(
    rho: Fraction, ca_sq: Fraction, cs_sq: Fraction, mean_service: Fraction
) -> Fraction:
    """Return Kingman G/G/1 approximation (rho / (1 - rho)) * ((ca^2 + cs^2) / 2) * E[S]."""
    if not (0 < rho < 1) or ca_sq < 0 or cs_sq < 0 or mean_service <= 0:
        raise ValueError("invalid Kingman G/G/1 inputs")
    return (rho / (Fraction(1, 1) - rho)) * ((ca_sq + cs_sq) / Fraction(2, 1)) * mean_service


def pooled_vs_separate_wait(
    rho: Fraction, mu: Fraction, num_servers: int
) -> tuple[Fraction, Fraction]:
    """Return (w_separate, w_pooled = w_separate / k) for k servers at utilization rho."""
    if not (0 < rho < 1) or mu <= 0 or num_servers < 1:
        raise ValueError("require rho in (0, 1), mu > 0, num_servers >= 1")
    w_sep = rho / (mu * (Fraction(1, 1) - rho))
    w_pool = w_sep / Fraction(num_servers, 1)
    return w_sep, w_pool
