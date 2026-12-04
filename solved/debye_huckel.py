"""Exact and numerical oracles for Debye-Huckel screening and Manning condensation."""

from __future__ import annotations

import math
from fractions import Fraction


def yukawa_potential(q_prod: float, kappa: float, radius: float) -> float:
    """Evaluate screened Coulomb/Yukawa potential q_prod * exp(-kappa * r) / r."""
    if kappa <= 0.0 or radius <= 0.0:
        raise ValueError("kappa and radius must be positive")
    return q_prod * math.exp(-kappa * radius) / radius


def debye_length(const_c: float, ionic_strength: float) -> float:
    """Evaluate Debye screening length lambda_D = C / sqrt(I)."""
    if const_c <= 0.0 or ionic_strength <= 0.0:
        raise ValueError("const_c and ionic_strength must be positive")
    return const_c / math.sqrt(ionic_strength)


def cutoff_tail_ceiling(q_abs: float, kappa: float, r_cut: float) -> float:
    """Evaluate exact cutoff truncation bound |q| * exp(-kappa * r_c) / r_c."""
    if q_abs < 0.0 or kappa <= 0.0 or r_cut <= 0.0:
        raise ValueError("q_abs >= 0, kappa > 0, r_cut > 0 required")
    return q_abs * math.exp(-kappa * r_cut) / r_cut


def manning_condensation(
    bjerrum_len: Fraction, charge_spacing: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (xi, condensed_fraction, effective_charge_fraction) for Manning condensation."""
    if bjerrum_len <= 0 or charge_spacing <= 0:
        raise ValueError("bjerrum_len and charge_spacing must be positive")
    xi = bjerrum_len / charge_spacing
    if xi <= 1:
        return xi, Fraction(0, 1), Fraction(1, 1)
    eff = Fraction(1, 1) / xi
    return xi, Fraction(1, 1) - eff, eff
