"""Debye-Hueckel screened potential, Debye length, cutoff bounds and the Manning parameter.

Modelling assumptions: the linearised Poisson-Boltzmann equation ``laplacian(phi) = kappa^2 phi``
outside an ion (Debye & Hueckel 1923) with ``kappa^2 = sum_i n_i q_i^2 / (eps k T)``.  The Manning
function only evaluates the textbook formulas of Manning's limiting law (1969); it does not
derive condensation.
"""

from __future__ import annotations

import math
from fractions import Fraction

# CODATA 2018 values (e, k_B, N_A are exact in the 2019 SI; eps0 is a measured value)
ELEMENTARY_CHARGE = 1.602176634e-19  # C
BOLTZMANN = 1.380649e-23  # J/K
AVOGADRO = 6.02214076e23  # 1/mol
VACUUM_PERMITTIVITY = 8.8541878128e-12  # F/m


def screened_profile(coeff: float, kappa: float, radius: float) -> float:
    """Radial solution C exp(-kappa r) / r of (1/r^2)(r^2 phi')' = kappa^2 phi."""
    if kappa < 0.0 or radius <= 0.0:
        raise ValueError("kappa >= 0 and radius > 0 required")
    return coeff * math.exp(-kappa * radius) / radius


def surface_constant(charge: float, kappa: float, ion_radius: float, permittivity: float) -> float:
    """Constant C = q exp(kappa a) / (4 pi eps (1 + kappa a)) fixed by Gauss's law at r = a."""
    if kappa < 0.0 or ion_radius <= 0.0 or permittivity <= 0.0:
        raise ValueError("kappa >= 0, ion_radius > 0 and permittivity > 0 required")
    return (
        charge
        * math.exp(kappa * ion_radius)
        / (4.0 * math.pi * permittivity * (1.0 + kappa * ion_radius))
    )


def yukawa_potential(q_prod: float, kappa: float, radius: float) -> float:
    """Evaluate the screened Coulomb/Yukawa form q_prod * exp(-kappa * r) / r (kappa > 0)."""
    if kappa <= 0.0 or radius <= 0.0:
        raise ValueError("kappa and radius must be positive")
    return q_prod * math.exp(-kappa * radius) / radius


def debye_length(const_c: float, ionic_strength: float) -> float:
    """Evaluate a Debye length of the form lambda_D = C / sqrt(I)."""
    if const_c <= 0.0 or ionic_strength <= 0.0:
        raise ValueError("const_c and ionic_strength must be positive")
    return const_c / math.sqrt(ionic_strength)


def debye_length_from_ions(
    concentrations_molar: list[float], valences: list[int], rel_permittivity: float, temp: float
) -> float:
    """lambda_D = 1/kappa in metres, kappa^2 = sum_i n_i z_i^2 e^2 / (eps_r eps_0 k_B T).

    ``concentrations_molar`` are in mol/L, converted to number densities per m^3.
    """
    if len(concentrations_molar) != len(valences) or not concentrations_molar:
        raise ValueError("concentrations and valences must be nonempty and of equal length")
    if rel_permittivity <= 0.0 or temp <= 0.0 or any(c < 0.0 for c in concentrations_molar):
        raise ValueError("permittivity, temperature positive and concentrations nonnegative")
    density_sum = sum(c * 1000.0 * AVOGADRO * z * z for c, z in zip(concentrations_molar, valences))
    if density_sum <= 0.0:
        raise ValueError("at least one charged species is required")
    kappa_sq = (
        density_sum
        * ELEMENTARY_CHARGE**2
        / (rel_permittivity * VACUUM_PERMITTIVITY * BOLTZMANN * temp)
    )
    return 1.0 / math.sqrt(kappa_sq)


def cutoff_tail_ceiling(q_abs: float, kappa: float, r_cut: float) -> float:
    """Value |q| exp(-kappa r_c)/r_c, an upper bound on the pair potential for r >= r_c."""
    if q_abs < 0.0 or kappa <= 0.0 or r_cut <= 0.0:
        raise ValueError("q_abs >= 0, kappa > 0, r_cut > 0 required")
    return q_abs * math.exp(-kappa * r_cut) / r_cut


def manning_condensation(
    bjerrum_len: Fraction, charge_spacing: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (xi, condensed_fraction, effective_charge_fraction) from Manning's limiting law.

    xi = l_B / b; condensation only for xi > 1, with condensed fraction 1 - 1/xi (monovalent
    counterions).  This evaluates the cited formula; it does not derive it.
    """
    if bjerrum_len <= 0 or charge_spacing <= 0:
        raise ValueError("bjerrum_len and charge_spacing must be positive")
    xi = bjerrum_len / charge_spacing
    if xi <= 1:
        return xi, Fraction(0, 1), Fraction(1, 1)
    eff = Fraction(1, 1) / xi
    return xi, Fraction(1, 1) - eff, eff
