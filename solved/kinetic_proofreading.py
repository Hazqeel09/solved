"""Exact kinetic proofreading error-dissipation and multi-stage yield-error barriers.

Companion to ``results/kinetic-proofreading-barriers/PROOF.md`` and the Lean 4 / Mathlib
formalization in ``formal/Formal/Biophysics/KineticProofreading.lean``.

Exact ``fractions.Fraction`` arithmetic is used for the 2-intermediate reversible Hopfield-Ninio
steady-state concentrations, master-equation residuals, dimensionless 1-stage error ratio, and
M-checkpoint cascade error and yield. Transcendental functions compute the exact finite-dissipation
error floor, minimum cycle affinity, finite-M yield/waste Pareto frontier, and universal
stage-independent conservation law ``eta >= Y^(gamma - 1)``.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction


def _to_fraction(name: str, value: Fraction | int | float | str) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if isinstance(value, (int, str)):
        return Fraction(value)
    if isinstance(value, float):
        return Fraction(str(value))
    raise TypeError(f"{name} must be rational-convertible, got {type(value).__name__}")


def _to_pos_fraction(name: str, value: Fraction | int | float | str) -> Fraction:
    out = _to_fraction(name, value)
    if out <= 0:
        raise ValueError(f"{name} must be strictly positive, got {out}")
    return out


def _to_nonneg_fraction(name: str, value: Fraction | int | float | str) -> Fraction:
    out = _to_fraction(name, value)
    if out < 0:
        raise ValueError(f"{name} must be non-negative, got {out}")
    return out


# ---------------------------------------------------------------------------
# Reversible 1-stage Hopfield-Ninio network (exact Fraction arithmetic)
# ---------------------------------------------------------------------------


def kpr1_steady_state(
    s_conc: Fraction | int | float | str,
    k_on: Fraction | int | float | str,
    k_off: Fraction | int | float | str,
    m_p: Fraction | int | float | str,
    m_m: Fraction | int | float | str,
    d_p: Fraction | int | float | str,
    d_m: Fraction | int | float | str,
    v: Fraction | int | float | str = 0,
) -> tuple[Fraction, Fraction]:
    """Exact steady-state concentrations ``(C0, C1)`` of the 1-stage Hopfield-Ninio network."""
    fs = _to_pos_fraction("s_conc", s_conc)
    fkon = _to_pos_fraction("k_on", k_on)
    fkoff = _to_pos_fraction("k_off", k_off)
    fmp = _to_pos_fraction("m_p", m_p)
    fmm = _to_pos_fraction("m_m", m_m)
    fdp = _to_pos_fraction("d_p", d_p)
    fdm = _to_pos_fraction("d_m", d_m)
    fv = _to_nonneg_fraction("v", v)
    det = fkoff * (fmm + fdp + fv) + fmp * (fdp + fv)
    c0 = fs * (fkon * (fmm + fdp + fv) + fdm * fmm) / det
    c1 = fs * (fkon * fmp + fdm * (fkoff + fmp)) / det
    return c0, c1


def kpr1_master_residuals(
    s_conc: Fraction | int | float | str,
    k_on: Fraction | int | float | str,
    k_off: Fraction | int | float | str,
    m_p: Fraction | int | float | str,
    m_m: Fraction | int | float | str,
    d_p: Fraction | int | float | str,
    d_m: Fraction | int | float | str,
    v: Fraction | int | float | str = 0,
) -> tuple[Fraction, Fraction]:
    """Exact steady-state rate-balance residuals at ``C0`` and ``C1`` (identically ``(0, 0)``)."""
    fs = _to_pos_fraction("s_conc", s_conc)
    fkon = _to_pos_fraction("k_on", k_on)
    fkoff = _to_pos_fraction("k_off", k_off)
    fmp = _to_pos_fraction("m_p", m_p)
    fmm = _to_pos_fraction("m_m", m_m)
    fdp = _to_pos_fraction("d_p", d_p)
    fdm = _to_pos_fraction("d_m", d_m)
    fv = _to_nonneg_fraction("v", v)
    c0, c1 = kpr1_steady_state(fs, fkon, fkoff, fmp, fmm, fdp, fdm, fv)
    r0 = (fkoff + fmp) * c0 - fmm * c1 - fkon * fs
    r1 = -fmp * c0 + (fmm + fdp + fv) * c1 - fdm * fs
    return r0, r1


def kpr1_error(
    gamma: Fraction | int | float | str,
    affinity_factor: Fraction | int | float | str,
    x: Fraction | int | float | str,
    y: Fraction | int | float | str,
    w: Fraction | int | float | str = 0,
) -> Fraction:
    """Exact dimensionless 1-stage Hopfield-Ninio error ratio ``η(γ, a; x, y, w)``."""
    fg = _to_pos_fraction("gamma", gamma)
    fa = _to_pos_fraction("affinity_factor", affinity_factor)
    fx = _to_pos_fraction("x", x)
    fy = _to_pos_fraction("y", y)
    fw = _to_nonneg_fraction("w", w)
    num = (fa + fy * (fg + fx)) * ((1 + fx) * (fy + fw) + 1)
    den = (fa + fy * (1 + fx)) * ((fg + fx) * (fg * fy + fw) + fg)
    return num / den


def kpr1_exact_error_floor(gamma: float, affinity: float) -> float:
    """Exact finite-dissipation 1-stage floor ``γ⁻¹ ((e^{F/2} + √γ) / (1 + e^{F/2} √γ))²``."""
    g = float(gamma)
    f = float(affinity)
    if g <= 1.0:
        raise ValueError(f"gamma must be > 1, got {g}")
    if f < 0.0:
        raise ValueError(f"affinity F must be >= 0, got {f}")
    sg = math.sqrt(g)
    # Numerically stable for arbitrarily large F: divide num & den by e^{F/2}
    em = math.exp(-0.5 * f)
    ratio = (1.0 + sg * em) / (em + sg)
    return (ratio * ratio) / g


def kpr1_min_cycle_affinity(gamma: float, required_error: float) -> float:
    """Exact minimum cycle affinity ``F_min`` for target 1-stage error ``η_req ∈ (γ⁻², γ⁻¹)``."""
    g = float(gamma)
    eta = float(required_error)
    if g <= 1.0:
        raise ValueError(f"gamma must be > 1, got {g}")
    if eta <= 0.0:
        raise ValueError(f"required_error must be > 0, got {eta}")
    if eta >= 1.0 / g:
        return 0.0
    if eta <= 1.0 / (g * g):
        raise ValueError(
            f"Hopfield impossibility: required_error={eta:.6g} <= 1/gamma^2={1.0 / (g * g):.6g} "
            "(no finite cycle affinity suffices in 1 stage)"
        )
    sg = math.sqrt(g)
    s_eta = math.sqrt(eta)
    return 2.0 * math.log((sg - math.sqrt(g * eta)) / (g * s_eta - 1.0))


# ---------------------------------------------------------------------------
# Multi-stage M-checkpoint cascade Pareto frontier & universal Y^(gamma - 1) law
# ---------------------------------------------------------------------------


def cascade_yield(stage_yields: Sequence[Fraction | int | float | str]) -> Fraction:
    """Exact overall cognate yield ``Y = prod_j f_j``."""
    if not stage_yields:
        raise ValueError("stage_yields must be non-empty")
    out = Fraction(1)
    for idx, val in enumerate(stage_yields):
        fj = _to_pos_fraction(f"stage_yields[{idx}]", val)
        if fj > 1:
            raise ValueError(f"stage_yields[{idx}] must be <= 1, got {fj}")
        out *= fj
    return out


def cascade_error(
    gamma: Fraction | int | float | str,
    stage_yields: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact M-checkpoint proofreading error ``η = prod_j (γ - (γ - 1) f_j)⁻¹``."""
    fg = _to_fraction("gamma", gamma)
    if fg <= 1:
        raise ValueError(f"gamma must be > 1, got {fg}")
    if not stage_yields:
        raise ValueError("stage_yields must be non-empty")
    denom = Fraction(1)
    for idx, val in enumerate(stage_yields):
        fj = _to_pos_fraction(f"stage_yields[{idx}]", val)
        if fj > 1:
            raise ValueError(f"stage_yields[{idx}] must be <= 1, got {fj}")
        denom *= fg - (fg - 1) * fj
    return Fraction(1) / denom


def cascade_pareto_error_floor(gamma: float, yield_val: float, stages: int) -> float:
    """Exact finite-M Pareto floor ``(γ - (γ - 1) Y^{1/M})^{-M}``.

    Uses ``expm1`` and ``log1p`` to avoid catastrophic cancellation at large ``stages``.
    """
    g = float(gamma)
    y = float(yield_val)
    if g <= 1.0:
        raise ValueError(f"gamma must be > 1, got {g}")
    if not (0.0 < y <= 1.0):
        raise ValueError(f"yield_val must be in (0, 1], got {y}")
    if stages < 1:
        raise ValueError(f"stages M must be >= 1, got {stages}")
    delta_f = -math.expm1(math.log(y) / stages)
    return math.exp(-stages * math.log1p((g - 1.0) * delta_f))


def cascade_yield_and_waste_bounds(
    gamma: float,
    required_error: float,
    stages: int,
) -> tuple[float, float]:
    """Exact finite-M ``(max_cognate_yield, min_futile_waste)`` for error ``η ∈ (γ^{-M}, 1]``."""
    g = float(gamma)
    eta = float(required_error)
    if g <= 1.0:
        raise ValueError(f"gamma must be > 1, got {g}")
    if stages < 1:
        raise ValueError(f"stages M must be >= 1, got {stages}")
    if not (g ** (-stages) < eta <= 1.0):
        raise ValueError(f"required_error={eta:.6g} must lie in (gamma^-M={g ** (-stages):.6g}, 1]")
    r = eta ** (-1.0 / stages)
    y_max = ((g - r) / (g - 1.0)) ** stages
    w_min = ((g - 1.0) / (g - r)) ** stages - 1.0
    return y_max, w_min


def universal_yield_error_floor(gamma: float, yield_val: float) -> float:
    """Stage-independent universal conservation floor ``η_∞(γ, Y) = Y^{γ - 1}``."""
    g = float(gamma)
    y = float(yield_val)
    if g <= 1.0:
        raise ValueError(f"gamma must be > 1, got {g}")
    if not (0.0 < y <= 1.0):
        raise ValueError(f"yield_val must be in (0, 1], got {y}")
    return y ** (g - 1.0)


def universal_yield_and_waste_bounds(gamma: float, required_error: float) -> tuple[float, float]:
    """Stage-independent ``(Y_max = η^{1/(γ-1)}, W_min = η^{-1/(γ-1)} - 1)``."""
    g = float(gamma)
    eta = float(required_error)
    if g <= 1.0:
        raise ValueError(f"gamma must be > 1, got {g}")
    if not (0.0 < eta <= 1.0):
        raise ValueError(f"required_error must be in (0, 1], got {eta}")
    y_max = eta ** (1.0 / (g - 1.0))
    w_min = eta ** (-1.0 / (g - 1.0)) - 1.0
    return y_max, w_min
