"""Exact rational oracles for battery maximum power transfer and Peukert-law discharge."""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence


def max_power_point(voc: Fraction, r_int: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """Return (i_star, p_max, eta_at_max) for resistive battery source."""
    if voc <= 0 or r_int <= 0:
        raise ValueError("voc and r_int must be positive")
    i_star = voc / (Fraction(2, 1) * r_int)
    p_max = voc * voc / (Fraction(4, 1) * r_int)
    eta = Fraction(1, 1) - i_star * r_int / voc
    return i_star, p_max, eta


def load_power_and_efficiency(
    voc: Fraction, r_int: Fraction, current: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (load_power, electrical_efficiency) at current I."""
    if voc <= 0 or r_int <= 0 or current <= 0 or current >= voc / r_int:
        raise ValueError("require voc > 0, r_int > 0, and 0 < current < voc / r_int")
    power = current * (voc - current * r_int)
    eta = Fraction(1, 1) - current * r_int / voc
    return power, eta


def sag_thrust_fraction(sag: Fraction) -> tuple[Fraction, Fraction]:
    """Return (remaining_thrust_fraction, fractional_thrust_loss) under voltage sag s in (0, 1)."""
    if not (0 < sag < 1):
        raise ValueError("sag must lie in (0, 1)")
    rem = (Fraction(1, 1) - sag) ** 2
    return rem, Fraction(1, 1) - rem


def peukert_effective_capacity(c0: float, i0: float, current: float, k_exp: float) -> float:
    """Evaluate Peukert effective capacity C0 * (I0 / I)^(k - 1) for k > 1."""
    if c0 <= 0.0 or i0 <= 0.0 or current <= 0.0 or k_exp <= 1.0:
        raise ValueError("c0, i0, current > 0 and k_exp > 1 required")
    return c0 * ((i0 / current) ** (k_exp - 1.0))


def mission_energy(
    p_hover: Fraction, p_sprint: Fraction, total_time: Fraction, sprint_time: Fraction
) -> Fraction:
    """Return exact mission energy Ph*(T - ts) + Ps*ts."""
    if (
        p_hover <= 0
        or p_sprint <= p_hover
        or total_time <= 0
        or not (0 <= sprint_time <= total_time)
    ):
        raise ValueError("invalid power or time parameters")
    return p_hover * (total_time - sprint_time) + p_sprint * sprint_time


def load_resistance_power(voc: Fraction, r_int: Fraction, r_load: Fraction) -> Fraction:
    """Power Voc^2 R / (R + Rint)^2 delivered to a resistive load R by a Thevenin source."""
    if voc <= 0 or r_int <= 0 or r_load <= 0:
        raise ValueError("voc, r_int and r_load must be positive")
    return voc * voc * r_load / (r_load + r_int) ** 2


def peukert_drain(durations: Sequence[Fraction], currents: Sequence[Fraction], k: int) -> Fraction:
    """Peukert drain sum tau_i * I_i^k (integer k >= 2 so the value is exact)."""
    if len(durations) != len(currents) or not durations:
        raise ValueError("durations and currents must be nonempty and of equal length")
    if not isinstance(k, int) or isinstance(k, bool) or k < 2:
        raise ValueError("k must be an integer >= 2")
    if any(t <= 0 for t in durations) or any(i < 0 for i in currents):
        raise ValueError("durations must be positive and currents nonnegative")
    return sum((t * i**k for t, i in zip(durations, currents)), Fraction(0))


def constant_current_drain(
    durations: Sequence[Fraction], currents: Sequence[Fraction], k: int
) -> Fraction:
    """Lower bound T (Q/T)^k: the drain of the constant-current profile delivering the same charge."""
    peukert_drain(durations, currents, k)  # validates inputs
    total_t = sum(durations, Fraction(0))
    charge = sum((t * i for t, i in zip(durations, currents)), Fraction(0))
    return total_t * (charge / total_t) ** k
