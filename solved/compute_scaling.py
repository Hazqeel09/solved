"""Exact rational checks for Amdahl's law, the Roofline model algebra, and halving budgets.

Elementary arithmetic helpers (split out of `online_elond`); the Roofline floor is a model
assumption, not a derived hardware fact.
"""

from __future__ import annotations

from fractions import Fraction


def _as_fraction(x: int | Fraction) -> Fraction:
    if isinstance(x, bool):
        raise TypeError("boolean is not a valid numeric value")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    raise TypeError(f"expected int or Fraction, got {type(x).__name__}")


def amdahl_speedup_exact(fraction_accel: int | Fraction, factor: int | Fraction) -> Fraction:
    """Return exact Amdahl speedup `1 / (1 - p + p / k)`."""
    p = _as_fraction(fraction_accel)
    k = _as_fraction(factor)
    if not (0 <= p < 1):
        raise ValueError("fraction_accel must lie in [0, 1)")
    if k < 1:
        raise ValueError("factor must be >= 1")
    return Fraction(1, 1) / (1 - p + p / k)


def roofline_latency_exact(
    flops: int | Fraction,
    traffic_bytes: int | Fraction,
    peak_compute: int | Fraction,
    bandwidth: int | Fraction,
) -> tuple[Fraction, Fraction, str]:
    """Return `(min_latency, ridge_intensity, regime)` for exact Roofline analysis."""
    f = _as_fraction(flops)
    b = _as_fraction(traffic_bytes)
    pi = _as_fraction(peak_compute)
    beta = _as_fraction(bandwidth)
    if f < 0 or b <= 0 or pi <= 0 or beta <= 0:
        raise ValueError("require flops >= 0 and bytes, peak_compute, bandwidth > 0")
    t_comp = f / pi
    t_mem = b / beta
    ridge = pi / beta
    regime = "memory-bound" if f / b <= ridge else "compute-bound"
    return max(t_comp, t_mem), ridge, regime


def amdahl_speedup_bounds_exact(
    fraction_accel: int | Fraction, factor: int | Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return `(S, factor, 1 / (1 - p))` for Amdahl speedup `S`; `S <= factor` and `S < 1/(1-p)` for `p > 0`."""
    p = _as_fraction(fraction_accel)
    speed = amdahl_speedup_exact(p, factor)
    return speed, _as_fraction(factor), Fraction(1) / (1 - p)


def roofline_throughput_ceiling_exact(
    flops: int | Fraction,
    traffic_bytes: int | Fraction,
    peak_compute: int | Fraction,
    bandwidth: int | Fraction,
) -> Fraction:
    """Return `min(P, (F/B) * beta)`, the roofline throughput ceiling (model assumption)."""
    f = _as_fraction(flops)
    b = _as_fraction(traffic_bytes)
    pi = _as_fraction(peak_compute)
    beta = _as_fraction(bandwidth)
    if f < 0 or b <= 0 or pi <= 0 or beta <= 0:
        raise ValueError("require flops >= 0 and bytes, peak_compute, bandwidth > 0")
    return min(pi, f / b * beta)


def successive_halving_total_exact(
    n0: int, eta: int, rounds: int, base_budget: int | Fraction
) -> tuple[Fraction, list[int]]:
    """Simulate successive halving: `n_k = floor(n0 / eta^k)` survivors get budget `b0 * eta^k`.

    Returns `(total_consumption, survivor_counts)`; the total is at most `rounds * n0 * b0`
    and equals it when `eta^k` divides `n0` for every `k < rounds`.
    """
    if n0 < 1 or rounds < 1 or eta < 2:
        raise ValueError("require n0 >= 1, rounds >= 1, eta >= 2")
    b0 = _as_fraction(base_budget)
    if b0 < 0:
        raise ValueError("base_budget must be non-negative")
    counts = [n0 // eta**k for k in range(rounds)]
    total = sum((Fraction(counts[k]) * b0 * eta**k for k in range(rounds)), Fraction(0))
    return total, counts
