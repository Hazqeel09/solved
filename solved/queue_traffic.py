"""Exact sample-path and formula oracles for Little's law, Pollaczek-Khinchine and Kingman.

* ``occupancy_integral`` computes ``int_0^T N(t) dt`` by an event sweep (exact, Fractions), an
  oracle independent of the identity ``sum_i (d_i - a_i)``.
* ``pollaczek_khinchine_wait`` and ``kingman_gg1_wait`` evaluate closed-form formulas; Kingman's is
  an approximation.  ``simulate_mg1_lindley`` is a seeded Monte-Carlo simulation (floats): a
  sanity check, NOT a certificate.
"""

from __future__ import annotations

import random
from fractions import Fraction
from typing import Callable, Sequence


def _check_trace(
    arrivals: Sequence[Fraction], departures: Sequence[Fraction], horizon: Fraction
) -> None:
    if len(arrivals) != len(departures):
        raise ValueError("arrivals and departures must have equal length")
    if horizon < 0:
        raise ValueError("horizon must be nonnegative")
    for a, d in zip(arrivals, departures):
        if not (0 <= a <= d <= horizon):
            raise ValueError("require 0 <= arrival <= departure <= horizon")


def total_sojourn(arrivals: Sequence[Fraction], departures: Sequence[Fraction]) -> Fraction:
    """``sum_i (d_i - a_i)``."""
    if len(arrivals) != len(departures):
        raise ValueError("arrivals and departures must have equal length")
    return sum((d - a for a, d in zip(arrivals, departures)), Fraction(0))


def occupancy_integral(
    arrivals: Sequence[Fraction], departures: Sequence[Fraction], horizon: Fraction
) -> Fraction:
    """Exact ``int_0^T N(t) dt`` by sweeping the sorted events; customer i is present on [a_i, d_i)."""
    _check_trace(arrivals, departures, horizon)
    events = sorted([(a, 1) for a in arrivals] + [(d, -1) for d in departures])
    area, n_now, last = Fraction(0), 0, Fraction(0)
    for time, delta in events:
        area += n_now * (time - last)
        n_now += delta
        last = time
    area += n_now * (horizon - last)
    return area


def little_triplet(
    arrivals: Sequence[Fraction], departures: Sequence[Fraction], horizon: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return ``(L, lambda, W)`` = (time-average number, arrival rate, mean sojourn)."""
    _check_trace(arrivals, departures, horizon)
    if horizon == 0 or not arrivals:
        raise ValueError("need horizon > 0 and at least one customer")
    m = len(arrivals)
    return (
        occupancy_integral(arrivals, departures, horizon) / horizon,
        Fraction(m) / horizon,
        total_sojourn(arrivals, departures) / m,
    )


def pollaczek_khinchine_wait(rho: Fraction, mean_service: Fraction, cs_sq: Fraction) -> Fraction:
    """The P-K formula rho * E[S] * (1 + cs^2) / (2 * (1 - rho)) for the mean M/G/1 queueing delay."""
    if not (0 < rho < 1) or mean_service <= 0 or cs_sq < 0:
        raise ValueError("require rho in (0, 1), mean_service > 0, cs_sq >= 0")
    return rho * mean_service * (Fraction(1, 1) + cs_sq) / (Fraction(2, 1) * (Fraction(1, 1) - rho))


def kingman_gg1_wait(
    rho: Fraction, ca_sq: Fraction, cs_sq: Fraction, mean_service: Fraction
) -> Fraction:
    """Kingman's G/G/1 *approximation* (rho / (1 - rho)) * ((ca^2 + cs^2) / 2) * E[S]."""
    if not (0 < rho < 1) or ca_sq < 0 or cs_sq < 0 or mean_service <= 0:
        raise ValueError("invalid Kingman G/G/1 inputs")
    return (rho / (Fraction(1, 1) - rho)) * ((ca_sq + cs_sq) / Fraction(2, 1)) * mean_service


def sped_up_wait(rho: Fraction, mean_service: Fraction, cs_sq: Fraction, k: Fraction) -> Fraction:
    """P-K wait when the service is ``k`` times faster at the same utilisation (= wait / k)."""
    if k <= 0:
        raise ValueError("speed-up factor must be positive")
    return pollaczek_khinchine_wait(rho, mean_service / k, cs_sq)


def simulate_mg1_lindley(
    lam: float, service: Callable[[random.Random], float], n: int, seed: int
) -> tuple[float, list[float], list[float]]:
    """Seeded FIFO M/G/1 simulation by Lindley's recursion ``W_{k+1} = max(0, W_k + S_k - A_{k+1})``.

    Returns (mean queueing delay, arrival times, departure times).  NON-CERTIFICATE.
    """
    if lam <= 0 or n < 1:
        raise ValueError("require lam > 0 and n >= 1")
    rng = random.Random(seed)
    t_arr = 0.0
    prev_dep = 0.0
    waits: list[float] = []
    arrivals: list[float] = []
    departures: list[float] = []
    for _ in range(n):
        t_arr += rng.expovariate(lam)
        start = max(t_arr, prev_dep)
        waits.append(start - t_arr)
        prev_dep = start + service(rng)
        arrivals.append(t_arr)
        departures.append(prev_dep)
    return sum(waits) / n, arrivals, departures
