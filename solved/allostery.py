"""Exact evaluators for allosteric cooperativity and coupling bounds.

Corresponds to the Lean 4 statements in ``Formal.Biophysics.Allostery``:
- MWC Hill-slope variance decomposition and ceiling
- 2-site KNF vs. MWC cooperativity separation
- 4-state Ensemble Allosteric Model (EAM) population-shift factorization and ceiling
- serial binary Markov chain end-to-end shift (product of link shifts) and uniform-budget bound
``Fraction`` functions are exact; ``float`` functions are numerical helpers.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class MWCHillExact:
    """Exact rational decomposition of the n-site MWC Hill slope."""

    r_state: Fraction
    t_state: Fraction
    p_r: Fraction
    p_t: Fraction
    within_var: Fraction
    between_var: Fraction
    hill_slope: Fraction


def mwc_hill_exact(
    n: int,
    L: Fraction,
    c: Fraction,
    x: Fraction,
) -> MWCHillExact:
    """Compute exact rational MWC state fractions, variance split, and Hill slope."""
    if n < 1:
        raise ValueError("n must be >= 1")
    if L <= 0 or c <= 0 or x <= 0:
        raise ValueError("L, c, and x must be strictly positive")

    a = (1 + x) ** n
    b = L * (1 + c * x) ** n
    z = a + b
    r_state = a / z
    t_state = b / z
    p_r = x / (1 + x)
    p_t = (c * x) / (1 + c * x)
    within_var = r_state * p_r * (1 - p_r) + t_state * p_t * (1 - p_t)
    between_var = r_state * t_state * (p_r - p_t) ** 2
    hill_slope = 1 + Fraction(n - 1) * (between_var / (within_var + between_var))
    return MWCHillExact(
        r_state=r_state,
        t_state=t_state,
        p_r=p_r,
        p_t=p_t,
        within_var=within_var,
        between_var=between_var,
        hill_slope=hill_slope,
    )


def mwc_hill_ceiling_rational(n: int, sqrt_c: Fraction) -> Fraction:
    """MWC Hill-slope ceiling 1 + (n - 1) * ((1 - sqrt_c)/(1 + sqrt_c))^2."""
    if n < 1:
        raise ValueError("n must be >= 1")
    if sqrt_c <= 0:
        raise ValueError("sqrt_c must be strictly positive")
    ratio = (1 - sqrt_c) / (1 + sqrt_c)
    return 1 + Fraction(n - 1) * (ratio**2)


def knf2_hill_exact(omega: Fraction, x: Fraction) -> Fraction:
    """Exact rational 2-site KNF Hill slope 1 + (omega - 1) x / ((1 + x)(1 + omega x))."""
    if omega <= 0 or x <= 0:
        raise ValueError("omega and x must be strictly positive")
    return 1 + (omega - 1) * x / ((1 + x) * (1 + omega * x))


def knf2_extremum_rational(sqrt_omega: Fraction) -> Fraction:
    """Exact global extremum 2 * sqrt_omega / (1 + sqrt_omega) of 2-site KNF Hill slope."""
    if sqrt_omega <= 0:
        raise ValueError("sqrt_omega must be strictly positive")
    return (2 * sqrt_omega) / (1 + sqrt_omega)


@dataclass(frozen=True)
class EAMShiftExact:
    """Exact rational 4-state EAM shift factorization."""

    pa_0: Fraction
    pa_alpha: Fraction
    pb_0: Fraction
    pb_alpha: Fraction
    link_shift: Fraction
    delta_pb: Fraction


def eam_shift_exact(
    k_a: Fraction,
    k_b: Fraction,
    gamma: Fraction,
    alpha: Fraction,
) -> EAMShiftExact:
    """Exact rational 4-state EAM population shift and binary-link amplitude."""
    if k_a <= 0 or k_b <= 0 or gamma <= 0 or alpha < 0:
        raise ValueError("k_a, k_b, gamma must be > 0 and alpha >= 0")

    def _pa(a: Fraction) -> Fraction:
        num = k_a * (1 + a) * (1 + k_b * gamma)
        return num / (1 + k_b + num)

    def _pb(a: Fraction) -> Fraction:
        num = k_b + k_a * k_b * gamma * (1 + a)
        den = 1 + k_b + k_a * (1 + a) * (1 + k_b * gamma)
        return num / den

    pa0 = _pa(Fraction(0))
    pa_a = _pa(alpha)
    pb0 = _pb(Fraction(0))
    pb_a = _pb(alpha)
    lshift = (k_b * gamma) / (1 + k_b * gamma) - k_b / (1 + k_b)
    return EAMShiftExact(
        pa_0=pa0,
        pa_alpha=pa_a,
        pb_0=pb0,
        pb_alpha=pb_a,
        link_shift=lshift,
        delta_pb=pb_a - pb0,
    )


def link_shift_ceiling_rational(sqrt_gamma: Fraction) -> Fraction:
    """Exact rational link-shift ceiling |sqrt_gamma - 1| / (sqrt_gamma + 1)."""
    if sqrt_gamma <= 0:
        raise ValueError("sqrt_gamma must be strictly positive")
    return abs(sqrt_gamma - 1) / (sqrt_gamma + 1)


def cascade_shift_exact(ks: list[Fraction], gammas: list[Fraction]) -> Fraction:
    """Exact rational end-to-end shift across an m-link serial allosteric chain."""
    if len(ks) != len(gammas):
        raise ValueError("ks and gammas must have equal length")
    prod = Fraction(1)
    for k, g in zip(ks, gammas, strict=True):
        if k <= 0 or g <= 0:
            raise ValueError("All K_j and gamma_j must be strictly positive")
        prod *= (k * g) / (1 + k * g) - k / (1 + k)
    return prod


def cascade_budget_bounds(couplings_j: list[float]) -> tuple[float, float]:
    """Return (non-uniform ceiling, uniform-budget ceiling) for positive coupling strengths."""
    if not couplings_j:
        raise ValueError("couplings_j must be nonempty")
    if any(j <= 0.0 for j in couplings_j):
        raise ValueError("All coupling strengths must be strictly positive")
    non_uniform = math.prod(math.tanh(j / 4.0) for j in couplings_j)
    mean_j = sum(couplings_j) / len(couplings_j)
    uniform = math.tanh(mean_j / 4.0) ** len(couplings_j)
    return non_uniform, uniform


def eam_states_enumerated(
    k_a: Fraction, k_b: Fraction, gamma: Fraction, alpha: Fraction
) -> tuple[Fraction, Fraction]:
    """Brute-force ``(P_A, P_B)`` by enumerating the four Boltzmann states (A, B).

    Weights: (0,0) -> 1, (0,1) -> K_B, (1,0) -> K_A (1 + alpha), (1,1) -> K_A (1 + alpha) K_B gamma.
    """
    if k_a <= 0 or k_b <= 0 or gamma <= 0 or alpha < 0:
        raise ValueError("k_a, k_b, gamma must be > 0 and alpha >= 0")
    w = {
        (0, 0): Fraction(1),
        (0, 1): k_b,
        (1, 0): k_a * (1 + alpha),
        (1, 1): k_a * (1 + alpha) * k_b * gamma,
    }
    z = sum(w.values())
    p_a = sum(v for (a, _), v in w.items() if a) / z
    p_b = sum(v for (_, b), v in w.items() if b) / z
    return p_a, p_b


def chain_end_shift_enumerated(ks: list[Fraction], gammas: list[Fraction]) -> Fraction:
    """``P(s_m = 1 | s_0 = 1) - P(s_m = 1 | s_0 = 0)`` by summing over all 2^m state paths.

    Link j: ``P(s_j = 1 | s_{j-1} = 1) = K_j g_j / (1 + K_j g_j)`` and
    ``P(s_j = 1 | s_{j-1} = 0) = K_j / (1 + K_j)``.
    """
    if len(ks) != len(gammas):
        raise ValueError("ks and gammas must have equal length")
    m = len(ks)
    if any(k <= 0 for k in ks) or any(g <= 0 for g in gammas):
        raise ValueError("All K_j and gamma_j must be strictly positive")

    def end_prob(start: int) -> Fraction:
        total = Fraction(0)
        for path in range(1 << m):
            prob = Fraction(1)
            prev = start
            for j in range(m):
                state = path >> j & 1
                p_one = ks[j] * gammas[j] / (1 + ks[j] * gammas[j]) if prev else ks[j] / (1 + ks[j])
                prob *= p_one if state else 1 - p_one
                prev = state
            if prev == 1:
                total += prob
        return total

    if m == 0:
        return Fraction(1)
    return end_prob(1) - end_prob(0)
