"""Exact and floating-point oracles for finite-space Feynman--Kac and importance-sampling bounds.

Companion to ``results/feynman-kac-smc-barriers`` and
``formal/Formal/Physics/FeynmanKacSMC.lean``. Implements the Feynman--Kac mass recursion, Kish ESS,
chi-square tensorization for product laws, a Chebyshev-type finite-sample importance-sampling
lower bound (in the spirit of, but not equal to, Chatterjee--Diaconis 2018, Thm 1.1), Renyi-2
costs along a Gibbs tempering curve, the Cauchy--Schwarz schedule, and the law of total variance.
Nothing here simulates an SMC sampler.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

Number = Fraction | int


def _to_frac(value: Number) -> Fraction:
    return value if isinstance(value, Fraction) else Fraction(value)


@dataclass(frozen=True)
class FKTrajectoryExact:
    """Exact rational Feynman--Kac measure evolution and telescoping normalizers."""

    unnorm_measures: tuple[tuple[Fraction, ...], ...]
    norm_measures: tuple[tuple[Fraction, ...], ...]
    step_z: tuple[Fraction, ...]
    total_mass: Fraction
    product_z: Fraction


def run_feynman_kac_exact(
    mu0: Sequence[Number],
    potentials: Sequence[Sequence[Number]],
    kernels: Sequence[Sequence[Sequence[Number]]],
) -> FKTrajectoryExact:
    """Propagate an exact discrete-time Feynman--Kac model over ``T`` steps."""
    n = len(mu0)
    if n == 0:
        raise ValueError("state space must be non-empty")
    gamma = [_to_frac(x) for x in mu0]
    if any(x < 0 for x in gamma) or sum(gamma, Fraction(0)) != Fraction(1):
        raise ValueError("mu0 must be a valid probability distribution")
    t_steps = len(potentials)
    if len(kernels) != t_steps:
        raise ValueError("potentials and kernels must have equal horizon T")

    unnorm_list: list[tuple[Fraction, ...]] = [tuple(gamma)]
    norm_list: list[tuple[Fraction, ...]] = [tuple(gamma)]
    step_z_list: list[Fraction] = []
    prod_z = Fraction(1)

    for step in range(t_steps):
        g_t = [_to_frac(v) for v in potentials[step]]
        m_t = [[_to_frac(v) for v in row] for row in kernels[step]]
        if len(g_t) != n or any(v <= 0 for v in g_t):
            raise ValueError("potentials must be strictly positive of length n")
        if len(m_t) != n or any(len(row) != n for row in m_t):
            raise ValueError("kernels must be n x n Markov matrices")
        if any(any(v < 0 for v in row) or sum(row, Fraction(0)) != Fraction(1) for row in m_t):
            raise ValueError("kernel rows must be valid probability distributions")

        eta_t = norm_list[-1]
        z_t = sum((eta_t[x] * g_t[x] for x in range(n)), Fraction(0))
        step_z_list.append(z_t)
        prod_z *= z_t

        next_gamma = [
            sum((gamma[x] * g_t[x] * m_t[x][y] for x in range(n)), Fraction(0)) for y in range(n)
        ]
        mass = sum(next_gamma, Fraction(0))
        next_eta = [v / mass for v in next_gamma]
        gamma = next_gamma
        unnorm_list.append(tuple(next_gamma))
        norm_list.append(tuple(next_eta))

    total_mass = sum(gamma, Fraction(0))
    return FKTrajectoryExact(
        unnorm_measures=tuple(unnorm_list),
        norm_measures=tuple(norm_list),
        step_z=tuple(step_z_list),
        total_mass=total_mass,
        product_z=prod_z,
    )


def empirical_ess_exact(weights: Sequence[Number]) -> tuple[Fraction, Fraction]:
    """Return exact ``(ESS(w), CV^2(w))`` for nonnegative particle weights."""
    if not weights:
        raise ValueError("weights must be non-empty")
    wf = [_to_frac(x) for x in weights]
    if any(x < 0 for x in wf):
        raise ValueError("weights must be non-negative")
    total = sum(wf, Fraction(0))
    if total <= 0:
        raise ValueError("total weight must be strictly positive")
    n = len(wf)
    sum_sq = sum((x * x for x in wf), Fraction(0))
    ess = (total * total) / sum_sq
    mean_w = total / Fraction(n)
    cv2 = sum(((x / mean_w - Fraction(1)) ** 2 for x in wf), Fraction(0)) / Fraction(n)
    return ess, cv2


def sis_product_collapse_exact(
    step_p: Sequence[Sequence[Number]],
    step_q: Sequence[Sequence[Number]],
) -> tuple[Fraction, float, float]:
    """Return ``(1 + chi^2, D_2, relESS)`` of ``Q^T`` vs ``P^T`` for PRODUCT laws (tensorization)."""
    if len(step_p) != len(step_q):
        raise ValueError("step_p and step_q must have equal horizon")
    prod_moment = Fraction(1)
    for pt, qt in zip(step_p, step_q, strict=True):
        pf = [_to_frac(x) for x in pt]
        qf = [_to_frac(x) for x in qt]
        if len(pf) != len(qf) or not pf:
            raise ValueError("each step distribution must be non-empty of matching size")
        if any(x <= 0 for x in pf) or sum(pf, Fraction(0)) != Fraction(1):
            raise ValueError("step proposal P_t must be strictly positive summing to 1")
        if any(x < 0 for x in qf) or sum(qf, Fraction(0)) != Fraction(1):
            raise ValueError("step target Q_t must be non-negative summing to 1")
        prod_moment *= sum((q * q / p for p, q in zip(pf, qf, strict=True)), Fraction(0))
    renyi2 = math.log(float(prod_moment))
    rel_ess = 1.0 / float(prod_moment)
    return prod_moment, renyi2, rel_ess


@dataclass(frozen=True)
class ChatterjeeDiaconisAudit:
    """Quantities of the finite-sample importance-sampling lower bound (Chebyshev, KL + varentropy)."""

    kl: float
    varentropy: float
    threshold_l: float
    q_typical_mass: float
    q_chebyshev_floor: float
    miss_prob_lower: float
    l1_error_lower: float
    exact_l1_error: float | None


def chatterjee_diaconis_audit(
    p: Sequence[float],
    q: Sequence[float],
    n_samples: int,
    t_dev: float,
    compute_exact_l1: bool = False,
) -> ChatterjeeDiaconisAudit:
    """Evaluate the finite-sample lower bound and, on small spaces, the exact ``L^1`` error."""
    if not p or len(p) != len(q):
        raise ValueError("p and q must be non-empty of equal length")
    if any(x <= 0.0 for x in p) or abs(sum(p) - 1.0) > 1e-12:
        raise ValueError("p must be strictly positive summing to 1")
    if any(x < 0.0 for x in q) or abs(sum(q) - 1.0) > 1e-12:
        raise ValueError("q must be non-negative summing to 1")
    if n_samples < 0:
        raise ValueError("n_samples must be >= 0")
    if t_dev <= 0.0:
        raise ValueError("t_dev must be > 0")

    kl = sum(qx * math.log(qx / px) for px, qx in zip(p, q, strict=True) if qx > 0.0)
    varentropy = sum(
        qx * (math.log(qx / px) - kl) ** 2 for px, qx in zip(p, q, strict=True) if qx > 0.0
    )
    thresh_l = math.exp(kl - t_dev)
    in_a = [qx / px >= thresh_l for px, qx in zip(p, q, strict=True)]
    q_mass = sum(qx for qx, flag in zip(q, in_a, strict=True) if flag)
    q_floor = 1.0 - varentropy / (t_dev * t_dev)
    miss_lb = 1.0 - n_samples * math.exp(t_dev - kl)
    l1_lb = max(0.0, q_floor) * max(0.0, miss_lb)

    exact_l1: float | None = None
    if compute_exact_l1:
        k = len(p)
        if k**n_samples > 200_000:
            raise ValueError("exact enumeration too large; keep len(p)^n_samples <= 200000")
        ratios = [qx / px for px, qx in zip(p, q, strict=True)]
        total_err = 0.0
        for xs in itertools.product(range(k), repeat=n_samples):
            prob = 1.0
            z_hat = 0.0
            for idx in xs:
                prob *= p[idx]
                if in_a[idx]:
                    z_hat += ratios[idx]
            z_hat = z_hat / n_samples if n_samples > 0 else 0.0
            total_err += prob * abs(z_hat - q_mass)
        exact_l1 = total_err

    return ChatterjeeDiaconisAudit(
        kl=kl,
        varentropy=varentropy,
        threshold_l=thresh_l,
        q_typical_mass=q_mass,
        q_chebyshev_floor=q_floor,
        miss_prob_lower=miss_lb,
        l1_error_lower=l1_lb,
        exact_l1_error=exact_l1,
    )


def gibbs_tilt_float(p0: Sequence[float], energies: Sequence[float], beta: float) -> list[float]:
    """Boltzmann / Gibbs tilted distribution ``P_beta(x) propto p0(x) exp(-beta U(x))``."""
    if not p0 or len(p0) != len(energies):
        raise ValueError("p0 and energies must be non-empty of equal length")
    if any(x <= 0.0 for x in p0):
        raise ValueError("p0 must be strictly positive")
    shifts = [-beta * u for u in energies]
    m_max = max(shifts)
    unnorm = [px * math.exp(s - m_max) for px, s in zip(p0, shifts, strict=True)]
    z = sum(unnorm)
    return [v / z for v in unnorm]


def annealing_bridge_renyi2(
    p0: Sequence[float],
    energies: Sequence[float],
    beta: float,
    t_steps: int,
) -> tuple[list[float], float, float]:
    """Compute per-step and cumulative Rényi-2 costs along a ``T``-step uniform SMC bridge.

    Returns ``(step_d2_list, cumulative_d2, max_energy_var_bound)`` where the
    uniform Popoviciu variance ceiling is ``V = (max(U) - min(U))^2 / 4``.
    """
    if t_steps < 1:
        raise ValueError("t_steps must be >= 1")
    if beta < 0.0:
        raise ValueError("beta must be >= 0")
    step_d2: list[float] = []
    for k in range(t_steps):
        g0 = k * (beta / t_steps)
        g1 = (k + 1) * (beta / t_steps)
        p_prev = gibbs_tilt_float(p0, energies, g0)
        p_next = gibbs_tilt_float(p0, energies, g1)
        second_moment = sum(q * q / p for p, q in zip(p_prev, p_next, strict=True))
        step_d2.append(math.log(second_moment))
    u_range = max(energies) - min(energies)
    v_pop = (u_range * u_range) / 4.0
    return step_d2, sum(step_d2), v_pop * (beta * beta) / t_steps


def optimal_annealing_schedule_exact(
    local_vars: Sequence[Number],
    beta: Number,
) -> tuple[list[Fraction], Fraction]:
    """Exact Cauchy--Schwarz optimal spacing ``Delta_t* = beta * v_t^(-1) / sum_j v_j^(-1)``.

    Returns ``(deltas, minimum_action)`` where ``minimum_action = beta^2 / sum_t v_t^(-1)``.
    """
    if not local_vars:
        raise ValueError("local_vars must be non-empty")
    vf = [_to_frac(x) for x in local_vars]
    if any(x <= 0 for x in vf):
        raise ValueError("local variances must be strictly positive")
    bf = _to_frac(beta)
    inv_sum = sum((Fraction(1) / v for v in vf), Fraction(0))
    deltas = [bf * (Fraction(1) / v) / inv_sum for v in vf]
    min_action = (bf * bf) / inv_sum
    return deltas, min_action


def rao_blackwell_decomposition_exact(
    p: Sequence[Number],
    stat: Sequence[int],
    f: Sequence[Number],
) -> tuple[list[Fraction], Fraction, Fraction, Fraction]:
    """Exact finite Law of Total Variance: ``(f_hat, Var(f), Var(f_hat), E[(f - f_hat)^2])``."""
    if not p or not (len(p) == len(stat) == len(f)):
        raise ValueError("p, stat, and f must be non-empty of equal length")
    pf = [_to_frac(x) for x in p]
    ff = [_to_frac(x) for x in f]
    if any(x < 0 for x in pf) or sum(pf, Fraction(0)) != Fraction(1):
        raise ValueError("p must be a valid probability distribution")

    fiber_mass: dict[int, Fraction] = {}
    fiber_num: dict[int, Fraction] = {}
    for px, g, fx in zip(pf, stat, ff, strict=True):
        fiber_mass[g] = fiber_mass.get(g, Fraction(0)) + px
        fiber_num[g] = fiber_num.get(g, Fraction(0)) + px * fx

    f_hat = [fiber_num[g] / fiber_mass[g] if fiber_mass[g] != 0 else Fraction(0) for g in stat]
    mu = sum((px * fx for px, fx in zip(pf, ff, strict=True)), Fraction(0))
    var_f = sum((px * (fx - mu) ** 2 for px, fx in zip(pf, ff, strict=True)), Fraction(0))
    var_hat = sum((px * (hx - mu) ** 2 for px, hx in zip(pf, f_hat, strict=True)), Fraction(0))
    within = sum(
        (px * (fx - hx) ** 2 for px, fx, hx in zip(pf, ff, f_hat, strict=True)),
        Fraction(0),
    )
    return f_hat, var_f, var_hat, within
