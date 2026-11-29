"""Exact nonlinear thermodynamic response bounds for nonequilibrium Markov networks.

Companion to ``results/nonequilibrium-nonlinear-response/PROOF.md`` and the Lean 4 / Mathlib
formalization in ``formal/Formal/Biophysics/NonequilibriumResponse.lean``.

Exact rational ``fractions.Fraction`` arithmetic is used for rank-1 perturbed steady-state
observables, semilog derivatives, Kirchhoff spanning-tree steady-state weights on continuous-time
Markov N-rings, master-equation stationarity residuals, and edge-partition decompositions.
Transcendental functions (``exp``, ``log``, ``sqrt``, ``tanh``) evaluate the exact finite-
perturbation nonlinear odds-ratio ceiling, two-tanh occupancy-shift ceiling, multi-edge
composition ceilings, and minimum thermodynamic cycle affinity.
"""

from __future__ import annotations

import math
from collections.abc import Collection, Sequence
from fractions import Fraction


def _to_fraction(name: str, value: Fraction | int | float | str) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if isinstance(value, (int, str)):
        return Fraction(value)
    if isinstance(value, float):
        return Fraction(str(value))
    raise TypeError(f"{name} must be rational-convertible, got {type(value).__name__}")


def _to_positive_fraction(name: str, value: Fraction | int | float | str) -> Fraction:
    out = _to_fraction(name, value)
    if out <= 0:
        raise ValueError(f"{name} must be strictly positive, got {out}")
    return out


# ---------------------------------------------------------------------------
# Rank-1 perturbed steady-state observable
# ---------------------------------------------------------------------------


def rank1_response(
    a0: Fraction | int | float | str,
    b0: Fraction | int | float | str,
    a1: Fraction | int | float | str,
    b1: Fraction | int | float | str,
    s: Fraction | int | float | str,
) -> Fraction:
    """Exact rank-1 observable ``r(s) = (a0 + a1 * s) / ((a0 + b0) + (a1 + b1) * s)``."""
    fa0 = _to_positive_fraction("a0", a0)
    fb0 = _to_positive_fraction("b0", b0)
    fa1 = _to_positive_fraction("a1", a1)
    fb1 = _to_positive_fraction("b1", b1)
    fs = _to_positive_fraction("s", s)
    return (fa0 + fa1 * fs) / ((fa0 + fb0) + (fa1 + fb1) * fs)


def rank1_semilog_derivative(
    a0: Fraction | int | float | str,
    b0: Fraction | int | float | str,
    a1: Fraction | int | float | str,
    b1: Fraction | int | float | str,
    s: Fraction | int | float | str,
) -> Fraction:
    """Exact semilog derivative ``s * r'(s) = s * (a1 * b0 - a0 * b1) / Z(s)^2``."""
    fa0 = _to_positive_fraction("a0", a0)
    fb0 = _to_positive_fraction("b0", b0)
    fa1 = _to_positive_fraction("a1", a1)
    fb1 = _to_positive_fraction("b1", b1)
    fs = _to_positive_fraction("s", s)
    z = (fa0 + fb0) + (fa1 + fb1) * fs
    return fs * (fa1 * fb0 - fa0 * fb1) / (z * z)


def rank1_odds_ratio(
    a0: Fraction | int | float | str,
    b0: Fraction | int | float | str,
    a1: Fraction | int | float | str,
    b1: Fraction | int | float | str,
    s: Fraction | int | float | str,
    c: Fraction | int | float | str,
) -> Fraction:
    """Exact finite-perturbation odds ratio ``(r(c s)/(1-r(c s))) / (r(s)/(1-r(s)))``."""
    fs = _to_positive_fraction("s", s)
    fc = _to_positive_fraction("c", c)
    r0 = rank1_response(a0, b0, a1, b1, fs)
    r1 = rank1_response(a0, b0, a1, b1, fc * fs)
    return (r1 * (1 - r0)) / (r0 * (1 - r1))


def exact_rational_witness(
    u: Fraction | int | float | str,
    t: Fraction | int | float | str,
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Exact witness ``(a0, b0, a1, b1) = (u, u*t, t, 1)`` attaining both nonlinear ceilings.

    For ``u >= 1`` (so ``c = u^2``) and ``t >= 1`` (so ``e^F = t^2``), at baseline ``s = 1``:
    - ``a1 * b0 / (a0 * b1) = t^2 = e^F``,
    - ``r(1) = (u + t) / ((u + 1)(t + 1))``, ``r(u^2) = (1 + u*t) / ((u + 1)(t + 1))``,
    - ``odds_ratio = ((1 + u*t) / (u + t))^2``,
    - ``r(u^2) - r(1) = ((u - 1)/(u + 1)) * ((t - 1)/(t + 1)) = tanh(ln(c)/4) * tanh(F/4)``.
    """
    fu = _to_positive_fraction("u", u)
    ft = _to_positive_fraction("t", t)
    if fu < 1:
        raise ValueError(f"u must be >= 1, got {fu}")
    if ft < 1:
        raise ValueError(f"t must be >= 1, got {ft}")
    return (fu, fu * ft, ft, Fraction(1))


# ---------------------------------------------------------------------------
# Nonlinear finite-perturbation response ceilings & inverse affinity cost
# ---------------------------------------------------------------------------


def _validate_delta_affinity(delta: float, affinity: float) -> tuple[float, float]:
    d = float(delta)
    f = float(affinity)
    if d < 0:
        raise ValueError(f"barrier perturbation delta must be >= 0, got {d}")
    if f < 0:
        raise ValueError(f"cycle affinity F must be >= 0, got {f}")
    return d, f


def nonlinear_sqrt_odds_ceiling(delta: float, affinity: float) -> float:
    """Exact square-root odds-ratio factor ``K(Delta, F) = (1 + e^{(Delta+F)/2}) / (e^{Delta/2} + e^{F/2})``."""
    d, f = _validate_delta_affinity(delta, affinity)
    # Numerically stable form: (e^{-(d+f)/2} + 1) / (e^{-f/2} + e^{-d/2})
    return (math.exp(-0.5 * (d + f)) + 1.0) / (math.exp(-0.5 * f) + math.exp(-0.5 * d))


def nonlinear_odds_ratio_ceiling(delta: float, affinity: float) -> float:
    """Exact finite-perturbation nonlinear odds-ratio ceiling ``K(Delta, F)^2``."""
    k = nonlinear_sqrt_odds_ceiling(delta, affinity)
    return k * k


def nonlinear_log_odds_ceiling(delta: float, affinity: float) -> float:
    """Exact finite-perturbation nonlinear log-odds ceiling ``2 ln K(Delta, F)``.

    Uses the exact identity ``2 ln K(Delta, F) = 4 atanh(tanh(Delta/4) * tanh(F/4))``
    in the small/moderate regime (avoiding cancellation when ``Delta`` or ``F`` is tiny)
    and the log-exp form when ``tanh(Delta/4) * tanh(F/4) >= 0.5`` (avoiding loss of
    precision as the argument approaches 1).
    """
    d, f = _validate_delta_affinity(delta, affinity)
    xy = math.tanh(0.25 * d) * math.tanh(0.25 * f)
    if xy < 0.5:
        return 4.0 * math.atanh(xy)
    num = math.log1p(math.exp(-0.5 * (d + f)))
    den = math.log(math.exp(-0.5 * f) + math.exp(-0.5 * d))
    return 2.0 * (num - den)


def linear_ogh_log_odds_ceiling(delta: float, affinity: float) -> float:
    """Integrated Owen–Gingrich–Horowitz linear ceiling ``Delta * tanh(F / 4)``."""
    d, f = _validate_delta_affinity(delta, affinity)
    return d * math.tanh(0.25 * f)


def nonlinear_occupancy_shift_ceiling(delta: float, affinity: float) -> float:
    """Exact two-tanh occupancy-shift ceiling ``tanh(Delta / 4) * tanh(F / 4)``."""
    d, f = _validate_delta_affinity(delta, affinity)
    return math.tanh(0.25 * d) * math.tanh(0.25 * f)


def multi_edge_ceilings(
    deltas: Sequence[float],
    affinities: Sequence[float],
) -> tuple[float, float]:
    """Sequential composition ceilings ``(odds_ratio_ceiling, occupancy_shift_ceiling)``."""
    if len(deltas) != len(affinities):
        raise ValueError("deltas and affinities must have the same length")
    total_half_log_odds = 0.0
    for d, f in zip(deltas, affinities):
        total_half_log_odds += 0.5 * nonlinear_log_odds_ceiling(d, f)
    odds_ceiling = math.exp(2.0 * total_half_log_odds)
    shift_ceiling = math.tanh(0.5 * total_half_log_odds)
    return odds_ceiling, shift_ceiling


def min_cycle_affinity_for_odds_ratio(delta: float, required_odds_ratio: float) -> float:
    """Exact minimum thermodynamic cycle affinity ``F_min`` for a required odds ratio ``R_req``.

    Given a single-edge barrier perturbation of magnitude ``Delta = |ln c| > 0`` (so ``u = e^{Delta/2}``),
    achieving an odds ratio ``R_req > 1`` is kinetically impossible whenever ``R_req >= e^{Delta}``
    (raises ``ValueError``), and otherwise requires cycle affinity at least:
    ``F_min = 2 ln((u * sqrt(R_req) - 1) / (u - sqrt(R_req)))``.
    """
    d = float(delta)
    r_req = float(required_odds_ratio)
    if d <= 0:
        raise ValueError(f"delta must be > 0, got {d}")
    if r_req < 1.0:
        raise ValueError(f"required_odds_ratio must be >= 1, got {r_req}")
    if r_req == 1.0:
        return 0.0
    s_req = math.sqrt(r_req)
    u = math.exp(0.5 * d)
    if s_req >= u:
        raise ValueError(
            f"kinetically impossible: sqrt(R_req)={s_req:.6g} >= exp(Delta/2)={u:.6g} "
            "(no finite cycle affinity suffices)"
        )
    return 2.0 * math.log((u * s_req - 1.0) / (u - s_req))


# ---------------------------------------------------------------------------
# First-principles continuous-time Markov N-ring (exact Fraction arithmetic)
# ---------------------------------------------------------------------------


def ring_pos(n_states: int, m: int, v: int) -> int:
    """Position of vertex ``v`` along the N-ring opened by deleting edge ``m``."""
    if n_states < 2:
        raise ValueError(f"ring requires at least 2 states, got {n_states}")
    if not (0 <= m < n_states and 0 <= v < n_states):
        raise ValueError(f"indices m={m}, v={v} out of range for N={n_states}")
    if m < v:
        return v - m - 1
    return v + (n_states - 1) - m


def ring_tree_weight(
    kf: Sequence[Fraction | int | float | str],
    kb: Sequence[Fraction | int | float | str],
    m: int,
    i: int,
) -> Fraction:
    """Exact spanning-tree weight ``w(T_m -> i)`` on the continuous-time Markov N-ring."""
    n_states = len(kf)
    if n_states < 2 or len(kb) != n_states:
        raise ValueError("kf and kb must have equal length >= 2")
    fkf = [_to_positive_fraction("kf", v) for v in kf]
    fkb = [_to_positive_fraction("kb", v) for v in kb]
    pos_i = ring_pos(n_states, m, i)
    prod = Fraction(1)
    for r in range(n_states):
        if r == m:
            continue
        prod *= fkf[r] if ring_pos(n_states, m, r) < pos_i else fkb[r]
    return prod


def ring_steady_weights(
    kf: Sequence[Fraction | int | float | str],
    kb: Sequence[Fraction | int | float | str],
) -> list[Fraction]:
    """Exact unnormalized Kirchhoff steady-state weights ``rho(i) = sum_m w(T_m -> i)``."""
    n_states = len(kf)
    if n_states < 2 or len(kb) != n_states:
        raise ValueError("kf and kb must have equal length >= 2")
    fkf = [_to_positive_fraction("kf", v) for v in kf]
    fkb = [_to_positive_fraction("kb", v) for v in kb]
    return [
        sum((ring_tree_weight(fkf, fkb, m, i) for m in range(n_states)), Fraction(0))
        for i in range(n_states)
    ]


def ring_steady_distribution(
    kf: Sequence[Fraction | int | float | str],
    kb: Sequence[Fraction | int | float | str],
) -> list[Fraction]:
    """Exact normalized steady-state probability distribution on the N-ring."""
    weights = ring_steady_weights(kf, kb)
    total = sum(weights, Fraction(0))
    return [w / total for w in weights]


def ring_master_equation_residuals(
    kf: Sequence[Fraction | int | float | str],
    kb: Sequence[Fraction | int | float | str],
) -> list[Fraction]:
    """Exact master-equation residuals ``J_{i-1} - J_i`` (identically 0 at steady state)."""
    n_states = len(kf)
    fkf = [_to_positive_fraction("kf", v) for v in kf]
    fkb = [_to_positive_fraction("kb", v) for v in kb]
    rho = ring_steady_weights(fkf, fkb)
    fluxes = [rho[r] * fkf[r] - rho[(r + 1) % n_states] * fkb[r] for r in range(n_states)]
    return [fluxes[(i - 1) % n_states] - fluxes[i] for i in range(n_states)]


def ring_edge_partition(
    kf: Sequence[Fraction | int | float | str],
    kb: Sequence[Fraction | int | float | str],
    subset: Collection[int],
    edge: int = 0,
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Exact Kirchhoff edge-partition ``(a0, b0, a1, b1)`` for subset ``A`` w.r.t. ``edge``."""
    n_states = len(kf)
    if n_states < 2 or len(kb) != n_states:
        raise ValueError("kf and kb must have equal length >= 2")
    if not (0 <= edge < n_states):
        raise ValueError(f"edge {edge} out of range for N={n_states}")
    sub = set(subset)
    if not sub or len(sub) == n_states or any(not (0 <= v < n_states) for v in sub):
        raise ValueError("subset must be a proper non-empty subset of {0, ..., N-1}")
    fkf = [_to_positive_fraction("kf", v) for v in kf]
    fkb = [_to_positive_fraction("kb", v) for v in kb]
    comp = [i for i in range(n_states) if i not in sub]
    a0 = sum((ring_tree_weight(fkf, fkb, edge, i) for i in sub), Fraction(0))
    b0 = sum((ring_tree_weight(fkf, fkb, edge, j) for j in comp), Fraction(0))
    a1 = sum(
        (ring_tree_weight(fkf, fkb, m, i) for i in sub for m in range(n_states) if m != edge),
        Fraction(0),
    )
    b1 = sum(
        (ring_tree_weight(fkf, fkb, m, j) for j in comp for m in range(n_states) if m != edge),
        Fraction(0),
    )
    return a0, b0, a1, b1


def ring_cycle_affinity(
    kf: Sequence[Fraction | int | float | str],
    kb: Sequence[Fraction | int | float | str],
) -> tuple[Fraction, float]:
    """Return ``(prod_kf / prod_kb, ln(prod_kf / prod_kb))`` for the N-ring."""
    n_states = len(kf)
    if n_states < 2 or len(kb) != n_states:
        raise ValueError("kf and kb must have equal length >= 2")
    pf = Fraction(1)
    pb = Fraction(1)
    for f_raw, b_raw in zip(kf, kb):
        pf *= _to_positive_fraction("kf", f_raw)
        pb *= _to_positive_fraction("kb", b_raw)
    ratio = pf / pb
    return ratio, math.log(float(ratio))
