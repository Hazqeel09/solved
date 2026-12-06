"""Ranking envelopes implied by total variation overlap between two distributions.

Companion to ``results/separability-ceiling/PROOF.md`` and the Lean 4 / Mathlib
formalization in ``formal/Formal/Stats/RankingEnvelopes.lean``.

Covers four ranking and early-enrichment metrics parameterized by total variation
distance ``delta = TV(P, Q) in [0, 1]`` and positive prevalence ``pi in (0, 1)``:
1. ROC-AUC (``1/2 + delta - delta^2/2`` upper bound; ``(1 + delta)/2`` lower bound for convex curves).
2. PR-AUC / AUPRC (upper bound ``Phi_max(pi, delta)`` for all feasible curves; lower bound ``pi/(1-(1-pi)delta)`` for convex curves through ``(r0, r0 - delta)``).
3. Top-``chi`` Enrichment Factor (ceiling ``min(1/chi, 1/pi, 1 + (1-pi)delta/chi)``).
4. Population ``BEDROC(alpha)`` (ceiling converging to ``1/2 + delta - delta^2/2`` as ``alpha -> 0+``).

The bounds are bounds for curves satisfying the TV-feasibility constraints (see PROOF.md); the
exact helpers at the end build the actual ROC and recall curves of a score on finite
distributions and are used as an independent oracle. Float helpers are non-certificate.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction

from mpmath import iv


def _check_unit(
    value: float, name: str, *, strict_low: bool = False, strict_high: bool = False
) -> float:
    x = float(value)
    lo_ok = x > 0.0 if strict_low else x >= 0.0
    hi_ok = x < 1.0 if strict_high else x <= 1.0
    if not (lo_ok and hi_ok):
        bounds = f"{'(' if strict_low else '['}0, 1{')' if strict_high else ']'}"
        raise ValueError(f"{name} must lie in {bounds}, got {value}")
    return x


def tv_auc_ceiling(delta: float) -> float:
    """Upper bound ``1/2 + delta - delta^2/2`` on ROC-AUC given ``TV(P, Q) = delta``."""
    d = _check_unit(delta, "delta")
    return 0.5 + d - d * d / 2.0


def tv_auc_ceiling_exact(delta: Fraction) -> Fraction:
    """Exact rational ROC-AUC ceiling ``1/2 + delta - delta^2/2``."""
    if not (Fraction(0) <= delta <= Fraction(1)):
        raise ValueError(f"delta must lie in [0, 1], got {delta}")
    return Fraction(1, 2) + delta - delta * delta / 2


def tv_auc_lower(delta: float) -> float:
    """Lower bound ``(1 + delta)/2`` on optimal (convex-ROC) AUC given ``TV(P, Q) = delta``."""
    return (1.0 + _check_unit(delta, "delta")) / 2.0


def naive_ceiling(delta: float) -> float:
    """Alias for ``(1 + delta)/2``: the Bayes *accuracy* ceiling and *lower* bound on optimal AUC."""
    return tv_auc_lower(delta)


def construction_auc(delta: float) -> float:
    """ROC-AUC of the 3-point extremal construction ``P=(0,1-d,d), Q=(d,1-d,0)``."""
    d = _check_unit(delta, "delta")
    # Exact decomposition: P(a)*Q(b) + P(a)*Q(u) + P(u)*Q(b) + 1/2 * P(u)*Q(u)
    return d * d + 2.0 * d * (1.0 - d) + 0.5 * (1.0 - d) ** 2


def pr_auc_lower(pi: float, delta: float) -> float:
    """Lower bound ``pi / (1 - (1 - pi) * delta)`` on PR-AUC of convex curves through ``(r0, r0 - delta)`` (float)."""
    p = _check_unit(pi, "pi", strict_low=True, strict_high=True)
    d = _check_unit(delta, "delta")
    return p / (1.0 - (1.0 - p) * d)


def pr_auc_lower_exact(pi: Fraction, delta: Fraction) -> Fraction:
    """Rational lower bound on PR-AUC of convex curves through (r0, r0 - delta)."""
    if not (Fraction(0) < pi < Fraction(1)):
        raise ValueError("pi must lie in (0, 1)")
    if not (Fraction(0) <= delta <= Fraction(1)):
        raise ValueError("delta must lie in [0, 1]")
    return pi / (Fraction(1) - (Fraction(1) - pi) * delta)


def pr_auc_upper(pi: float, delta: float) -> float:
    """Upper bound ``Phi_max(pi, delta)`` on PR-AUC over all scorers with ``TV <= delta``."""
    p = _check_unit(pi, "pi", strict_low=True, strict_high=True)
    d = _check_unit(delta, "delta")
    if d == 0.0:
        return p
    if d == 1.0:
        return 1.0
    return d + p * (1.0 - d) + p * (1.0 - p) * d * math.log((1.0 - (1.0 - p) * d) / (p * d))


def enrichment_factor_ceiling(pi: float, delta: float, chi: float) -> float:
    """Upper bound ``min(1/chi, 1/pi, 1 + (1-pi)*delta/chi)`` on Top-``chi`` EF."""
    p = _check_unit(pi, "pi", strict_low=True, strict_high=True)
    d = _check_unit(delta, "delta")
    c = _check_unit(chi, "chi", strict_low=True, strict_high=False)
    return min(1.0 / c, 1.0 / p, 1.0 + (1.0 - p) * d / c)


def enrichment_factor_ceiling_exact(pi: Fraction, delta: Fraction, chi: Fraction) -> Fraction:
    """Exact rational Top-``chi`` Enrichment Factor ceiling."""
    if not (Fraction(0) < pi < Fraction(1)):
        raise ValueError("pi must lie in (0, 1)")
    if not (Fraction(0) <= delta <= Fraction(1)):
        raise ValueError("delta must lie in [0, 1]")
    if not (Fraction(0) < chi <= Fraction(1)):
        raise ValueError("chi must lie in (0, 1]")
    return min(Fraction(1) / chi, Fraction(1) / pi, Fraction(1) + (Fraction(1) - pi) * delta / chi)


def bedroc_ceiling(alpha: float, pi: float, delta: float) -> float:
    """Population ``BEDROC(alpha)`` ceiling given ``(pi, delta)``."""
    a = float(alpha)
    if a <= 0.0:
        raise ValueError(f"alpha must be positive, got {alpha}")
    p = _check_unit(pi, "pi", strict_low=True, strict_high=True)
    d = _check_unit(delta, "delta")
    i_max = (1.0 - math.exp(-a * p * d)) / (a * p) + (
        math.exp(-a * p * d) - math.exp(-a * (1.0 - (1.0 - p) * d))
    ) / a
    i_perf = (1.0 - math.exp(-a * p)) / (a * p)
    i_min = (math.exp(-a * (1.0 - p)) - math.exp(-a)) / (a * p)
    return (i_max - i_min) / (i_perf - i_min)


def discrete_tv(p: Sequence[Fraction], q: Sequence[Fraction]) -> Fraction:
    """Exact rational total variation distance ``(1/2) sum_i |p_i - q_i|``."""
    if len(p) != len(q) or not p:
        raise ValueError("p and q must have the same non-zero length")
    if any(x < 0 for x in p) or any(y < 0 for y in q):
        raise ValueError("probabilities must be non-negative")
    if sum(p) != Fraction(1) or sum(q) != Fraction(1):
        raise ValueError("distributions must sum to 1")
    return sum(abs(x - y) for x, y in zip(p, q, strict=True)) / 2


def discrete_auc(
    p: Sequence[Fraction], q: Sequence[Fraction], scores: Sequence[Fraction]
) -> Fraction:
    """Exact rational tie-averaged Mann-Whitney ROC-AUC for finite PMFs ``p, q`` and ``scores``."""
    if not (len(p) == len(q) == len(scores)) or not p:
        raise ValueError("p, q, and scores must have the same non-zero length")
    total = Fraction(0)
    for px, sx in zip(p, scores, strict=True):
        for qy, sy in zip(q, scores, strict=True):
            if sx > sy:
                total += px * qy
            elif sx == sy:
                total += px * qy / 2
    return total


# ---------------------------------------------------------------------------
# Exact curves of a score on finite distributions (independent oracle)
# ---------------------------------------------------------------------------


def _iv(x: Fraction):
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)


def roc_vertices(
    p: Sequence[Fraction], q: Sequence[Fraction], scores: Sequence[Fraction]
) -> list[tuple[Fraction, Fraction]]:
    """Exact ROC polyline ``[(fpr, tpr), ...]`` of ``scores`` (higher score = predicted positive).

    Points are the cumulative masses of the score groups in decreasing score order, starting at
    ``(0, 0)`` and ending at ``(1, 1)``; tied atoms are one group, so the straight segment
    between consecutive vertices is the interpolation obtained by random tie-breaking.
    """
    if not (len(p) == len(q) == len(scores)) or not p:
        raise ValueError("p, q, scores must have the same non-zero length")
    if any(x < 0 for x in p) or any(y < 0 for y in q) or sum(p) != 1 or sum(q) != 1:
        raise ValueError("p and q must be probability vectors")
    groups: dict[Fraction, tuple[Fraction, Fraction]] = {}
    for px, qy, s in zip(p, q, scores, strict=True):
        a, b = groups.get(s, (Fraction(0), Fraction(0)))
        groups[s] = (a + px, b + qy)
    verts = [(Fraction(0), Fraction(0))]
    t = r = Fraction(0)
    for s in sorted(groups, reverse=True):
        r += groups[s][0]
        t += groups[s][1]
        verts.append((t, r))
    return verts


def roc_area_from_vertices(verts: Sequence[tuple[Fraction, Fraction]]) -> Fraction:
    """Exact ``int_0^1 (1 - t(r)) dr`` of the polyline, with ``t(r)`` its minimal FPR at recall ``r``."""
    total = Fraction(0)
    for (t0, r0), (t1, r1) in zip(verts, verts[1:]):
        if r1 > r0:
            total += (r1 - r0) * (1 - (t0 + t1) / 2)
    return total


def pr_auc_from_vertices(pi: Fraction, verts: Sequence[tuple[Fraction, Fraction]]):
    """``mpmath.iv`` enclosure of ``int_0^1 pi r / (pi r + (1-pi) t(r)) dr`` for the polyline."""
    if not Fraction(0) < pi < Fraction(1):
        raise ValueError("pi must lie in (0, 1)")
    total = iv.mpf(0)
    for (t0, r0), (t1, r1) in zip(verts, verts[1:]):
        if r1 <= r0:
            continue
        s = (t1 - t0) / (r1 - r0)
        a = pi + (1 - pi) * s
        b = (1 - pi) * (t0 - s * r0)
        if b == 0:
            total += _iv(pi / a * (r1 - r0))
            continue
        ia, ib = _iv(a), _iv(b)
        # int pi r/(a r + b) dr = pi (r/a - b/a^2 ln(a r + b))
        upper = _iv(r1) / ia - ib / (ia * ia) * iv.log(ia * _iv(r1) + ib)
        lower = _iv(r0) / ia - ib / (ia * ia) * iv.log(ia * _iv(r0) + ib)
        total += _iv(pi) * (upper - lower)
    return total


def fraction_recall_vertices(
    pi: Fraction, verts: Sequence[tuple[Fraction, Fraction]]
) -> list[tuple[Fraction, Fraction]]:
    """Map ROC vertices to ``(chi, r)`` with ``chi = pi r + (1 - pi) t`` (recall vs ranked fraction)."""
    return [(pi * r + (1 - pi) * t, r) for t, r in verts]


def boltzmann_recall_iv(alpha: Fraction, curve: Sequence[tuple[Fraction, Fraction]]):
    """``mpmath.iv`` enclosure of ``e^{-alpha} + alpha int_0^1 e^{-alpha x} R(x) dx``.

    ``R`` is the piecewise-linear interpolation of the vertices ``(x, R)`` (non-decreasing in
    ``x``, from ``(0, 0)`` to ``(1, 1)``).
    """
    if alpha <= 0:
        raise ValueError("alpha must be positive")
    al = _iv(alpha)
    total = iv.mpf(0)
    for (x0, y0), (x1, y1) in zip(curve, curve[1:]):
        if x1 <= x0:
            continue
        m = (y1 - y0) / (x1 - x0)
        c0 = y0 - m * x0  # R(x) = c0 + m x on the segment

        # int e^{-al x}(c0 + m x) dx = -e^{-al x} (c0/al + m (x/al + 1/al^2))
        def prim(x: Fraction):
            return -iv.exp(-al * _iv(x)) * (_iv(c0) / al + _iv(m) * (_iv(x) / al + 1 / (al * al)))

        total += prim(x1) - prim(x0)
    return iv.exp(-al) + al * total


def bedroc_from_curve_iv(alpha: Fraction, pi: Fraction, curve: Sequence[tuple[Fraction, Fraction]]):
    """Population BEDROC of a piecewise-linear recall curve, with the normalisers computed as the
    Boltzmann recall of the perfect and worst curves (not from the closed forms)."""
    perfect = [(Fraction(0), Fraction(0)), (pi, Fraction(1)), (Fraction(1), Fraction(1))]
    worst = [(Fraction(0), Fraction(0)), (1 - pi, Fraction(0)), (Fraction(1), Fraction(1))]
    i_perf = boltzmann_recall_iv(alpha, perfect)
    i_min = boltzmann_recall_iv(alpha, worst)
    return (boltzmann_recall_iv(alpha, curve) - i_min) / (i_perf - i_min)


def bedroc_normalisers_closed_form_iv(alpha: Fraction, pi: Fraction):
    """Closed forms ``(I_perf, I_min)`` as in PROOF.md, as ``mpmath.iv`` enclosures."""
    al, p = _iv(alpha), _iv(pi)
    i_perf = (1 - iv.exp(-al * p)) / (al * p)
    i_min = (iv.exp(-al * (1 - p)) - iv.exp(-al)) / (al * p)
    return i_perf, i_min


def tv_ceiling_iv(delta: Fraction):
    """Interval enclosure helper for exact ceilings: ``1/2 + delta - delta^2/2``."""
    return _iv(tv_auc_ceiling_exact(delta))


def pr_auc_upper_iv(pi: Fraction, delta: Fraction):
    """``mpmath.iv`` enclosure of ``Phi_max(pi, delta)`` for ``delta in (0, 1]``."""
    if not Fraction(0) < pi < Fraction(1) or not Fraction(0) < delta <= Fraction(1):
        raise ValueError("need pi in (0, 1) and delta in (0, 1]")
    p, d = _iv(pi), _iv(delta)
    return d + p * (1 - d) + p * (1 - p) * d * iv.log((1 - (1 - p) * d) / (p * d))


def bedroc_ceiling_iv(alpha: Fraction, pi: Fraction, delta: Fraction):
    """``mpmath.iv`` enclosure of the BEDROC ceiling ``(I_max - I_min)/(I_perf - I_min)``."""
    al, p, d = _iv(alpha), _iv(pi), _iv(delta)
    i_max = (1 - iv.exp(-al * p * d)) / (al * p) + (
        iv.exp(-al * p * d) - iv.exp(-al * (1 - (1 - p) * d))
    ) / al
    i_perf, i_min = bedroc_normalisers_closed_form_iv(alpha, pi)
    return (i_max - i_min) / (i_perf - i_min)
