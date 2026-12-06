"""Finite-state oracles for Landauer-type and Sagawa-Ueda-type work accounting, with Carnot and
Curzon-Ahlborn helpers.

The work of each protocol is computed from the protocol itself (energies, partition functions,
free energies) with ``mpmath.iv`` interval arithmetic, independently of the closed-form bounds
proved in ``formal/Formal/Physics/InfoThermo.lean``.  Probabilities and Hamiltonians are exact
``Fraction`` inputs.  Nothing here proves a universal Landauer or Sagawa-Ueda theorem: the
protocols are the explicit quench-relax(-return) protocols described in the results file.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence

from mpmath import iv

Num = Fraction | int


def to_iv(x: Num | float):
    """Return an interval containing the exact value of ``x``."""
    if isinstance(x, Fraction):
        return iv.mpf(x.numerator) / iv.mpf(x.denominator)
    return iv.mpf(x)  # ints, floats, and existing intervals


def _check_dist(p: Sequence[Fraction], name: str = "p", positive: bool = False) -> None:
    if not p:
        raise ValueError(f"{name} must be nonempty")
    if any(x < 0 for x in p) or (positive and any(x <= 0 for x in p)):
        raise ValueError(f"{name} must be {'positive' if positive else 'nonnegative'}")
    if sum(p) != 1:
        raise ValueError(f"{name} must sum to exactly 1")


def _check_kt(kt: Num) -> None:
    if kt <= 0:
        raise ValueError("kT must be positive")


def landauer_heat_floor(kb: float, temp: float, bits: int) -> float:
    """Return n * kB * T * ln 2 (float, sanity helper; positivity of the textbook floor).

    This is the textbook heat floor for erasing ``bits`` bits; it is arithmetic, not a proof of
    Landauer's principle.  See ``landauer_protocol_work`` for a computed protocol work.
    """
    if kb <= 0.0 or temp <= 0.0 or bits < 1:
        raise ValueError("require kb > 0, temp > 0, and bits >= 1")
    return float(bits) * kb * temp * math.log(2.0)


def carnot_and_curzon_ahlborn(
    temp_cold: float, temp_hot: float, conductance_k: float = 1.0
) -> tuple[float, float, float]:
    """Return (eta_carnot, eta_curzon_ahlborn, max_reduced_power) as floats (sanity helper)."""
    if temp_cold <= 0.0 or temp_hot <= temp_cold or conductance_k <= 0.0:
        raise ValueError("require 0 < temp_cold < temp_hot and conductance_k > 0")
    eta_c = 1.0 - temp_cold / temp_hot
    eta_ca = 1.0 - math.sqrt(temp_cold / temp_hot)
    p_max = 0.5 * conductance_k * ((math.sqrt(temp_hot) - math.sqrt(temp_cold)) ** 2)
    return eta_c, eta_ca, p_max


def clausius_efficiency(
    tc: Fraction, th: Fraction, qh: Fraction, qc: Fraction
) -> tuple[Fraction, Fraction, bool]:
    """Exact (efficiency, Carnot efficiency, Clausius equality) for heats ``qh > 0`` in, ``qc`` out.

    Requires the Clausius inequality ``qh/th <= qc/tc`` (raises otherwise).  Then
    ``efficiency <= carnot`` with equality iff ``qh/th == qc/tc``.
    """
    if not (0 < tc < th) or qh <= 0:
        raise ValueError("require 0 < tc < th and qh > 0")
    if qh / th > qc / tc:
        raise ValueError("Clausius inequality qh/th <= qc/tc violated")
    return (qh - qc) / qh, 1 - tc / th, qh / th == qc / tc


def reduced_power(tc: Fraction, th: Fraction, k: Fraction, x: Fraction) -> Fraction:
    """Reduced Curzon-Ahlborn power ``(k/2) ((th + tc) - (th x + tc/x))`` (exact)."""
    if not (0 < tc < th) or k <= 0 or x <= 0:
        raise ValueError("require 0 < tc < th, k > 0, x > 0")
    return k / 2 * ((th + tc) - (th * x + tc / x))


def exact_sqrt_ratio(tc: Fraction, th: Fraction) -> Fraction:
    """Return ``sqrt(tc/th)`` as a ``Fraction``; raises if the ratio is not a rational square."""
    if not (0 < tc < th):
        raise ValueError("require 0 < tc < th")
    r = tc / th
    n, d = math.isqrt(r.numerator), math.isqrt(r.denominator)
    if n * n != r.numerator or d * d != r.denominator:
        raise ValueError("tc/th is not a square of a rational")
    return Fraction(n, d)


# ----------------------------------------------------------------------------------------------
# Finite-state Gibbs accounting (interval arithmetic)
# ----------------------------------------------------------------------------------------------


def gibbs_iv(h: Sequence[Fraction], kt: Fraction):
    """Gibbs distribution ``exp(-h/kt)/Z`` as intervals; returns (probabilities, Z)."""
    _check_kt(kt)
    if not h:
        raise ValueError("h must be nonempty")
    w = [iv.exp(-to_iv(e) / to_iv(kt)) for e in h]
    z = sum(w[1:], w[0])
    return [x / z for x in w], z


def eq_free_energy_iv(h: Sequence[Fraction], kt: Fraction):
    """Equilibrium free energy ``-kt log Z``."""
    _, z = gibbs_iv(h, kt)
    return -to_iv(kt) * iv.log(z)


def entropy_iv(p: Sequence[Fraction]):
    """Shannon entropy in nats with ``0 log 0 = 0``."""
    _check_dist(p)
    acc = iv.mpf(0)
    for x in p:
        if x != 0:
            acc -= to_iv(x) * iv.log(to_iv(x))
    return acc


def neq_free_energy_iv(h: Sequence[Fraction], kt: Fraction, p: Sequence[Fraction]):
    """Nonequilibrium free energy ``<h>_p - kt S(p)``."""
    _check_dist(p)
    if len(h) != len(p):
        raise ValueError("h and p must have equal length")
    mean_e = sum((to_iv(a) * to_iv(b) for a, b in zip(p, h)), iv.mpf(0))
    return mean_e - to_iv(kt) * entropy_iv(p)


def kl_iv(p: Sequence[Fraction], q):
    """``KL(p || q)`` for exact ``p`` and interval-valued or exact positive ``q``."""
    _check_dist(p)
    if len(p) != len(q):
        raise ValueError("p and q must have equal length")
    acc = iv.mpf(0)
    for a, b in zip(p, q):
        if a != 0:
            bq = to_iv(b) if isinstance(b, (Fraction, int)) else b
            acc += to_iv(a) * (iv.log(to_iv(a)) - iv.log(bq))
    return acc


def landauer_protocol_work(
    kt: Fraction, h: Sequence[Fraction], p: Sequence[Fraction], p_target: Sequence[Fraction]
):
    """Mean work of the quench -> relax -> quench-back protocol, computed phase by phase.

    1. quench ``h -> h' = -kt log p_target`` on the state ``p`` (work ``<h' - h>_p``);
    2. relax at ``h'`` to its Gibbs state (no work; returned for inspection);
    3. quench ``h' -> h`` on the relaxed state.
    Returns ``(work, relaxed_state)``; ``p_target`` must be strictly positive.
    """
    _check_kt(kt)
    _check_dist(p)
    _check_dist(p_target, "p_target", positive=True)
    if not (len(h) == len(p) == len(p_target)):
        raise ValueError("h, p, p_target must have equal length")
    ktv = to_iv(kt)
    h_prime = [-ktv * iv.log(to_iv(q)) for q in p_target]
    w1 = sum((to_iv(a) * (hp - to_iv(e)) for a, hp, e in zip(p, h_prime, h)), iv.mpf(0))
    relaxed_w = [iv.exp(-hp / ktv) for hp in h_prime]
    z = sum(relaxed_w[1:], relaxed_w[0])
    relaxed = [x / z for x in relaxed_w]
    w2 = sum((r * (to_iv(e) - hp) for r, hp, e in zip(relaxed, h_prime, h)), iv.mpf(0))
    return w1 + w2, relaxed


def landauer_bit_closed_form(kt: Fraction, eps: Fraction):
    """(closed-form protocol work, entropy-difference bound) for uniform bit -> (1-eps, eps), h=0.

    Work ``kt (eps - 1/2) (ln eps - ln(1-eps))``; bound ``kt (ln 2 - h(eps))``.
    """
    _check_kt(kt)
    if not (0 < eps < 1):
        raise ValueError("require 0 < eps < 1")
    e, ktv = to_iv(eps), to_iv(kt)
    work = ktv * (e - iv.mpf(1) / 2) * (iv.log(e) - iv.log(1 - e))
    bound = ktv * (iv.log(iv.mpf(2)) + e * iv.log(e) + (1 - e) * iv.log(1 - e))
    return work, bound


def marginals(joint: Sequence[Sequence[Fraction]]) -> tuple[list[Fraction], list[Fraction]]:
    """Return (P_X, P_Y) of a rectangular joint law ``joint[x][y]`` (exact)."""
    if not joint or not joint[0] or any(len(r) != len(joint[0]) for r in joint):
        raise ValueError("joint must be a nonempty rectangular array")
    if any(v < 0 for r in joint for v in r) or sum(sum(r) for r in joint) != 1:
        raise ValueError("joint must be a probability array summing to exactly 1")
    px = [sum(r) for r in joint]
    py = [sum(joint[x][y] for x in range(len(joint))) for y in range(len(joint[0]))]
    return px, py


def mutual_information_iv(joint: Sequence[Sequence[Fraction]]):
    """Mutual information in nats."""
    px, py = marginals(joint)
    acc = iv.mpf(0)
    for x, row in enumerate(joint):
        for y, v in enumerate(row):
            if v != 0:
                acc += to_iv(v) * iv.log(to_iv(v) / (to_iv(px[x]) * to_iv(py[y])))
    return acc


def feedback_mean_work(
    kt: Fraction,
    h0: Sequence[Fraction],
    hy: Sequence[Sequence[Fraction]],
    joint: Sequence[Sequence[Fraction]],
):
    """Mean extracted work of the quench -> relax -> quasi-static-return feedback protocol.

    For microstate ``x`` and outcome ``y``: quench ``h0 -> hy[y]`` (extracted ``h0[x] - hy[y][x]``),
    relax (no work), return quasi-statically (extracted ``F(hy[y]) - F(h0)``).
    ``joint[x][y]`` is the law of (microstate, outcome).
    """
    _check_kt(kt)
    px, py = marginals(joint)
    if len(h0) != len(px) or len(hy) != len(py) or any(len(r) != len(h0) for r in hy):
        raise ValueError("shape mismatch among h0, hy, joint")
    f0 = eq_free_energy_iv(h0, kt)
    acc = iv.mpf(0)
    for y in range(len(py)):
        fy = eq_free_energy_iv(hy[y], kt)
        for x in range(len(px)):
            if joint[x][y] != 0:
                w = to_iv(h0[x]) - to_iv(hy[y][x]) + (fy - f0)
                acc += to_iv(joint[x][y]) * w
    return acc


def feedback_work_bound(kt: Fraction, h0: Sequence[Fraction], joint: Sequence[Sequence[Fraction]]):
    """``kt (I(X;Y) + KL(P_X || pi_h0))``, the upper bound on the mean extracted work."""
    _check_kt(kt)
    px, _ = marginals(joint)
    pi0, _ = gibbs_iv(h0, kt)
    return to_iv(kt) * (mutual_information_iv(joint) + kl_iv(px, pi0))
