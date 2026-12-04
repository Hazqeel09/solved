"""Certificate data for the Lean theorems on maximal energy of ICG(2^a p^b, S).

The Lean checker ``Solved.ICG.certifyP`` (formal/Formal/ICG/EvenPacked.lean) needs, for each
order 2^a p^b, the energy polynomial E(p), the maximising masks, an order in which to decide
the cells, a packed field width and the number of coefficients per polynomial. Its soundness
does not depend on any of these choices: a wrong value makes the kernel reject the
certificate. This module computes them from checks/expected/icg-families.json and writes
formal/Formal/ICG/EvenFamilies.lean.

Polynomials are coefficient lists, lowest degree first, with the same list operations as
formal/Formal/Cert/UPoly.lean and formal/Formal/ICG/LocalPoly.lean, so lengths agree with the
kernel's lists.
"""

import json
from pathlib import Path

# --- integer polynomials as in Formal/Cert/UPoly.lean -------------------------------------


def padd(p, q):
    """UPoly.add: coefficientwise sum, the shorter list padded with zeros."""
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def pscale(c, p):
    return [c * x for x in p]


def pmul(p, q):
    """UPoly.mul: mul [] q = [], mul (a :: p) q = add (scale a q) (0 :: mul p q)."""
    if not p:
        return []
    return padd(pscale(p[0], q), [0] + pmul(p[1:], q))


def peval(p, x):
    out = 0
    for c in reversed(p):
        out = c + x * out
    return out


def shift1(p):
    """UPoly.shift1: eval (shift1 p) x = eval p (x + 1)."""
    if not p:
        return []
    s = shift1(p[1:])
    return padd([p[0]], padd(s, [0] + s))


def shift(k, p):
    for _ in range(k):
        p = shift1(p)
    return p


def neg(p):
    return [-c for c in p]


def nonneg(p):
    return all(c >= 0 for c in p)


def nonpos(p):
    return all(c <= 0 for c in p)


# --- local Ramanujan factors as in Formal/ICG/LocalPoly.lean ---------------------------------


def _mono(k, p):
    return [0] * k + p


def phi_p(e):
    return [1] if e == 0 else _mono(e - 1, [-1, 1])


def ram_p(k, u):
    if k == 0:
        return [1]
    if k <= u:
        return phi_p(k)
    if k == u + 1:
        return _mono(u, [-1])
    return []


def tent_p(m, u, j):
    return pmul(phi_p(max(m - u, 0)), ram_p(max(m - j, 0), u))


def cell_p(a, b, k, e):
    """cellP: contribution of cell k = i(b+1)+l to entry e = u(b+1)+v, a polynomial in p."""
    B = b + 1
    return pscale(peval(tent_p(a, e // B, k // B), 2), tent_p(b, e % B, k % B))


def cell_table(a, b, p0, k):
    """cellTable: the contributions of cell k to every entry, in x = p - p0."""
    return [shift(p0, cell_p(a, b, k, e)) for e in range((a + 1) * (b + 1))]


def multi_energy(primes, exponents, divisors):
    """The right side of `Solved.ICG.Multi.energy_icgAdj_multi` at concrete primes.

    sum over classes u of |sum over cells c with prod r^c in S of prod_i Tent(r_i, a_i, u_i, c_i)|,
    both over the exponent box; `Tent` is `tent_p` evaluated at the prime.
    """
    from itertools import product as cartesian

    box = list(cartesian(*(range(a + 1) for a in exponents)))
    chosen = []
    for c in box:
        value = 1
        for r, e in zip(primes, c):
            value *= r**e
        if value in divisors:
            chosen.append(c)
    total = 0
    for u in box:
        entry = 0
        for c in chosen:
            term = 1
            for r, a, ui, ci in zip(primes, exponents, u, c):
                term *= peval(tent_p(a, ui, ci), r)
            entry += term
        total += abs(entry)
    return total


def model_energy(a, b, p, mask):
    """sum_e |sum_{k in mask} cellP k e (p)|: the energy of ICG(2^a p^b, S) for S's mask."""
    m = (a + 1) * (b + 1)
    return sum(
        abs(sum(peval(cell_p(a, b, k, e), p) for k, bit in enumerate(mask) if bit))
        for e in range(m)
    )


# --- certificate data -----------------------------------------------------------------------


def masks_of(maximisers, b, cells):
    """Masks of length `cells` from lists of exponent pairs (i, j) for the divisors 2^i p^j."""
    out = []
    for divisor_set in maximisers:
        mask = [False] * cells
        for i, j in divisor_set:
            mask[i * (b + 1) + j] = True
        out.append(mask)
    return out


def energy_polynomial(a, b, p0, mask):
    """E(p) for a maximiser whose shifted entries have certified signs."""
    m = (a + 1) * (b + 1)
    entries = [[] for _ in range(m)]
    for k, bit in enumerate(mask):
        if bit:
            entries = [padd(f, cell_p(a, b, k, e)) for e, f in enumerate(entries)]
    total = []
    for f in entries:
        shifted = shift(p0, f)
        if not (nonneg(shifted) or nonpos(shifted)):
            raise ValueError("maximiser entry without a certified sign")
        total = padd(total, f if nonneg(shifted) else neg(f))
    while total and total[-1] == 0:
        total.pop()
    return total


def search_nodes(a, b, p0, target_mask, order):
    """Nodes visited by the interval branch and bound of `bnbP`, and its unpruned leaves.

    The node test is the one proved in Formal/Cert/PackedBB.lean: with accumulated table a and
    undecided cells R, the bound has coefficients sum_e (-a - lo + max(2a + S, 0)).
    """
    m = (a + 1) * (b + 1)
    tables = {k: cell_table(a, b, p0, k) for k in order}
    target = shift(p0, energy_polynomial(a, b, p0, target_mask))
    suffix_s = [[[] for _ in range(m)]]
    suffix_lo = [[[] for _ in range(m)]]
    for k in reversed(order):
        suffix_s.insert(0, [padd(s, t) for s, t in zip(suffix_s[0], tables[k])])
        suffix_lo.insert(
            0, [padd(lo, [min(c, 0) for c in t]) for lo, t in zip(suffix_lo[0], tables[k])]
        )
    nodes, leaves = 0, []

    def bound(depth, acc):
        out = []
        for e in range(m):
            a_e, s_e, lo_e = acc[e], suffix_s[depth][e], suffix_lo[depth][e]
            n = max(len(a_e), len(s_e), len(lo_e))
            get = lambda f, i: f[i] if i < len(f) else 0  # noqa: E731
            out = padd(
                out,
                [
                    -get(a_e, i) - get(lo_e, i) + max(2 * get(a_e, i) + get(s_e, i), 0)
                    for i in range(n)
                ],
            )
        return out

    def passes(bnd):
        diff = padd(target, neg(bnd))
        return bool(diff) and diff[0] > 0 and nonneg(diff[1:])

    def go(depth, path, acc):
        nonlocal nodes
        nodes += 1
        if passes(bound(depth, acc)):
            return
        if depth == len(order):
            leaves.append(path)
            return
        k = order[depth]
        go(depth + 1, path, acc)
        go(depth + 1, path | (1 << k), [padd(x, y) for x, y in zip(acc, tables[k])])

    go(0, 0, [[] for _ in range(m)])
    return nodes, leaves


def _orders(a, b):
    cells = list(range((a + 1) * (b + 1) - 1))
    B = b + 1
    return {
        "natural": cells,
        "reverse": cells[::-1],
        "exponent-of-p first": sorted(cells, key=lambda k: (k % B, k // B)),
        "exponent-of-p last": sorted(cells, key=lambda k: (-(k % B), -(k // B))),
    }


def field_width(a, b, p0, energy, order):
    """Smallest w with 4 m B + T < 2^(w-1), the size condition of `certifyP`."""
    m = (a + 1) * (b + 1)
    total = sum(abs(c) for k in order for f in cell_table(a, b, p0, k) for c in f)
    tail = sum(abs(c) for c in shift(p0, energy))
    return (4 * m * total + tail).bit_length() + 1


def family_certificate(record):
    """Lean certificate data for one even family of checks/expected/icg-families.json."""
    (two, a), (_, b) = record["order"]
    result = record["result"]
    if two != 2 or result["kind"] != "one-symbolic":
        raise ValueError("not an order 2^a p^b")
    cells = (a + 1) * (b + 1) - 1
    p0 = result["certified_from"]
    masks = masks_of(result["maximisers"], b, cells)
    energy = energy_polynomial(a, b, p0, masks[0])
    stored = [0] * (1 + max(t[0] for t in result["energy"]))
    for degree, q_degree, c in result["energy"]:
        if q_degree != 0:
            raise ValueError("unexpected q-degree")
        stored[degree] += c
    if energy != stored:
        raise ValueError("energy polynomial disagrees with the stored certificate")
    expected = sorted(sum(1 << k for k, bit in enumerate(mk) if bit) for mk in masks)
    best = None
    for name, order in _orders(a, b).items():
        nodes, leaves = search_nodes(a, b, p0, masks[0], order)
        if sorted(leaves) != expected:
            raise ValueError("unpruned leaves differ from the maximisers")
        if best is None or nodes < best[0]:
            best = (nodes, name, order)
    nodes, name, order = best
    lengths = {len(f) for k in order for f in cell_table(a, b, p0, k)}
    return {
        "a": a,
        "b": b,
        "p0": p0,
        "w": field_width(a, b, p0, energy, order),
        "D": max(lengths | {len(shift(p0, energy))}),
        "energy": energy,
        "order": order,
        "order_name": name,
        "nodes": nodes,
        "masks": masks,
        "cells": [[(k // (b + 1), k % (b + 1)) for k, bit in enumerate(mk) if bit] for mk in masks],
    }


def small_prime_certificates(record):
    """Certificate data for the exceptional primes below p0, by exhaustive enumeration."""
    (_, a), (_, b) = record["order"]
    result = record["result"]
    cells = (a + 1) * (b + 1) - 1
    out = []
    for prime, maximisers in sorted(result["small_primes"].items(), key=lambda kv: int(kv[0])):
        p = int(prime)
        masks = masks_of(maximisers, b, cells)
        values = {}
        for code in range(1 << cells):
            mask = [bool(code >> k & 1) for k in range(cells)]
            values[code] = model_energy(a, b, p, mask)
        top = max(values.values())
        winners = sorted(c for c, v in values.items() if v == top)
        if winners != sorted(sum(1 << k for k, bit in enumerate(mk) if bit) for mk in masks):
            raise ValueError("stored small-prime maximisers are not the argmax")
        out.append(
            {
                "a": a,
                "b": b,
                "p": p,
                "energy": top,
                "masks": masks,
                "cells": [
                    [(k // (b + 1), k % (b + 1)) for k, bit in enumerate(mk) if bit] for mk in masks
                ],
            }
        )
    return out


# --- Lean rendering ---------------------------------------------------------------------------


def _lean_list(items):
    return "[" + ", ".join(items) + "]"


def _lean_bools(mask):
    return _lean_list("true" if bit else "false" for bit in mask)


def _real_poly(coeffs):
    terms = []
    for i, c in enumerate(coeffs):
        if c == 0:
            continue
        mono = "" if i == 0 else "(p : ℝ)" if i == 1 else f"(p : ℝ) ^ {i}"
        body = str(abs(c)) if i == 0 else mono if abs(c) == 1 else f"{abs(c)} * {mono}"
        terms.append(("-" if c < 0 else "+", body))
    out = ("-" if terms[0][0] == "-" else "") + terms[0][1]
    for sign, body in terms[1:]:
        out += f" {sign} {body}"
    return out


def _divisors(cells):
    return ", ".join(f"2 ^ {c} * p ^ {e}" for c, e in cells)


HEADER = """\
import Formal.ICG.EvenAt

/-!
# Maximal energy of `ICG(2^a p^b, S)`: kernel-checked families

Generated by `python -m scripts.lean_icg_families` from `checks/expected/icg-families.json`;
do not edit by hand. For each family the kernel evaluates `certifyP` (`decide +kernel`, no
`native_decide`), and `energy_le_of_certifyP` turns it into a statement about the energy of the
integral circulant graph `ICG(2^a p^b, S)` for every prime `p ≥ p₀` and every set `S` of proper
divisors, including the empty set. Primes below `p₀` with different maximisers are covered by
`certifyAt` (`energy_le_of_certifyAt`).

For the literature on these orders see `results/icg-energy-exceptional-orders/PROOF.md`; whether
a family is new is assessed there, not here.
-/

namespace Solved.ICG.Families

open Solved.Cert Solved.ICG

"""


def render_family(cert):
    a, b, p0 = cert["a"], cert["b"], cert["p0"]
    energy = _lean_list(map(str, cert["energy"]))
    expr = _real_poly(cert["energy"])
    masks, cells = cert["masks"], cert["cells"]
    graph = f"ICGBridge.energy (ICGBridge.icgAdj (2 ^ {a} * p ^ {b}) S) (ICGBridge.icgAdj_isHermitian _ _)"
    sets = " ∨ ".join(f"S = {{{_divisors(cs)}}}" for cs in cells)
    docsets = ", ".join("`{" + ", ".join(f"2^{c} p^{e}" for c, e in cs) + "}`" for cs in cells)
    plain = expr.replace("(p : ℝ)", "p")
    out = f"""\
/-- The certificate for `2^{a} p^{b}` from `p ≥ {p0}` ({cert["nodes"]} search nodes). -/
theorem cert_{a}_{b} : certifyP {a} {b} {p0} {cert["w"]} {cert["D"]} {energy}
    {_lean_list(map(str, cert["order"]))}
    {_lean_bools(masks[0])}
    {_lean_list(_lean_bools(mk) for mk in masks[1:])} = true := by
  decide +kernel

/-- **`n = 2^{a} p^{b}`.** For every prime `p ≥ {p0}` and every set `S` of proper divisors of `n`,
the energy of `ICG(n, S)` is at most `{plain}`, with equality exactly for
{docsets}. -/
theorem energy_{a}_{b} {{p : ℕ}} (hp : p.Prime) (hp0 : {p0} ≤ p) {{S : Finset ℕ}}
    (hS : S ⊆ (2 ^ {a} * p ^ {b}).properDivisors) :
    {graph} ≤
        {expr} ∧
      ({graph} =
          {expr} ↔ {sets}) := by
  have h := energy_le_of_certifyP cert_{a}_{b} hp (by omega) hp0 hS
  have hE : ((UPoly.eval {energy} (p : ℤ) : ℤ) : ℝ) = {expr} := by
    simp only [UPoly.eval_cons, UPoly.eval_nil]; push_cast; ring
"""
    for j, (mk, cs) in enumerate(zip(masks, cells)):
        out += f"""\
  have h{j} : divsOfMask {a} {b} p {_lean_bools(mk)} = {{{_divisors(cs)}}} := by
    rw [show divsOfMask {a} {b} p {_lean_bools(mk)} =
      ([{_divisors(cs)}] : List ℕ).toFinset from rfl]
    simp
"""
    names = ", ".join(f"h{j}" for j in range(len(masks)))
    out += f"""\
  rw [hE] at h
  simpa only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, {names}]
    using h

"""
    return out


def render_small_prime(cert):
    a, b, p, energy = cert["a"], cert["b"], cert["p"], cert["energy"]
    masks, cells = cert["masks"], cert["cells"]
    n = 2**a * p**b
    graph = f"ICGBridge.energy (ICGBridge.icgAdj {n} S) (ICGBridge.icgAdj_isHermitian _ _)"
    numbers = [sorted(2**c * p**e for c, e in cs) for cs in cells]
    sets = " ∨ ".join("S = {" + ", ".join(map(str, ns)) + "}" for ns in numbers)
    docsets = ", ".join("`{" + ", ".join(map(str, ns)) + "}`" for ns in numbers)
    out = f"""\
/-- The certificate for `2^{a} · {p}^{b} = {n}`, below the family's `p₀`. -/
theorem certAt_{a}_{b}_{p} : certifyAt {a} {b} {p} {energy}
    {_lean_bools(masks[0])}
    {_lean_list(_lean_bools(mk) for mk in masks[1:])} = true := by
  decide +kernel

/-- **`n = {n} = 2^{a} · {p}^{b}`.** For every set `S` of proper divisors of `{n}`, the energy of
`ICG({n}, S)` is at most `{energy}`, with equality exactly for {docsets}. -/
theorem energy_{a}_{b}_at_{p} {{S : Finset ℕ}} (hS : S ⊆ Nat.properDivisors {n}) :
    {graph} ≤ {energy} ∧
      ({graph} = {energy} ↔
        {sets}) := by
  have h := energy_le_of_certifyAt certAt_{a}_{b}_{p} (by norm_num) (by norm_num)
    (show S ⊆ (2 ^ {a} * {p} ^ {b}).properDivisors by simpa using hS)
"""
    for j, (mk, ns) in enumerate(zip(masks, numbers)):
        out += f"""\
  have h{j} : divsOfMask {a} {b} {p} {_lean_bools(mk)} = {{{", ".join(map(str, ns))}}} := by
    decide
"""
    names = ", ".join(f"h{j}" for j in range(len(masks)))
    out += f"""\
  push_cast at h
  simpa only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, {names}]
    using h

"""
    return out


def _even(records):
    return [r for r in records if r["result"]["kind"] == "one-symbolic" and r["order"][0][0] == 2]


def render(records):
    body = ""
    for r in _even(records):
        body += render_family(family_certificate(r))
        body += "".join(render_small_prime(c) for c in small_prime_certificates(r))
    return HEADER + body + "end Solved.ICG.Families\n"


def render_from(path):
    return render(json.loads(Path(path).read_text()))


GENERAL = {
    "formal/Formal/ICG/EvenCert.lean": ["Solved.ICG.certify_sound"],
    "formal/Formal/ICG/EvenPacked.lean": ["Solved.ICG.certifyP_sound"],
    "formal/Formal/ICG/EvenGraph.lean": ["Solved.ICG.energy_le_of_certifyP"],
    "formal/Formal/ICG/EvenAt.lean": [
        "Solved.ICG.certifyAt_sound",
        "Solved.ICG.energy_le_of_certifyAt",
    ],
    "formal/Formal/ICG/MultiBridge.lean": ["Solved.ICG.Multi.energy_icgAdj_multi"],
    "formal/Formal/ICG/MultiPacked.lean": ["Solved.ICG.Multi.certifyM_sound"],
    "formal/Formal/ICG/MultiGraph.lean": ["Solved.ICG.Multi.energy_le_of_certifyM"],
    "formal/Formal/ICG/MultiMax.lean": ["Solved.ICG.Multi.certifyMax_sound"],
    "formal/Formal/ICG/MultiRatio.lean": [
        "Solved.ICG.Multi.Families.ratio_ne_zero",
        "Solved.ICG.Multi.Families.energy_2_p2_q_gt_A",
        "Solved.ICG.Multi.Families.energy_2_p2_q_gt_B",
        "Solved.ICG.Multi.Families.ratio3_ne_zero",
        "Solved.ICG.Multi.Families.energy_2_p3_q_gt_A",
        "Solved.ICG.Multi.Families.energy_2_p3_q_gt_B",
    ],
    "formal/Formal/ICG/TwoPowGraph.lean": [
        "Solved.ICG.TwoPow.energy_le",
        "Solved.ICG.TwoPow.energy_max",
    ],
    "formal/Formal/ICG/TwoPowMax.lean": ["Solved.ICG.TwoPow.energy_eq_max_iff"],
    "formal/Formal/ICG/TwoPowThree.lean": [
        "Solved.ICG.TwoPow.energy_max_three",
        "Solved.ICG.TwoPow.energy_max_odd",
    ],
    "formal/Formal/ICG/TwoPb/Bridge.lean": ["Solved.ICG.TwoPb.energy_eq_chain"],
    "formal/Formal/ICG/TwoPb/Sum.lean": [
        "Solved.ICG.TwoPb.Ssum_closed",
        "Solved.ICG.TwoPb.Ssum_eq_poly",
    ],
    "formal/Formal/ICG/TwoPb/Chain.lean": ["Solved.ICG.TwoPb.chain_le"],
    "formal/Formal/ICG/TwoPb/Graph.lean": ["Solved.ICG.TwoPb.energy_le"],
    "formal/Formal/ICG/TwoPb/Attain.lean": [
        "Solved.ICG.TwoPb.lower_chain",
        "Solved.ICG.TwoPb.energy_max",
    ],
    "formal/Formal/ICG/TwoPb/Max.lean": [
        "Solved.ICG.TwoPb.closed_form_eq_family",
        "Solved.ICG.TwoPb.energy_max_all",
    ],
    "formal/Formal/Stats/Divergence.lean": [
        "Solved.Stats.le_cam_two_point",
        "Solved.Stats.finKL_nonneg",
        "Solved.Stats.log_sum_ineq",
        "Solved.Stats.binKL_le_finKL",
        "Solved.Stats.finKL_iid",
        "Solved.Stats.two_mul_sq_le_binKL",
        "Solved.Stats.two_mul_finTV_sq_le_finKL",
        "Solved.Stats.exp_neg_finKL_le_one_sub_finTV_sq",
        "Solved.Stats.neg_log_one_sub_finTV_sq_le_finKL",
    ],
    "formal/Formal/Stats/Certification.lean": [
        "Solved.Stats.Certification.zero_violation_iff",
        "Solved.Stats.Certification.minTrials_spec",
        "Solved.Stats.Certification.detection_lower_bound_pinsker",
        "Solved.Stats.Certification.detection_lower_bound_bh",
        "Solved.Stats.Certification.log_ratio_doubled_gt_two",
        "Solved.Stats.Certification.zero_violation_doubled_lt_sq",
        "Solved.Stats.Certification.zero_violation_halved_le",
    ],
    "formal/Formal/Stats/RankingEnvelopes.lean": [
        "Solved.Stats.Ranking.finAUC_le_tv_ceiling",
        "Solved.Stats.Ranking.finAUC_ceiling_attained",
        "Solved.Stats.Ranking.rocAUC_tMin",
        "Solved.Stats.Ranking.rocAUC_le_ceiling",
        "Solved.Stats.Ranking.rocAUC_ge_lower",
        "Solved.Stats.Ranking.rocAUC_tLin",
        "Solved.Stats.Ranking.prAUC_tMin",
        "Solved.Stats.Ranking.prAUC_le_max",
        "Solved.Stats.Ranking.secant_integral_le",
        "Solved.Stats.Ranking.prAUC_ge_min",
        "Solved.Stats.Ranking.prAUC_tLin",
        "Solved.Stats.Ranking.ef_le_max",
        "Solved.Stats.Ranking.ef_max_attained",
        "Solved.Stats.Ranking.boltzRecall_rMax_eq",
        "Solved.Stats.Ranking.popBEDROC_le_max",
        "Solved.Stats.Ranking.popBEDROC_rMax_eq",
        "Solved.Stats.Ranking.bedrocMax_tendsto_rocAUC_ceiling",
    ],
    "formal/Formal/Stats/ThresholdScreening.lean": [
        "Solved.Stats.Screening.protocolKL_eq_sum_expectedPulls",
        "Solved.Stats.Screening.adaptive_transportation_lemma",
        "Solved.Stats.Screening.symKL_le_binKL_of_errors",
        "Solved.Stats.Screening.adaptive_arm_pulls_lower",
        "Solved.Stats.Screening.symKL_antitone_and_convex",
        "Solved.Stats.Screening.product_separable_fwer_lower",
        "Solved.Stats.Screening.sufficient_equal_allocation",
        "Solved.Stats.Screening.symKL_star_lt_log_ratio",
    ],
    "formal/Formal/Stats/PortfolioBounds.lean": [
        "Solved.Stats.Portfolio.portfolioHit_monotone_and_submodular",
        "Solved.Stats.Portfolio.submodular_online_upper_bound",
        "Solved.Stats.Portfolio.greedy_submodular_guarantee",
        "Solved.Stats.Portfolio.dawson_sankoff_lower",
        "Solved.Stats.Portfolio.chung_erdos_lower",
        "Solved.Stats.Portfolio.hunter_worsley_chain_upper",
        "Solved.Stats.Portfolio.exchangeable_portfolio_upper",
        "Solved.Stats.Portfolio.exchangeable_portfolio_lower",
        "Solved.Stats.Portfolio.exchangeable_bounds_attained",
    ],
    "formal/Formal/Geometry/SphericalSeparation.lean": [
        "Solved.Geometry.Spherical.huygens_steiner",
        "Solved.Geometry.Spherical.dispersion_eq_half_pairwise",
        "Solved.Geometry.Spherical.enclosing_ball_dispersion_bound",
        "Solved.Geometry.Spherical.barycenter_dispersion_obstruction",
        "Solved.Geometry.Spherical.two_sided_dispersion_obstruction",
        "Solved.Geometry.Spherical.forbidden_trap_clearance_bound",
        "Solved.Geometry.Spherical.simplex_pairwise_span_bound",
        "Solved.Geometry.Spherical.regular_simplex_sharp_witness",
        "Solved.Geometry.Spherical.enclosing_ball_midpoint_shrink",
        "Solved.Geometry.Spherical.meb_center_unique",
        "Solved.Geometry.Spherical.bipartite_reconciliation_duality",
        "Solved.Geometry.Spherical.one_sided_drop_gap",
    ],
    "formal/Formal/Biophysics/HopfieldBarrier.lean": [
        "Solved.Biophysics.Hopfield.polyResp_hasDerivAt",
        "Solved.Biophysics.Hopfield.semilog_deriv_double_sum",
        "Solved.Biophysics.Hopfield.pointwise_sharpness_bound",
        "Solved.Biophysics.Hopfield.pointwise_sharpness_rigidity",
        "Solved.Biophysics.Hopfield.global_hopfield_barrier",
        "Solved.Biophysics.Hopfield.superselectivity_tradeoff",
        "Solved.Biophysics.Hopfield.multi_odds_ratio_barrier",
        "Solved.Biophysics.Hopfield.finite_fold_hill_rigidity",
        "Solved.Biophysics.Hopfield.multi_occupancy_separation",
        "Solved.Biophysics.Hopfield.separation_ceiling_eq_tanh",
        "Solved.Biophysics.Hopfield.multi_hopfield_attained",
        "Solved.Biophysics.Hopfield.therapeutic_window_valency",
    ],
    "formal/Formal/Biophysics/NonequilibriumResponse.lean": [
        "Solved.Biophysics.Noneq.rank1Resp_hasDerivAt",
        "Solved.Biophysics.Noneq.nonlinear_odds_ratio_bound",
        "Solved.Biophysics.Noneq.nonlinear_tighter_than_linear",
        "Solved.Biophysics.Noneq.nonlinear_occupancy_shift",
        "Solved.Biophysics.Noneq.nonlinear_bounds_attained",
        "Solved.Biophysics.Noneq.infinitesimal_ogh_bound",
        "Solved.Biophysics.Noneq.multi_edge_composition",
        "Solved.Biophysics.Noneq.min_affinity_for_switch",
        "Solved.Biophysics.Noneq.ring_steady_state",
        "Solved.Biophysics.Noneq.ring_cycle_affinity_ratio",
        "Solved.Biophysics.Noneq.ring_nonlinear_response",
    ],
    "formal/Formal/Stats/GoodhartBounds.lean": [
        "Solved.Stats.Goodhart.gibbs_variational_identity",
        "Solved.Stats.Goodhart.donsker_varadhan_bound",
        "Solved.Stats.Goodhart.gibbs_fluctuation_dissipation",
        "Solved.Stats.Goodhart.bounded_goodhart_sanov_bound",
        "Solved.Stats.Goodhart.subgaussian_goodhart_gap",
        "Solved.Stats.Goodhart.kl_le_renyi2_le_chi2",
        "Solved.Stats.Goodhart.chi2_ess_goodhart_rescue",
        "Solved.Stats.Goodhart.renyi_lq_goodhart_rescue",
        "Solved.Stats.Goodhart.kl_catastrophic_goodhart",
        "Solved.Stats.Goodhart.goodhart_phase_transition",
        "Solved.Stats.Goodhart.consensus_goodhart_bound",
        "Solved.Stats.Goodhart.equicorrelated_consensus_floor",
        "Solved.Stats.Goodhart.cvar_top_alpha_div_bounds",
        "Solved.Stats.Goodhart.cvar_goodhart_and_chernoff",
    ],
    "formal/Formal/Biophysics/KineticProofreading.lean": [
        "Solved.Biophysics.KPR.kpr1_steady_state",
        "Solved.Biophysics.KPR.kpr1_equilibrium_identity",
        "Solved.Biophysics.KPR.kpr1_speed_monotone",
        "Solved.Biophysics.KPR.kpr1_exact_error_floor",
        "Solved.Biophysics.KPR.kpr1_floor_sharp",
        "Solved.Biophysics.KPR.kpr1_min_affinity",
        "Solved.Biophysics.KPR.kpr_cascade_pareto_frontier",
        "Solved.Biophysics.KPR.kpr_yield_waste_bounds",
        "Solved.Biophysics.KPR.kpr_universal_yield_error_law",
        "Solved.Biophysics.KPR.kpr_pareto_tendsto_universal",
    ],
    "formal/Formal/Physics/JarzynskiBounds.lean": [
        "Solved.Physics.Jarzynski.zwanzig_fep_identity",
        "Solved.Physics.Jarzynski.crooks_bridge_identity",
        "Solved.Physics.Jarzynski.bar_root_unique",
        "Solved.Physics.Jarzynski.bar_bridge_optimal",
        "Solved.Physics.Jarzynski.bar_overlap_dominates_fep",
        "Solved.Physics.Jarzynski.jarzynski_bias_nonneg",
        "Solved.Physics.Jarzynski.jarzynski_bias_one_sample",
        "Solved.Physics.Jarzynski.jarzynski_bias_monotone",
        "Solved.Physics.Jarzynski.alchemical_ti_and_staging",
    ],
    "formal/Formal/Stats/ExperimentalDesign.lean": [
        "Solved.Stats.Design.sherman_morrison_update",
        "Solved.Stats.Design.matrix_det_lemma",
        "Solved.Stats.Design.mi_monotone_submodular",
        "Solved.Stats.Design.two_candidate_corr_loss",
        "Solved.Stats.Design.batch_mi_subadditive",
        "Solved.Stats.Design.equicorrelated_batch_mi",
        "Solved.Stats.Design.kiefer_wolfowitz_equiv",
        "Solved.Stats.Design.a_opt_d_opt_trace_chain",
        "Solved.Stats.Design.greedy_submodular_ratio",
    ],
    "formal/Formal/Stats/DistributionShift.lean": [
        "Solved.Stats.Shift.tv_risk_shift_envelope",
        "Solved.Stats.Shift.iw_variance_explosion",
        "Solved.Stats.Shift.ben_david_domain_adapt_bound",
        "Solved.Stats.Shift.wasserstein1_risk_shift",
        "Solved.Stats.Shift.multi_target_bayes_conflict",
        "Solved.Stats.Shift.active_anchoring_chi2_collapse",
        "Solved.Stats.Shift.clipped_iw_bias_variance_tradeoff",
        "Solved.Stats.Shift.shift_envelope_hierarchy",
    ],
    "formal/Formal/Physics/FeynmanKacSMC.lean": [
        "Solved.Physics.SMC.fk_telescoping_normalizer",
        "Solved.Physics.SMC.empirical_ess_bounds",
        "Solved.Physics.SMC.sis_exponential_ess_collapse",
        "Solved.Physics.SMC.chatterjee_diaconis_kl_barrier",
        "Solved.Physics.SMC.smc_annealing_bridge_collapse",
        "Solved.Physics.SMC.multinomial_resampling_variance",
        "Solved.Physics.SMC.rao_blackwell_variance_drop",
        "Solved.Physics.SMC.is_normalizer_variance_identity",
    ],
    "formal/Formal/Biophysics/WymanLinkage.lean": [
        "Solved.Biophysics.Wyman.wyman_linkage_deriv",
        "Solved.Biophysics.Wyman.ph_switch_global_ceiling",
        "Solved.Biophysics.Wyman.single_site_optimal_pka_ceiling",
        "Solved.Biophysics.Wyman.ph_switch_affinity_pareto_law",
        "Solved.Biophysics.Wyman.multisite_ph_pareto_conservation",
        "Solved.Biophysics.Wyman.solubility_permeability_law",
    ],
    "formal/Formal/Biophysics/Preorganization.lean": [
        "Solved.Biophysics.Preorg.reorganization_kl_decomp",
        "Solved.Biophysics.Preorg.rigidification_gain_and_penalty",
        "Solved.Biophysics.Preorg.cs_relaxation_tricotomy",
        "Solved.Biophysics.Preorg.cs_if_flux_crossover_law",
        "Solved.Biophysics.Preorg.reorganization_variance_ceiling",
    ],
    "formal/Formal/Biophysics/Allostery.lean": [
        "Formal.Biophysics.Allostery.mwc_hill_ceiling_and_rigidity",
        "Formal.Biophysics.Allostery.knf_mwc_cooperativity_sep",
        "Formal.Biophysics.Allostery.eam_coupling_shift_ceiling",
        "Formal.Biophysics.Allostery.cascade_attenuation_bound",
        "Formal.Biophysics.Allostery.cascade_uniform_budget_opt",
    ],
    "formal/Formal/Physics/DiscreteTUR.lean": [
        "Formal.Physics.DiscreteTUR.continuous_tur_counterexample",
        "Formal.Physics.DiscreteTUR.triangular_discrimination_tur",
        "Formal.Physics.DiscreteTUR.linear_second_moment_tur",
        "Formal.Physics.DiscreteTUR.tight_fluctuation_tur",
        "Formal.Physics.DiscreteTUR.discrete_exponential_tur",
        "Formal.Physics.DiscreteTUR.multi_current_snr_ceiling",
    ],
    "formal/Formal/Biophysics/Epistasis.lean": [
        "Formal.Biophysics.Epistasis.walsh_parseval_additive_floor",
        "Formal.Biophysics.Epistasis.wt_vs_bg_epistasis_penalty",
        "Formal.Biophysics.Epistasis.spectral_dirichlet_epi_gap",
        "Formal.Biophysics.Epistasis.dirichlet_sign_epistasis_cert",
        "Formal.Biophysics.Epistasis.multipeak_sign_epistasis",
    ],
    "formal/Formal/Biophysics/DrugResist.lean": [
        "Formal.Biophysics.DrugResist.bliss_loewe_hill_phase_diag",
        "Formal.Biophysics.DrugResist.cross_resistance_collapse",
        "Formal.Biophysics.DrugResist.eigen_error_threshold",
        "Formal.Biophysics.DrugResist.broad_spectrum_lse_duality",
        "Formal.Biophysics.DrugResist.therapeutic_window_hill_law",
    ],
    "formal/Formal/Stats/ConformalShift.lean": [
        "Formal.Stats.ConformalShift.wcp_coverage_sandwich",
        "Formal.Stats.ConformalShift.wcp_triviality_iff",
        "Formal.Stats.ConformalShift.wcp_ess_triviality_barrier",
        "Formal.Stats.ConformalShift.wcp_weight_misspec_tv_kl",
        "Formal.Stats.ConformalShift.wcp_ess_chi2_identity",
    ],
    "formal/Formal/Stats/Consensus.lean": [
        "Formal.Stats.Consensus.brier_ambiguity_and_propriety",
        "Formal.Stats.Consensus.logpool_chernoff_ambiguity",
        "Formal.Stats.Consensus.linpool_vs_logpool_exact_gap",
        "Formal.Stats.Consensus.linpool_jsd_centroid_ceiling",
        "Formal.Stats.Consensus.bayes_prior_shift_logit_law",
    ],
    "formal/Formal/Stats/Reliability.lean": [
        "Formal.Stats.Reliability.spearman_brown_icc_inversion",
        "Formal.Stats.Reliability.assay_noise_r2_ceiling",
        "Formal.Stats.Reliability.ville_maximal_inequality",
        "Formal.Stats.Reliability.evalue_gro_and_mixture_regret",
        "Formal.Stats.Reliability.peeking_pvalue_inflation",
    ],
    "formal/Formal/Geometry/ParetoRMSD.lean": [
        "Formal.Geometry.ParetoRMSD.linear_scalarization_blindness",
        "Formal.Geometry.ParetoRMSD.chebychev_pareto_completeness",
        "Formal.Geometry.ParetoRMSD.hypervolume_strict_monotonicity",
        "Formal.Geometry.ParetoRMSD.centroid_and_rmsd_triangle",
        "Formal.Geometry.ParetoRMSD.drmsd_sqrt2_and_chiral_gap",
    ],
    "formal/Formal/Biophysics/AvidityHook.lean": [
        "Formal.Biophysics.AvidityHook.ternary_hook_peak_symmetry",
        "Formal.Biophysics.AvidityHook.hook_window_cooperativity",
        "Formal.Biophysics.AvidityHook.bivalent_chelate_avidity_law",
        "Formal.Biophysics.AvidityHook.avidity_selectivity_ceiling",
        "Formal.Biophysics.AvidityHook.multivalent_chelate_threshold",
    ],
    "formal/Formal/Biophysics/KineticsResidence.lean": [
        "Formal.Biophysics.KineticsResidence.morrison_resolution",
        "Formal.Biophysics.KineticsResidence.residence_auo_law",
        "Formal.Biophysics.KineticsResidence.acute_timing_horizon",
        "Formal.Biophysics.KineticsResidence.dosing_window_ceiling",
        "Formal.Biophysics.KineticsResidence.infusion_dominance",
    ],
    "formal/Formal/Physics/ThermoComp.lean": [
        "Formal.Physics.ThermoComp.vant_hoff_statistical_eec",
        "Formal.Physics.ThermoComp.heat_capacity_window",
        "Formal.Physics.ThermoComp.gibbs_bogoliubov_reorg",
        "Formal.Physics.ThermoComp.jeffreys_work_dissipation",
        "Formal.Physics.ThermoComp.isoequilibrium_detuning",
    ],
    "formal/Formal/Geometry/DistGeom.lean": [
        "Formal.Geometry.DistGeom.schoenberg_gram_psd",
        "Formal.Geometry.DistGeom.triangle_repair_floor",
        "Formal.Geometry.DistGeom.simplex_dimension_wall",
        "Formal.Geometry.DistGeom.tm_score_rmsd_envelope",
        "Formal.Geometry.DistGeom.rg_superposition_floor",
    ],
    "formal/Formal/Stats/SurrogateParadox.lean": [
        "Formal.Stats.SurrogateParadox.surrogate_paradox_cone",
        "Formal.Stats.SurrogateParadox.mediation_prentice_decomp",
        "Formal.Stats.SurrogateParadox.simpson_reversal_cone",
        "Formal.Stats.SurrogateParadox.manski_partial_id_bounds",
        "Formal.Stats.SurrogateParadox.confounding_bias_threshold",
    ],
    "formal/Formal/Stats/MultiFidelity.lean": [
        "Formal.Stats.MultiFidelity.smith_cascade_optimality",
        "Formal.Stats.MultiFidelity.multifidelity_cv_threshold",
        "Formal.Stats.MultiFidelity.right_censoring_distortion",
        "Formal.Stats.MultiFidelity.bayesian_voi_stopping",
        "Formal.Stats.MultiFidelity.cascade_yield_compounding",
    ],
    "formal/Formal/Stats/GroupTesting.lean": [
        "Formal.Stats.GroupTesting.info_counting_lower_bound",
        "Formal.Stats.GroupTesting.dorfman_cutoff_threshold",
        "Formal.Stats.GroupTesting.ungar_golden_ratio_wall",
        "Formal.Stats.GroupTesting.disjunct_exact_decoding",
        "Formal.Stats.GroupTesting.dilution_constrained_pooling",
    ],
    "formal/Formal/Physics/PottsGauge.lean": [
        "Formal.Physics.PottsGauge.zero_sum_gauge_optimality",
        "Formal.Physics.PottsGauge.gauge_invariant_boltzmann",
        "Formal.Physics.PottsGauge.multi_info_indep_floor",
        "Formal.Physics.PottsGauge.chow_liu_tree_optimality",
        "Formal.Physics.PottsGauge.potts_logz_convexity",
    ],
    "formal/Formal/Stats/SplitLeakage.lean": [
        "Formal.Stats.SplitLeakage.scaffold_leakage_floor",
        "Formal.Stats.SplitLeakage.kish_cluster_design_effect",
        "Formal.Stats.SplitLeakage.y_randomization_null_r2",
        "Formal.Stats.SplitLeakage.mcshane_whitney_minimax",
        "Formal.Stats.SplitLeakage.loo_leverage_identity",
    ],
    "formal/Formal/Geometry/StructMetric.lean": [
        "Formal.Geometry.StructMetric.gdt_ts_tm_bridge_bounds",
        "Formal.Geometry.StructMetric.tm_cutoff_upper_bound",
        "Formal.Geometry.StructMetric.gdt_ts_rmsd_markov_floor",
        "Formal.Geometry.StructMetric.outlier_rmsd_tm_decoupling",
        "Formal.Geometry.StructMetric.superposition_conflict",
    ],
    "formal/Formal/Geometry/BackboneKin.lean": [
        "Formal.Geometry.BackboneKin.chain_reachability_bounds",
        "Formal.Geometry.BackboneKin.two_link_cosine_closure",
        "Formal.Geometry.BackboneKin.fixed_angle_torsion_span",
        "Formal.Geometry.BackboneKin.discrete_fenchel_closed",
        "Formal.Geometry.BackboneKin.torsion_lever_arm_bound",
    ],
    "formal/Formal/Physics/TransitionPath.lean": [
        "Formal.Physics.TransitionPath.committor_dirichlet_min",
        "Formal.Physics.TransitionPath.thomson_dual_flux_lower",
        "Formal.Physics.TransitionPath.cutset_conductance_upper",
        "Formal.Physics.TransitionPath.committor_max_principle",
        "Formal.Physics.TransitionPath.remd_acceptance_ceiling",
    ],
    "formal/Formal/Stats/AnytimeEValue.lean": [
        "Formal.Stats.AnytimeEValue.evalue_markov_and_mixture",
        "Formal.Stats.AnytimeEValue.ebh_fdr_arbitrary_dep",
        "Formal.Stats.AnytimeEValue.ebonf_fwer_and_ebh_power",
        "Formal.Stats.AnytimeEValue.selection_variance_ceiling",
        "Formal.Stats.AnytimeEValue.subgaussian_max_ceiling",
    ],
    "formal/Formal/Stats/WeightPerturb.lean": [
        "Formal.Stats.WeightPerturb.schur_spectral_bound",
        "Formal.Stats.WeightPerturb.relu_layer_error_bound",
        "Formal.Stats.WeightPerturb.deep_composition_error",
        "Formal.Stats.WeightPerturb.quantization_and_widening",
        "Formal.Stats.WeightPerturb.argmax_margin_stability",
    ],
    "formal/Formal/Stats/RidgeCapacity.lean": [
        "Formal.Stats.RidgeCapacity.ridge_normal_global_opt",
        "Formal.Stats.RidgeCapacity.sherman_morrison_inv_exact",
        "Formal.Stats.RidgeCapacity.hat_df_monotone_bounds",
        "Formal.Stats.RidgeCapacity.obs_quadratic_pruning",
        "Formal.Stats.RidgeCapacity.rank_capacity_floor",
    ],
    "formal/Formal/Physics/OptTransport.lean": [
        "Formal.Physics.OptTransport.kantorovich_weak_duality",
        "Formal.Physics.OptTransport.sinkhorn_entropic_sandwich",
        "Formal.Physics.OptTransport.sinkhorn_gibbs_optimality",
        "Formal.Physics.OptTransport.wasserstein_tv_sandwich",
        "Formal.Physics.OptTransport.score_mode_blindness",
    ],
    "formal/Formal/Geometry/SE3Frames.lean": [
        "Formal.Geometry.SE3Frames.se3_group_action_laws",
        "Formal.Geometry.SE3Frames.fape_se3_invariance",
        "Formal.Geometry.SE3Frames.reflection_signed_vol_flip",
        "Formal.Geometry.SE3Frames.ipa_attention_equivariance",
        "Formal.Geometry.SE3Frames.pair_monge_1d_obstruction",
    ],
    "formal/Formal/Stats/OrthoGauge.lean": [
        "Formal.Stats.OrthoGauge.rmsnorm_orthogonal_equivar",
        "Formal.Stats.OrthoGauge.scaled_procrustes_opt_scale",
        "Formal.Stats.OrthoGauge.chained_transfer_triangle",
        "Formal.Stats.OrthoGauge.glu_morph_exact_equivalence",
        "Formal.Stats.OrthoGauge.cka_transfer_decoupling",
    ],
    "formal/Formal/Stats/OnlineELOND.lean": [
        "Formal.Stats.OnlineELOND.elond_online_fdr_control",
        "Formal.Stats.OnlineELOND.elond_dominates_bonferroni",
        "Formal.Stats.OnlineELOND.amdahl_speedup_ceiling",
        "Formal.Stats.OnlineELOND.roofline_latency_floor",
        "Formal.Stats.OnlineELOND.successive_halving_budget",
    ],
    "formal/Formal/Stats/AttentionGeom.lean": [
        "Formal.Stats.AttentionGeom.window_truncation_error",
        "Formal.Stats.AttentionGeom.softmax_shift_and_lip",
        "Formal.Stats.AttentionGeom.attention_dobrushin_collapse",
        "Formal.Stats.AttentionGeom.linear_attn_rank_wall",
        "Formal.Stats.AttentionGeom.multihead_drop_error_bound",
    ],
    "formal/Formal/Stats/PrecisionDrift.lean": [
        "Formal.Stats.PrecisionDrift.higham_gamma_error_bound",
        "Formal.Stats.PrecisionDrift.hybrid_trunk_diffusion_drift",
        "Formal.Stats.PrecisionDrift.sub_ulp_stagnation_wall",
        "Formal.Stats.PrecisionDrift.contractive_fixed_point_err",
        "Formal.Stats.PrecisionDrift.double_vs_single_rounding",
    ],
    "formal/Formal/Geometry/StericPack.lean": [
        "Formal.Geometry.StericPack.clash_free_rg_lower_floor",
        "Formal.Geometry.StericPack.excluded_volume_radius_wall",
        "Formal.Geometry.StericPack.lennard_jones_global_min",
        "Formal.Geometry.StericPack.clash_repair_displacement",
        "Formal.Geometry.StericPack.coordination_angle_ceiling",
    ],
    "formal/Formal/Stats/GenSelect.lean": [
        "Formal.Stats.GenSelect.gen_select_regret_decomp",
        "Formal.Stats.GenSelect.best_of_k_hit_sample_wall",
        "Formal.Stats.GenSelect.oracle_diminishing_returns",
        "Formal.Stats.GenSelect.capture_fraction_bounds",
        "Formal.Stats.GenSelect.scorer_noise_regret_bound",
    ],
    "formal/Formal/Biophysics/CRNLyapunov.lean": [
        "Formal.Biophysics.CRNLyapunov.pseudo_helmholtz_nonneg",
        "Formal.Biophysics.CRNLyapunov.detailed_balance_dissip",
        "Formal.Biophysics.CRNLyapunov.complex_balanced_lyap",
        "Formal.Biophysics.CRNLyapunov.stoichiometric_invar",
        "Formal.Biophysics.CRNLyapunov.birch_equilib_unique",
    ],
    "formal/Formal/Geometry/SpectralGraph.lean": [
        "Formal.Geometry.SpectralGraph.laplacian_quadratic_psd",
        "Formal.Geometry.SpectralGraph.fiedler_cut_upper_bound",
        "Formal.Geometry.SpectralGraph.normalized_laplacian_le2",
        "Formal.Geometry.SpectralGraph.rayleigh_edge_monotone",
        "Formal.Geometry.SpectralGraph.cheeger_coarea_sweep",
    ],
    "formal/Formal/Stats/MirrorDescent.lean": [
        "Formal.Stats.MirrorDescent.bregman_three_point_id",
        "Formal.Stats.MirrorDescent.hoeffding_bounded_mgf",
        "Formal.Stats.MirrorDescent.hedge_exp_weights_regret",
        "Formal.Stats.MirrorDescent.kl_mirror_step_opt",
        "Formal.Stats.MirrorDescent.curvature_submod_bound",
    ],
    "formal/Formal/Biophysics/ViralMoran.lean": [
        "Formal.Biophysics.ViralMoran.antiviral_r0_clearance",
        "Formal.Biophysics.ViralMoran.sir_peak_infected_exact",
        "Formal.Biophysics.ViralMoran.mm_auc_superproportional",
        "Formal.Biophysics.ViralMoran.moran_fixation_exact",
        "Formal.Biophysics.ViralMoran.moran_beneficial_limit",
    ],
    "formal/Formal/Physics/RotorInflow.lean": [
        "Formal.Physics.RotorInflow.actuator_disc_momentum",
        "Formal.Physics.RotorInflow.stokes_relaxation_envelope",
        "Formal.Physics.RotorInflow.slipstream_deflection_wall",
        "Formal.Physics.RotorInflow.upward_suction_magnify",
        "Formal.Physics.RotorInflow.bluff_body_offset_dom",
    ],
    "formal/Formal/Geometry/StereoBounds.lean": [
        "Formal.Geometry.StereoBounds.stereo_triang_envelope",
        "Formal.Geometry.StereoBounds.common_mode_cancel",
        "Formal.Geometry.StereoBounds.subpixel_log_contrast",
        "Formal.Geometry.StereoBounds.disparity_depth_box",
        "Formal.Geometry.StereoBounds.baseline_sweet_spot",
    ],
    "formal/Formal/Physics/DelayIntercept.lean": [
        "Formal.Physics.DelayIntercept.latency_sq_miss_floor",
        "Formal.Physics.DelayIntercept.actuator_lag_penalty",
        "Formal.Physics.DelayIntercept.zem_capture_feasible",
        "Formal.Physics.DelayIntercept.maneuver_ratio_wall",
        "Formal.Physics.DelayIntercept.ballistic_coast_cutoff",
    ],
    "formal/Formal/Stats/EventSpectral.lean": [
        "Formal.Stats.EventSpectral.nyquist_aliasing_wall",
        "Formal.Stats.EventSpectral.poisson_jitter_atten",
        "Formal.Stats.EventSpectral.event_freq_crlb_bound",
        "Formal.Stats.EventSpectral.wald_sprt_stopping_lb",
        "Formal.Stats.EventSpectral.poisson_kl_rate_exact",
    ],
    "formal/Formal/Geometry/GeofenceCBF.lean": [
        "Formal.Geometry.GeofenceCBF.min_standoff_radius_exact",
        "Formal.Geometry.GeofenceCBF.discrete_cbf_invariance",
        "Formal.Geometry.GeofenceCBF.intersample_safety_gap",
        "Formal.Geometry.GeofenceCBF.cbf_qp_min_norm_filter",
        "Formal.Geometry.GeofenceCBF.minkowski_hull_margin",
    ],
    "formal/Formal/Stats/PerchQueue.lean": [
        "Formal.Stats.PerchQueue.perch_energy_reduction",
        "Formal.Stats.PerchQueue.erlang_b_blocking_exact",
        "Formal.Stats.PerchQueue.alternating_zero_block",
        "Formal.Stats.PerchQueue.peclet_flux_concentration",
        "Formal.Stats.PerchQueue.ambush_sortie_capacity",
    ],
    "formal/Formal/Physics/VoxelOptics.lean": [
        "Formal.Physics.VoxelOptics.gaussian_beam_envelope",
        "Formal.Physics.VoxelOptics.multibeam_voxel_ratio",
        "Formal.Physics.VoxelOptics.aperture_separation_rad",
        "Formal.Physics.VoxelOptics.pointing_jitter_strehl",
        "Formal.Physics.VoxelOptics.eye_safe_fluence_budget",
    ],
    "formal/Formal/Biophysics/BubbleStage.lean": [
        "Formal.Biophysics.BubbleStage.minnaert_resonance_law",
        "Formal.Biophysics.BubbleStage.cavity_off_res_safety",
        "Formal.Biophysics.BubbleStage.leslie_net_reprod_r0",
        "Formal.Biophysics.BubbleStage.juvenile_vs_adult_elast",
        "Formal.Biophysics.BubbleStage.leslie_growth_monotone",
    ],
    "formal/Formal/Stats/NullspaceEdit.lean": [
        "Formal.Stats.NullspaceEdit.nullspace_zero_drift",
        "Formal.Stats.NullspaceEdit.min_norm_rank1_edit",
        "Formal.Stats.NullspaceEdit.null_proj_rank1_edit",
        "Formal.Stats.NullspaceEdit.seq_edit_orthogonality",
        "Formal.Stats.NullspaceEdit.edit_capacity_wall",
    ],
    "formal/Formal/Stats/DistillCorpus.lean": [
        "Formal.Stats.DistillCorpus.kd_kl_risk_decomp",
        "Formal.Stats.DistillCorpus.finite_corpus_gen_floor",
        "Formal.Stats.DistillCorpus.retrieval_var_reduction",
        "Formal.Stats.DistillCorpus.temp_softmax_entropy",
        "Formal.Stats.DistillCorpus.rate_distort_compress",
    ],
    "formal/Formal/Stats/KalmanFusion.lean": [
        "Formal.Stats.KalmanFusion.kalman_gain_opt_var",
        "Formal.Stats.KalmanFusion.dare_steady_state_exact",
        "Formal.Stats.KalmanFusion.info_form_sensor_fusion",
        "Formal.Stats.KalmanFusion.delayed_meas_inflation",
        "Formal.Stats.KalmanFusion.nis_mahalanobis_gate",
    ],
    "formal/Formal/Physics/PhasorArray.lean": [
        "Formal.Physics.PhasorArray.coherent_m2_snr_gain",
        "Formal.Physics.PhasorArray.ula_dirichlet_pattern",
        "Formal.Physics.PhasorArray.grating_lobe_nyquist",
        "Formal.Physics.PhasorArray.phase_error_gain_loss",
        "Formal.Physics.PhasorArray.cauchy_schwarz_beam_opt",
    ],
    "formal/Formal/Geometry/KabschRigid.lean": [
        "Formal.Geometry.KabschRigid.kabsch_trace_equiv",
        "Formal.Geometry.KabschRigid.ortho_diag_trace_cap",
        "Formal.Geometry.KabschRigid.so3_chiral_4sigma_gap",
        "Formal.Geometry.KabschRigid.rigid_perturb_rmsd_lip",
        "Formal.Geometry.KabschRigid.centroid_opt_decomp",
    ],
    "formal/Formal/Physics/DiffusionSNR.lean": [
        "Formal.Physics.DiffusionSNR.vp_ve_log_snr_monotone",
        "Formal.Physics.DiffusionSNR.tweedie_gaussian_score",
        "Formal.Physics.DiffusionSNR.gaussian_mmse_snr_bound",
        "Formal.Physics.DiffusionSNR.immse_gaussian_capacity",
        "Formal.Physics.DiffusionSNR.schedule_discretize_err",
    ],
    "formal/Formal/Geometry/TriangleClosure.lean": [
        "Formal.Geometry.TriangleClosure.cayley_menger_3pt_heron",
        "Formal.Geometry.TriangleClosure.gram_tetrahedron_vol_sq",
        "Formal.Geometry.TriangleClosure.triangle_slack_closure",
        "Formal.Geometry.TriangleClosure.pair_mult_expressivity",
        "Formal.Geometry.TriangleClosure.interface_rigidity_edge",
    ],
    "formal/Formal/Stats/LoRAMerge.lean": [
        "Formal.Stats.LoRAMerge.lora_rank_param_budget",
        "Formal.Stats.LoRAMerge.task_arith_interference",
        "Formal.Stats.LoRAMerge.ortho_task_zero_interf",
        "Formal.Stats.LoRAMerge.svd_trunc_frob_spectral",
        "Formal.Stats.LoRAMerge.sign_conflict_ties_loss",
    ],
    "formal/Formal/Physics/LyapunovCtrl.lean": [
        "Formal.Physics.LyapunovCtrl.lyapunov_exp_contract",
        "Formal.Physics.LyapunovCtrl.iss_disturbance_tube",
        "Formal.Physics.LyapunovCtrl.lqr_bellman_riccati_opt",
        "Formal.Physics.LyapunovCtrl.actuator_sat_roa_wall",
        "Formal.Physics.LyapunovCtrl.deadzone_chatter_bound",
    ],
    "formal/Formal/Geometry/MarkerEpipolar.lean": [
        "Formal.Geometry.MarkerEpipolar.edge_length_perturb",
        "Formal.Geometry.MarkerEpipolar.constellation_ident",
        "Formal.Geometry.MarkerEpipolar.altitude_orient_wall",
        "Formal.Geometry.MarkerEpipolar.epipolar_ghost_ceil",
        "Formal.Geometry.MarkerEpipolar.third_view_reproj_lb",
    ],
    "formal/Formal/Physics/ThrustIntercept.lean": [
        "Formal.Physics.ThrustIntercept.thrust_tilt_pareto",
        "Formal.Physics.ThrustIntercept.slew_miss_penalty",
        "Formal.Physics.ThrustIntercept.hover_sprint_twr",
        "Formal.Physics.ThrustIntercept.ceiling_suction_wall",
        "Formal.Physics.ThrustIntercept.tilted_inflow_cone",
    ],
    "formal/Formal/Stats/AssignOcclusion.lean": [
        "Formal.Stats.AssignOcclusion.hungarian_zero_swap",
        "Formal.Stats.AssignOcclusion.gaussian_swap_bound",
        "Formal.Stats.AssignOcclusion.spectral_collision_sep",
        "Formal.Stats.AssignOcclusion.safe_occlusion_kmax",
        "Formal.Stats.AssignOcclusion.occlusion_abort_opt",
    ],
    "formal/Formal/Geometry/FunnelDocking.lean": [
        "Formal.Geometry.FunnelDocking.friction_jamming_wall",
        "Formal.Geometry.FunnelDocking.ballistic_rim_capture",
        "Formal.Geometry.FunnelDocking.inelastic_bounce_ceil",
        "Formal.Geometry.FunnelDocking.magnetic_pull_in_rad",
        "Formal.Geometry.FunnelDocking.funnel_depth_tradeoff",
    ],
    "formal/Formal/Stats/BradleyTerry.lean": [
        "Formal.Stats.BradleyTerry.bt_transitivity_odds",
        "Formal.Stats.BradleyTerry.intransitive_cycle_wall",
        "Formal.Stats.BradleyTerry.bt_nll_strict_convex",
        "Formal.Stats.BradleyTerry.elo_sample_complexity",
        "Formal.Stats.BradleyTerry.elo_kfactor_drift",
    ],
    "formal/Formal/Stats/LeaderboardFit.lean": [
        "Formal.Stats.LeaderboardFit.cv_pub_inv_var_opt",
        "Formal.Stats.LeaderboardFit.public_private_shakeup",
        "Formal.Stats.LeaderboardFit.adaptive_probe_ceil",
        "Formal.Stats.LeaderboardFit.oof_leakage_bias_lb",
        "Formal.Stats.LeaderboardFit.ladder_step_budget",
    ],
    "formal/Formal/Stats/ProperScoring.lean": [
        "Formal.Stats.ProperScoring.brier_calib_refine",
        "Formal.Stats.ProperScoring.log_loss_strict_prop",
        "Formal.Stats.ProperScoring.eps_clip_regret_ceil",
        "Formal.Stats.ProperScoring.ece_brier_sandwich",
        "Formal.Stats.ProperScoring.temp_scale_rank_invar",
    ],
    "formal/Formal/Stats/EnsembleBlend.lean": [
        "Formal.Stats.EnsembleBlend.krogh_vedelsby_id",
        "Formal.Stats.EnsembleBlend.equicorr_var_floor",
        "Formal.Stats.EnsembleBlend.weak_uncorr_improves",
        "Formal.Stats.EnsembleBlend.prob_blend_beats_avg",
        "Formal.Stats.EnsembleBlend.neg_weight_var_blowup",
    ],
    "formal/Formal/Stats/MoERouting.lean": [
        "Formal.Stats.MoERouting.moe_aux_load_balance",
        "Formal.Stats.MoERouting.moe_capacity_drop_lb",
        "Formal.Stats.MoERouting.moe_sparse_flops_ratio",
        "Formal.Stats.MoERouting.moe_collapse_renyi_lb",
        "Formal.Stats.MoERouting.topk_renorm_tv_exact",
    ],
    "formal/Formal/Stats/SpecDecode.lean": [
        "Formal.Stats.SpecDecode.spec_rejection_lossless",
        "Formal.Stats.SpecDecode.spec_accept_tv_identity",
        "Formal.Stats.SpecDecode.spec_expected_tokens",
        "Formal.Stats.SpecDecode.spec_speedup_crossover",
        "Formal.Stats.SpecDecode.spec_draft_gain_rule",
    ],
    "formal/Formal/Physics/SSMStability.lean": [
        "Formal.Physics.SSMStability.zoh_vs_euler_stab",
        "Formal.Physics.SSMStability.bilinear_tustin_stab",
        "Formal.Physics.SSMStability.ssm_bibo_l1_gain",
        "Formal.Physics.SSMStability.ssm_memory_horizon",
        "Formal.Physics.SSMStability.ssm_state_rank_floor",
    ],
    "formal/Formal/Geometry/WelchSuperpos.lean": [
        "Formal.Geometry.WelchSuperpos.welch_coherence_lb",
        "Formal.Geometry.WelchSuperpos.spark_coherence_wall",
        "Formal.Geometry.WelchSuperpos.superpos_readout_err",
        "Formal.Geometry.WelchSuperpos.simplex_welch_tight",
        "Formal.Geometry.WelchSuperpos.sae_coherence_cap",
    ],
    "formal/Formal/Physics/FlowMatching.lean": [
        "Formal.Physics.FlowMatching.benamou_brenier_action",
        "Formal.Physics.FlowMatching.rectified_flow_drop",
        "Formal.Physics.FlowMatching.euler_straight_exact",
        "Formal.Physics.FlowMatching.ot_monotone_coupling",
        "Formal.Physics.FlowMatching.cfm_fm_obj_equiv",
    ],
    "formal/Formal/Biophysics/PKCompartment.lean": [
        "Formal.Biophysics.PKCompartment.multidose_ss_exact",
        "Formal.Biophysics.PKCompartment.loading_dose_ss",
        "Formal.Biophysics.PKCompartment.therapeutic_tau_wall",
        "Formal.Biophysics.PKCompartment.half_life_attainment",
        "Formal.Biophysics.PKCompartment.clearance_auc_invar",
    ],
    "formal/Formal/Stats/HessianQuant.lean": [
        "Formal.Stats.HessianQuant.diag_hess_quant_ceil",
        "Formal.Stats.HessianQuant.gptq_schur_compensate",
        "Formal.Stats.HessianQuant.bit_alloc_waterfill",
        "Formal.Stats.HessianQuant.outlier_range_blowup",
        "Formal.Stats.HessianQuant.group_quant_var_drop",
    ],
    "formal/Formal/Stats/MCTSSearch.lean": [
        "Formal.Stats.MCTSSearch.ucb_subopt_pull_cap",
        "Formal.Stats.MCTSSearch.ucb_regret_decomp",
        "Formal.Stats.MCTSSearch.alpha_beta_pruning_ok",
        "Formal.Stats.MCTSSearch.rollout_discount_tail",
        "Formal.Stats.MCTSSearch.verifier_bayes_lift",
    ],
    "formal/Formal/Geometry/POCSProject.lean": [
        "Formal.Geometry.POCSProject.fejer_proj_contraction",
        "Formal.Geometry.POCSProject.friedrichs_alt_proj",
        "Formal.Geometry.POCSProject.infeasible_pocs_gap",
        "Formal.Geometry.POCSProject.proj_nonexpansive",
        "Formal.Geometry.POCSProject.relaxed_pocs_rate",
    ],
    "formal/Formal/Physics/SymplecticMD.lean": [
        "Formal.Physics.SymplecticMD.euler_energy_blowup",
        "Formal.Physics.SymplecticMD.verlet_symplectic_det",
        "Formal.Physics.SymplecticMD.verlet_shadow_invar",
        "Formal.Physics.SymplecticMD.verlet_stab_cutoff",
        "Formal.Physics.SymplecticMD.langevin_fdt_balance",
    ],
    "formal/Formal/Biophysics/GlycanShield.lean": [
        "Formal.Biophysics.GlycanShield.probe_radius_area",
        "Formal.Biophysics.GlycanShield.glycan_cone_solid",
        "Formal.Biophysics.GlycanShield.multi_glycan_floor",
        "Formal.Biophysics.GlycanShield.steric_probe_wall",
        "Formal.Biophysics.GlycanShield.solv_bsa_monotone",
    ],
    "formal/Formal/Biophysics/EnzymeBioavail.lean": [
        "Formal.Biophysics.EnzymeBioavail.cheng_prusoff_comp",
        "Formal.Biophysics.EnzymeBioavail.uncomp_ic50_shift",
        "Formal.Biophysics.EnzymeBioavail.comp_uncomp_cross",
        "Formal.Biophysics.EnzymeBioavail.oral_bioavail_cap",
        "Formal.Biophysics.EnzymeBioavail.hepatic_extract",
    ],
    "formal/Formal/Stats/MSACovariation.lean": [
        "Formal.Stats.MSACovariation.neff_cluster_bounds",
        "Formal.Stats.MSACovariation.markov_partial_zero",
        "Formal.Stats.MSACovariation.schur_precision_id",
        "Formal.Stats.MSACovariation.corr_variance_floor",
        "Formal.Stats.MSACovariation.transitive_ppv_drop",
    ],
    "formal/Formal/Biophysics/LoopEntropy.lean": [
        "Formal.Biophysics.LoopEntropy.jacobson_loop_mono",
        "Formal.Biophysics.LoopEntropy.cyclize_ddg_gain",
        "Formal.Biophysics.LoopEntropy.gibbs_helm_max_temp",
        "Formal.Biophysics.LoopEntropy.cold_denat_concavity",
        "Formal.Biophysics.LoopEntropy.tm_linear_shift",
    ],
    "formal/Formal/Physics/DebyeHuckel.lean": [
        "Formal.Physics.DebyeHuckel.yukawa_screen_strict",
        "Formal.Physics.DebyeHuckel.debye_len_inv_sqrt",
        "Formal.Physics.DebyeHuckel.cutoff_trunc_bound",
        "Formal.Physics.DebyeHuckel.salt_binding_atten",
        "Formal.Physics.DebyeHuckel.manning_condens_wall",
    ],
    "formal/Formal/Biophysics/TuringFisher.lean": [
        "Formal.Biophysics.TuringFisher.homog_stab_trace_det",
        "Formal.Biophysics.TuringFisher.equal_diff_no_turing",
        "Formal.Biophysics.TuringFisher.turing_onset_thresh",
        "Formal.Biophysics.TuringFisher.turing_crit_wavenum",
        "Formal.Biophysics.TuringFisher.fisher_kpp_min_speed",
    ],
    "formal/Formal/Physics/BluffDisk.lean": [
        "Formal.Physics.BluffDisk.newton_term_velocity",
        "Formal.Physics.BluffDisk.finite_disk_decay",
        "Formal.Physics.BluffDisk.finite_disk_envelope",
        "Formal.Physics.BluffDisk.reynolds_crossover",
        "Formal.Physics.BluffDisk.duct_tilt_aperture",
    ],
    "formal/Formal/Physics/AcousticStealth.lean": [
        "Formal.Physics.AcousticStealth.spherical_inv_dist",
        "Formal.Physics.AcousticStealth.startle_horizon_eq",
        "Formal.Physics.AcousticStealth.stealth_race_zero",
        "Formal.Physics.AcousticStealth.evasive_disp_exact",
        "Formal.Physics.AcousticStealth.dipole_sixth_power",
    ],
    "formal/Formal/Physics/BatterySag.lean": [
        "Formal.Physics.BatterySag.max_power_transfer",
        "Formal.Physics.BatterySag.elec_efficiency_law",
        "Formal.Physics.BatterySag.thrust_sag_collapse",
        "Formal.Physics.BatterySag.peukert_cap_decay",
        "Formal.Physics.BatterySag.sprint_hover_trade",
    ],
    "formal/Formal/Physics/OpticalStrobe.lean": [
        "Formal.Physics.OpticalStrobe.gaussian_bloom_rad",
        "Formal.Physics.OpticalStrobe.tdm_zero_bloom",
        "Formal.Physics.OpticalStrobe.strobe_snr_boost",
        "Formal.Physics.OpticalStrobe.darkfield_contrast",
        "Formal.Physics.OpticalStrobe.motion_blur_ceil",
    ],
    "formal/Formal/Geometry/TapePebble.lean": [
        "Formal.Geometry.TapePebble.strahler_binary_tree",
        "Formal.Geometry.TapePebble.cut_live_mem_floor",
        "Formal.Geometry.TapePebble.cut_glue_invariance",
        "Formal.Geometry.TapePebble.griewank_sqrt_trade",
        "Formal.Geometry.TapePebble.copy_discard_slots",
    ],
    "formal/Formal/Stats/NoiseScaling.lean": [
        "Formal.Stats.NoiseScaling.three_axis_err_floor",
        "Formal.Stats.NoiseScaling.ridge_df_monotone",
        "Formal.Stats.NoiseScaling.mallows_cp_identity",
        "Formal.Stats.NoiseScaling.chinchilla_amgm_opt",
        "Formal.Stats.NoiseScaling.noise_overfit_regime",
    ],
    "formal/Formal/Stats/FloatRoundOdd.lean": [
        "Formal.Stats.FloatRoundOdd.sterbenz_exact_diff",
        "Formal.Stats.FloatRoundOdd.round_odd_no_tie",
        "Formal.Stats.FloatRoundOdd.quant_argmax_margin",
        "Formal.Stats.FloatRoundOdd.nearest_half_ulp",
        "Formal.Stats.FloatRoundOdd.cancel_cond_blowup",
    ],
    "formal/Formal/Stats/NoisyBisect.lean": [
        "Formal.Stats.NoisyBisect.bisect_query_lower",
        "Formal.Stats.NoisyBisect.noisy_bisect_union",
        "Formal.Stats.NoisyBisect.log_wealth_quad_lb",
        "Formal.Stats.NoisyBisect.eprocess_sample_lb",
        "Formal.Stats.NoisyBisect.exposure_bonferroni",
    ],
    "formal/Formal/Geometry/SubspaceAngle.lean": [
        "Formal.Geometry.SubspaceAngle.proj_frob_principal",
        "Formal.Geometry.SubspaceAngle.two_donor_min_norm",
        "Formal.Geometry.SubspaceAngle.mahalanobis_invar",
        "Formal.Geometry.SubspaceAngle.ortho_donor_resid",
        "Formal.Geometry.SubspaceAngle.collinear_blowup",
    ],
    "formal/Formal/Geometry/LLLLattice.lean": [
        "Formal.Geometry.LLLLattice.lovasz_2d_bound",
        "Formal.Geometry.LLLLattice.lll_approx_factor",
        "Formal.Geometry.LLLLattice.hadamard_gs_vol",
        "Formal.Geometry.LLLLattice.gauss_2d_minkowski",
        "Formal.Geometry.LLLLattice.lovasz_swap_drop",
    ],
    "formal/Formal/Stats/AdditionChain.lean": [
        "Formal.Stats.AdditionChain.chain_doubling_cap",
        "Formal.Stats.AdditionChain.chain_log2_floor",
        "Formal.Stats.AdditionChain.binary_method_ceil",
        "Formal.Stats.AdditionChain.non_pow2_extra_step",
        "Formal.Stats.AdditionChain.slp_degree_doubling",
    ],
    "formal/Formal/Stats/LagrangeDual.lean": [
        "Formal.Stats.LagrangeDual.weak_duality_exact",
        "Formal.Stats.LagrangeDual.comp_slack_cert",
        "Formal.Stats.LagrangeDual.bnb_prune_sound",
        "Formal.Stats.LagrangeDual.polyak_step_contract",
        "Formal.Stats.LagrangeDual.dual_concavity_bound",
    ],
    "formal/Formal/Stats/MarketImpact.lean": [
        "Formal.Stats.MarketImpact.newsvendor_fractile",
        "Formal.Stats.MarketImpact.cournot_nash_dissip",
        "Formal.Stats.MarketImpact.twap_quad_impact_opt",
        "Formal.Stats.MarketImpact.zero_salvage_loss",
        "Formal.Stats.MarketImpact.kelly_log_growth_opt",
    ],
    "formal/Formal/Stats/NashMinimax.lean": [
        "Formal.Stats.NashMinimax.weak_minimax_ineq",
        "Formal.Stats.NashMinimax.rps_nash_exploit",
        "Formal.Stats.NashMinimax.two_by_two_saddle",
        "Formal.Stats.NashMinimax.nash_exploit_nonneg",
        "Formal.Stats.NashMinimax.kl_lyapunov_zero_sum",
    ],
    "formal/Formal/Stats/CRNVariance.lean": [
        "Formal.Stats.CRNVariance.crn_paired_variance",
        "Formal.Stats.CRNVariance.antithetic_var_drop",
        "Formal.Stats.CRNVariance.seat_swap_unbiased",
        "Formal.Stats.CRNVariance.stratified_var_drop",
        "Formal.Stats.CRNVariance.rng_desync_penalty",
    ],
    "formal/Formal/Physics/AnytimeLockstep.lean": [
        "Formal.Physics.AnytimeLockstep.lockstep_grid_lag",
        "Formal.Physics.AnytimeLockstep.anytime_opt_stop",
        "Formal.Physics.AnytimeLockstep.clamped_score_lip",
        "Formal.Physics.AnytimeLockstep.portfolio_avg_gap",
        "Formal.Physics.AnytimeLockstep.episode_time_alloc",
    ],
    "formal/Formal/Stats/LedoitWolf.lean": [
        "Formal.Stats.LedoitWolf.lw_opt_shrinkage",
        "Formal.Stats.LedoitWolf.shrink_cond_contract",
        "Formal.Stats.LedoitWolf.sample_cov_rank_wall",
        "Formal.Stats.LedoitWolf.marchenko_pastur_cond",
        "Formal.Stats.LedoitWolf.reg_lda_snr_floor",
    ],
    "formal/Formal/Stats/ChernoffStein.lean": [
        "Formal.Stats.ChernoffStein.neyman_pearson_opt",
        "Formal.Stats.ChernoffStein.chernoff_t_ceiling",
        "Formal.Stats.ChernoffStein.product_exp_decay",
        "Formal.Stats.ChernoffStein.min_doc_len_floor",
        "Formal.Stats.ChernoffStein.multiclass_union_exp",
    ],
    "formal/Formal/Stats/JamesStein.lean": [
        "Formal.Stats.JamesStein.emp_bayes_opt_shrink",
        "Formal.Stats.JamesStein.pos_part_dominates",
        "Formal.Stats.JamesStein.stein_dim3_dominance",
        "Formal.Stats.JamesStein.target_encode_mse",
        "Formal.Stats.JamesStein.hier_prior_pooling",
    ],
    "formal/Formal/Stats/FanoLeCam.lean": [
        "Formal.Stats.FanoLeCam.lecam_two_point_lb",
        "Formal.Stats.FanoLeCam.lecam_pinsker_kl",
        "Formal.Stats.FanoLeCam.fano_sym_error_lb",
        "Formal.Stats.FanoLeCam.assouad_hypercube_lb",
        "Formal.Stats.FanoLeCam.kl_tensor_sample_wall",
    ],
    "formal/Formal/Stats/SmoothPLOpt.lean": [
        "Formal.Stats.SmoothPLOpt.smooth_descent_opt",
        "Formal.Stats.SmoothPLOpt.pl_geom_convergence",
        "Formal.Stats.SmoothPLOpt.quad_step_instab",
        "Formal.Stats.SmoothPLOpt.cond_iter_floor",
        "Formal.Stats.SmoothPLOpt.nesterov_accel_rate",
    ],
    "formal/Formal/Stats/OnlineConvex.lean": [
        "Formal.Stats.OnlineConvex.ogd_regret_telescope",
        "Formal.Stats.OnlineConvex.ogd_opt_stepsize",
        "Formal.Stats.OnlineConvex.proj_ogd_preserve",
        "Formal.Stats.OnlineConvex.adagrad_telescope",
        "Formal.Stats.OnlineConvex.strong_conv_step",
    ],
    "formal/Formal/Stats/RenyiDP.lean": [
        "Formal.Stats.RenyiDP.gaussian_rdp_exact",
        "Formal.Stats.RenyiDP.rdp_additive_comp",
        "Formal.Stats.RenyiDP.rdp_to_dp_opt_alpha",
        "Formal.Stats.RenyiDP.privacy_utility_var",
        "Formal.Stats.RenyiDP.rdp_postproc_mono",
    ],
    "formal/Formal/Stats/FedCompress.lean": [
        "Formal.Stats.FedCompress.topk_contraction",
        "Formal.Stats.FedCompress.unbiased_parallel_var",
        "Formal.Stats.FedCompress.client_drift_decomp",
        "Formal.Stats.FedCompress.error_feedback_decay",
        "Formal.Stats.FedCompress.comm_comp_pareto",
    ],
    "formal/Formal/Stats/CodingBounds.lean": [
        "Formal.Stats.CodingBounds.singleton_bound",
        "Formal.Stats.CodingBounds.plotkin_binary_bound",
        "Formal.Stats.CodingBounds.hamming_sphere_pack",
        "Formal.Stats.CodingBounds.gilbert_varshamov_lb",
        "Formal.Stats.CodingBounds.unique_decode_radius",
    ],
    "formal/Formal/Stats/MarkovMixing.lean": [
        "Formal.Stats.MarkovMixing.l2_spectral_contract",
        "Formal.Stats.MarkovMixing.tv_l2_cauchy_schwarz",
        "Formal.Stats.MarkovMixing.mixing_time_ceiling",
        "Formal.Stats.MarkovMixing.two_state_lazy_gap",
        "Formal.Stats.MarkovMixing.cheeger_relax_bound",
    ],
    "formal/Formal/Geometry/SparseNSP.lean": [
        "Formal.Geometry.SparseNSP.nsp_unique_recovery",
        "Formal.Geometry.SparseNSP.robust_nsp_l1_stab",
        "Formal.Geometry.SparseNSP.rip_two_sided_sand",
        "Formal.Geometry.SparseNSP.l1_l2_sparsity_cap",
        "Formal.Geometry.SparseNSP.min_meas_2s_floor",
    ],
    "formal/Formal/Stats/QueueTraffic.lean": [
        "Formal.Stats.QueueTraffic.littles_law_stab",
        "Formal.Stats.QueueTraffic.pk_md1_vs_mm1_half",
        "Formal.Stats.QueueTraffic.heavy_traffic_blow",
        "Formal.Stats.QueueTraffic.kingman_gg1_mono",
        "Formal.Stats.QueueTraffic.pooling_wait_drop",
    ],
    "formal/Formal/Physics/InfoThermo.lean": [
        "Formal.Physics.InfoThermo.landauer_erasure_lb",
        "Formal.Physics.InfoThermo.carnot_clausius_cap",
        "Formal.Physics.InfoThermo.curzon_ahlborn_maxp",
        "Formal.Physics.InfoThermo.sagawa_ueda_work_cap",
        "Formal.Physics.InfoThermo.maxwell_demon_cycle",
    ],
    "formal/Formal/Physics/QuantumBounds.lean": [
        "Formal.Physics.QuantumBounds.schrodinger_robertson",
        "Formal.Physics.QuantumBounds.fuchs_van_de_graaf",
        "Formal.Physics.QuantumBounds.heisenberg_vs_sql",
        "Formal.Physics.QuantumBounds.no_cloning_overlap",
        "Formal.Physics.QuantumBounds.depolar_fidelity",
    ],
    "formal/Formal/Stats/ContrastiveInfo.lean": [
        "Formal.Stats.ContrastiveInfo.infonce_logk_cap",
        "Formal.Stats.ContrastiveInfo.align_unif_decomp",
        "Formal.Stats.ContrastiveInfo.ewc_pareto_opt",
        "Formal.Stats.ContrastiveInfo.kv_cache_logit_err",
        "Formal.Stats.ContrastiveInfo.attn_sink_floor",
    ],
}
FAMILIES = "formal/Formal/ICG/EvenFamilies.lean"

AXIOMS = "[propext, Classical.choice, Quot.sound]"


def family_theorems(records):
    names = []
    for r in _even(records):
        a, b = r["order"][0][1], r["order"][1][1]
        names.append(f"Solved.ICG.Families.energy_{a}_{b}")
        names += [
            f"Solved.ICG.Families.energy_{a}_{b}_at_{p}"
            for p in sorted(map(int, r["result"]["small_primes"]))
        ]
    return names


def multi_theorems(records):
    names = []
    for r in records:
        if r["result"]["kind"] != "two-symbolic":
            continue
        for region, key in (("lt", "p<q"), ("gt", "p>q")):
            if r["result"][key]["certificate"] == "exact" or region == "gt":
                names.append(f"Solved.ICG.Multi.Families.energy_{multi_label(r['order'])}_{region}")
    return names


MULTI_FAMILIES = "formal/Formal/ICG/MultiFamilies.lean"


def registry(records):
    """The theorem registry of the Mathlib project: exactly the theorems the audit covers."""
    modules = [{"file": f, "theorems": names} for f, names in GENERAL.items()]
    modules.append({"file": FAMILIES, "theorems": family_theorems(records)})
    modules.append({"file": MULTI_FAMILIES, "theorems": multi_theorems(records)})
    return {
        "toolchain": "leanprover/lean4:v4.34.1",
        "project": "formal",
        "audit": "formal/FormalTests/Axioms.lean",
        "scope": (
            "Kernel-checked Lean 4.34.1 / Mathlib theorems across integral circulant graph energy "
            "certificates (with H. Dong's ai4math-results bridge), mathematical statistics "
            "(certification, ranking envelopes, threshold screening, portfolio bounds, variational "
            "Goodhart theory, active experimental design, distribution shift, weighted conformal "
            "prediction, consensus scoring, reliability attenuation, and anytime-valid e-values), "
            "geometry (spherical separation, Pareto scalarization, hypervolume, and rigid-body "
            "Procrustes/dRMSD alignment), mathematical biophysics (Hopfield barriers, nonequilibrium "
            "response, kinetic proofreading, Wyman pH linkage, preorganization, MWC/KNF/EAM allostery, "
            "epistasis Fourier landscapes, and multi-drug resistance), and statistical physics "
            "(Jarzynski/BAR free-energy perturbation, Feynman-Kac/SMC steering, and discrete-time "
            "thermodynamic uncertainty relations). The audit file fails the build unless each "
            "registered theorem depends only on propext, Classical.choice and Quot.sound."
        ),
        "modules": modules,
    }


def render_registry(records):
    return json.dumps(registry(records), indent=2, ensure_ascii=False) + "\n"


def render_axioms(records):
    """A test file that fails to build unless every theorem rests on the standard axioms only."""
    names = [n for module in registry(records)["modules"] for n in module["theorems"]]
    out = """\
import Formal

/-!
# Axiom audit for the energy certificates

Generated by `python -m scripts.lean_icg_families`; do not edit by hand. `#guard_msgs` fails the
build unless each theorem depends on exactly the standard axioms `propext`, `Classical.choice`
and `Quot.sound`: no `sorryAx`, and no `Lean.ofReduceBool` from `native_decide`.
-/
"""
    for name in names:
        out += f"""
/-- info: '{name}' depends on axioms: {AXIOMS} -/
#guard_msgs in
#print axioms {name}
"""
    return out


def axioms_from(path):
    return render_axioms(json.loads(Path(path).read_text()))


def registry_from(path):
    return render_registry(json.loads(Path(path).read_text()))


# --- the results table of results/icg-energy-even-orders/PROOF.md ----------------------------

TABLE_BEGIN = "<!-- BEGIN GENERATED TABLE -->"
TABLE_END = "<!-- END GENERATED TABLE -->"


def _divisor_text(c, e):
    """2^c p^e in LaTeX, e.g. 4p^{2}."""
    two = "" if c == 0 else str(2**c)
    prime = "" if e == 0 else "p" if e == 1 else f"p^{{{e}}}"
    return two + prime or "1"


def _math_set(items):
    return "$\\{" + ",".join(items) + "\\}$"


def _poly_text(coeffs):
    """A polynomial in p in LaTeX, highest degree first."""
    terms = []
    for i, c in reversed(list(enumerate(coeffs))):
        if c == 0:
            continue
        mono = "" if i == 0 else "p" if i == 1 else f"p^{{{i}}}"
        body = str(abs(c)) if i == 0 else mono if abs(c) == 1 else f"{abs(c)}{mono}"
        terms.append(("-" if c < 0 else "+", body))
    out = ("-" if terms[0][0] == "-" else "") + terms[0][1]
    for sign, body in terms[1:]:
        out += f"{sign}{body}"
    return out


def render_table(records):
    rows = [
        TABLE_BEGIN,
        "",
        "| Order | Primes | Maximal energy | Maximising divisor sets | Lean theorem |",
        "|---|---|---|---|---|",
    ]
    for r in _even(records):
        cert = family_certificate(r)
        a, b = cert["a"], cert["b"]
        order = ("2" if a == 1 else f"2^{{{a}}}") + ("p" if b == 1 else f"p^{{{b}}}")
        sets = "; ".join(
            _math_set(_divisor_text(c, e) for c, e in sorted(cs, key=lambda t: (t[1], t[0])))
            for cs in cert["cells"]
        )
        rows.append(
            f"| ${order}$ | $p\\ge{cert['p0']}$ | ${_poly_text(cert['energy'])}$ | {sets} "
            f"| `energy_{a}_{b}` |"
        )
        for small in small_prime_certificates(r):
            p = small["p"]
            n = 2 ** small["a"] * p ** small["b"]
            sets = "; ".join(
                _math_set(map(str, sorted(2**c * p**e for c, e in cs))) for cs in small["cells"]
            )
            rows.append(
                f"| ${n}$ | $p={p}$ | ${small['energy']}$ | {sets} | `energy_{a}_{b}_at_{p}` |"
            )
    rows.extend(["", TABLE_END])
    return "\n".join(rows)


def update_table(text, records):
    if text.count(TABLE_BEGIN) != 1 or text.count(TABLE_END) != 1:
        raise ValueError("the manuscript needs exactly one generated table")
    start, end = text.index(TABLE_BEGIN), text.index(TABLE_END) + len(TABLE_END)
    return text[:start] + render_table(records) + text[end:]


def table_from(path, manuscript):
    return update_table(Path(manuscript).read_text(), json.loads(Path(path).read_text()))


# --- multi-prime orders on a region (Formal/ICG/MultiPacked.lean) ----------------------------


def badd(P, Q):
    """BPoly.add: rowwise UPoly.add, the shorter list padded with empty rows."""
    n = max(len(P), len(Q))
    return [padd(P[i] if i < len(P) else [], Q[i] if i < len(Q) else []) for i in range(n)]


def bscale(c, P):
    return [pscale(c, row) for row in P]


def bmul_lin(c0, c1, c2, P):
    """BPoly.mulLin: (c0 + c1 x + c2 y) * P."""
    return badd(bscale(c0, P), badd(bscale(c1, [[]] + P), bscale(c2, [[0] + row for row in P])))


def bcompose(f, c0, c1, c2):
    """BPoly.compose: f(c0 + c1 x + c2 y)."""
    if not f:
        return []
    return badd([[f[0]]], bmul_lin(c0, c1, c2, bcompose(f[1:], c0, c1, c2)))


def bmul(P, Q):
    """BPoly.mul: mul (A :: P) Q = add (Q.map (UPoly.mul A)) (mulX (mul P Q))."""
    if not P:
        return []
    return badd([pmul(P[0], row) for row in Q], [[]] + bmul(P[1:], Q))


def bsubst(E, s1, s2):
    """BPoly.subst: E(s1, s2) for affine forms s = (c0, c1, c2)."""
    if not E:
        return []
    return badd(bcompose(E[0], *s2), bmul_lin(*s1, bsubst(E[1:], s1, s2)))


def bcoeff(P, i, j):
    return P[i][j] if i < len(P) and j < len(P[i]) else 0


def bflat(Dx, Dy, P):
    return [bcoeff(P, d // Dy, d % Dy) for d in range(Dx * Dy)]


def beval(P, x, y):
    return sum(peval(row, y) * x**i for i, row in enumerate(P))


def mixed_dec(a, e):
    """Box.dec: little-endian mixed-radix digits with radices a_i + 1."""
    out = []
    for ai in a:
        out.append(e % (ai + 1))
        e //= ai + 1
    return out


def mixed_enc(a, x):
    code, stride = 0, 1
    for ai, xi in zip(a, x):
        code += xi * stride
        stride *= ai + 1
    return code


class MultiShape:
    """Shape: exponents, slots (0 fixed, 1 = p, 2 = q), fixed primes, affine forms."""

    def __init__(self, factors, s1, s2):
        self.a = [e for _, e in factors]
        self.slot = [1 if r == "p" else 2 if r == "q" else 0 for r, _ in factors]
        self.fixed = [r if isinstance(r, int) else 0 for r, _ in factors]
        self.s1, self.s2 = s1, s2
        self.size = 1
        for ai in self.a:
            self.size *= ai + 1

    def factor(self, u, c, i):
        t = tent_p(self.a[i], u[i], c[i])
        if self.slot[i] == 1:
            return bcompose(t, *self.s1)
        if self.slot[i] == 2:
            return bcompose(t, *self.s2)
        return [[peval(t, self.fixed[i])]]

    def cell(self, e, kc):
        u, c = mixed_dec(self.a, e), mixed_dec(self.a, kc)
        out = [[1]]
        for i in reversed(range(len(self.a))):
            out = bmul(self.factor(u, c, i), out)
        return out


def regions(p0):
    """The two regions of the Python certificates: (name, sigma_p, sigma_q)."""
    return [("lt", (p0, 1, 0), (p0 + 2, 1, 1)), ("gt", (p0 + 2, 1, 1), (p0, 0, 1))]


def search_tables(tables, target, order, m, D):
    """Nodes and unpruned leaves of `bnbP` on flat tables (cell -> m entries of D coefficients)."""
    suffix_s = [[[0] * D for _ in range(m)]]
    suffix_lo = [[[0] * D for _ in range(m)]]
    for kc in reversed(order):
        prev_s, prev_lo = suffix_s[0], suffix_lo[0]
        suffix_s.insert(0, [[s + t for s, t in zip(prev_s[e], tables[kc][e])] for e in range(m)])
        suffix_lo.insert(
            0, [[lo + min(t, 0) for lo, t in zip(prev_lo[e], tables[kc][e])] for e in range(m)]
        )
    nodes, leaves = 0, []

    def passes(depth, acc):
        z = list(target)
        for e in range(m):
            for d in range(D):
                a_ed = acc[e][d]
                z[d] += a_ed + suffix_lo[depth][e][d] - max(2 * a_ed + suffix_s[depth][e][d], 0)
        return z[0] > 0 and all(v >= 0 for v in z)

    def go(depth, path, acc):
        nonlocal nodes
        nodes += 1
        if passes(depth, acc):
            return
        if depth == len(order):
            leaves.append(path)
            return
        kc = order[depth]
        go(depth + 1, path, acc)
        row = tables[kc]
        go(depth + 1, path | 1 << kc, [[x + y for x, y in zip(acc[e], row[e])] for e in range(m)])

    go(0, 0, [[0] * D for _ in range(m)])
    return nodes, leaves


def _multi_orders(shape):
    cells = list(range(shape.size - 1))
    out = {"natural": cells, "reverse": cells[::-1]}
    for lead in range(len(shape.a)):
        name = f"coordinate {lead} first"
        out[name] = sorted(
            cells,
            key=lambda kc: (-mixed_dec(shape.a, kc)[lead], [-v for v in mixed_dec(shape.a, kc)]),
        )
    return out


def multi_certificate(record, region_name):
    """Lean data for certifyM: one two-symbolic family on one region ("lt": p < q, "gt": p > q)."""
    result = record["result"]
    p0 = result["smallest_symbolic_prime"]
    name, s1, s2 = next(r for r in regions(p0) if r[0] == region_name)
    data = result["p<q" if name == "lt" else "p>q"]
    if data["certificate"] != "exact":
        raise ValueError("only exact region certificates are supported here")
    shape = MultiShape(record["order"], s1, s2)
    N = shape.size
    cells = [[shape.cell(e, kc) for e in range(N)] for kc in range(N - 1)]
    deg = {}
    for i, j, c in data["energy"]:
        deg[(i, j)] = deg.get((i, j), 0) + c
    E = [
        [deg.get((i, j), 0) for j in range(1 + max(j for _, j in deg))]
        for i in range(1 + max(i for i, _ in deg))
    ]
    tgt = bsubst(E, s1, s2)
    Dx = max([len(P) for row in cells for P in row] + [len(tgt)])
    Dy = max([len(r) for row in cells for P in row for r in P] + [len(r) for r in tgt])
    D = Dx * Dy
    tables = [[bflat(Dx, Dy, P) for P in row] for row in cells]
    target = bflat(Dx, Dy, tgt)
    masks = []
    for divisor_set in data["maximisers"]:
        mask = [False] * (N - 1)
        for c in divisor_set:
            mask[mixed_enc(shape.a, c)] = True
        masks.append(mask)
    expected = sorted(sum(1 << k for k, bit in enumerate(mk) if bit) for mk in masks)
    best = None
    for oname, order in _multi_orders(shape).items():
        nodes, leaves = search_tables(tables, target, order, N, D)
        if sorted(leaves) != expected:
            raise ValueError(f"unpruned leaves differ from the maximisers ({oname})")
        if best is None or nodes < best[0]:
            best = (nodes, oname, order)
    nodes, oname, order = best
    total = sum(abs(c) for kc in order for f in tables[kc] for c in f)
    tail = sum(abs(c) for c in target)
    w = (4 * N * total + tail).bit_length() + 1
    return {
        "order": record["order"],
        "region": name,
        "p0": p0,
        "shape": shape,
        "w": w,
        "Dx": Dx,
        "Dy": Dy,
        "E": E,
        "ks": order,
        "order_name": oname,
        "nodes": nodes,
        "masks": masks,
        "cells": data["maximisers"],
    }


def multi_label(order):
    """A Lean-identifier label for an order, e.g. 2_p2_q for 2 p^2 q, 6_p_q for 6pq."""
    fixed = 1
    parts = []
    for r, e in order:
        if isinstance(r, int):
            fixed *= r**e
        else:
            parts.append(r if e == 1 else f"{r}{e}")
    return "_".join([str(fixed)] + parts)


def _lean_vec(xs):
    return "![" + ", ".join(map(str, xs)) + "]"


def render_multi_cert(cert):
    s = cert["shape"]
    label = multi_label(cert["order"]) + "_" + cert["region"]
    region = (
        f"p ≥ {cert['p0']}, q ≥ p + 2" if cert["region"] == "lt" else f"q ≥ {cert['p0']}, p ≥ q + 2"
    )
    E = "[" + ", ".join(_lean_list(map(str, row)) for row in cert["E"]) + "]"
    return f"""\
/-- The order `{multi_label(cert["order"]).replace("_", " ")}` on the region `{region}`. -/
def shape_{label} : Shape {len(s.a)} :=
  ⟨{_lean_vec(s.a)}, {_lean_vec(s.slot)}, {_lean_vec(s.fixed)}, ⟨{s.s1[0]}, {s.s1[1]}, {s.s1[2]}⟩,
    ⟨{s.s2[0]}, {s.s2[1]}, {s.s2[2]}⟩⟩

/-- The certificate for `{label}` ({cert["nodes"]} search nodes). -/
theorem cert_{label} : certifyM shape_{label} {cert["w"]} {cert["Dx"]} {cert["Dy"]} {E}
    {_lean_list(map(str, cert["ks"]))}
    {_lean_bools(cert["masks"][0])}
    {_lean_list(_lean_bools(mk) for mk in cert["masks"][1:])} = true := by
  decide +kernel

"""


def _factor_text(r, e, real=False):
    base = f"({r} : ℝ)" if real and not isinstance(r, int) else str(r)
    return base if e == 1 else f"{base} ^ {e}"


def _order_text(order):
    return " * ".join(_factor_text(r, e) for r, e in order)


def _cell_text(order, cell):
    parts = [_factor_text(r, c) for (r, _), c in zip(order, cell) if c]
    return " * ".join(parts) if parts else "1"


def _bivariate_text(E):
    terms = []
    for i, row in enumerate(E):
        for j, c in enumerate(row):
            if c == 0:
                continue
            mono = " * ".join(
                [
                    m
                    for m in (
                        _factor_text("p", i, True) if i else "",
                        _factor_text("q", j, True) if j else "",
                    )
                    if m
                ]
            )
            body = str(abs(c)) if not mono else (mono if abs(c) == 1 else f"{abs(c)} * {mono}")
            terms.append(("-" if c < 0 else "+", body))
    out = ("-" if terms[0][0] == "-" else "") + terms[0][1]
    for sign, body in terms[1:]:
        out += f" {sign} {body}"
    return out


def render_multi_theorem(cert):
    order, region, p0 = cert["order"], cert["region"], cert["p0"]
    label = multi_label(order) + "_" + region
    shape = f"shape_{label}"
    n = _order_text(order)
    energy = _bivariate_text(cert["E"])
    E = "[" + ", ".join(_lean_list(map(str, row)) for row in cert["E"]) + "]"
    big = [r for r, _ in order if isinstance(r, int) and r >= p0]
    if region == "lt":
        hyps = f"(hp0 : {p0} ≤ p) (hpq : p < q)"
        gap = "have hgap : p + 2 ≤ q := add_two_le_of_lt hp hq (by omega) (by omega) hpq"
        lemma = "energy_le_lt"
        where = f"`{p0} ≤ p < q`"
    else:
        hyps = f"(hq0 : {p0} ≤ q) (hqp : q < p)"
        gap = "have hgap : q + 2 ≤ p := add_two_le_of_lt hq hp (by omega) (by omega) hqp"
        lemma = "energy_le_gt"
        where = f"`{p0} ≤ q < p`"
    extra = "".join(f" (hp{f} : p ≠ {f}) (hq{f} : q ≠ {f})" for f in big)
    region_arg = "hp0" if region == "lt" else "hq0"
    sets, haves, names = [], "", []
    for j, (mask, cells) in enumerate(zip(cert["masks"], cert["cells"])):
        coded = sorted(cells, key=lambda c: mixed_enc(cert["shape"].a, c))
        codes = [mixed_enc(cert["shape"].a, c) for c in coded]
        text = "{" + ", ".join(_cell_text(order, c) for c in coded) + "}"
        sets.append(f"S = {text}")
        names.append(f"h{j}")
        haves += f"""\
  have h{j} : divsOfMask (rOf {shape} p q) {shape}.a {_lean_bools(mask)} =
      {text} := by
    rw [divsOfMask, show List.filter (bit {_lean_bools(mask)})
      (List.range (size {shape}.a - 1)) = {_lean_list(map(str, codes))} from rfl]
    simp [pw, rOf, {shape}, Fin.prod_univ_succ, dec, stride, rad] <;> ring_nf
"""
    docsets = ", ".join(
        "`{"
        + ", ".join(
            _cell_text(order, c) for c in sorted(cs, key=lambda c: mixed_enc(cert["shape"].a, c))
        )
        + "}`"
        for cs in cert["cells"]
    )
    graph = f"ICGBridge.energy (ICGBridge.icgAdj ({n}) S) (ICGBridge.icgAdj_isHermitian _ _)"
    return f"""\
/-- **`n = {n}`, {where}.** For all primes `p, q` with {where} and every set `S` of proper divisors
of `n`, the energy of `ICG(n, S)` is at most `{energy}`, with equality exactly for {docsets}. -/
theorem energy_{label} {{p q : ℕ}} (hp : p.Prime) (hq : q.Prime) {hyps}{extra}
    {{S : Finset ℕ}} (hS : S ⊆ ({n}).properDivisors) :
    {graph} ≤
        {energy} ∧
      ({graph} =
          {energy} ↔ {" ∨ ".join(sets)}) := by
  {gap}
  have hn : pw (rOf {shape} p q) {shape}.a = {n} := by
    simp [pw, rOf, {shape}, Fin.prod_univ_succ]; ring
  have hr : Primes (rOf {shape} p q) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [rOf, {shape}] <;> first | assumption | norm_num
    · fin_cases i <;> fin_cases j <;> simp [rOf, {shape}] at hij ⊢ <;> omega
  have h := {lemma} cert_{label} rfl rfl {region_arg} hgap hr (S := S) (by rw [hn]; exact hS)
  rw [hn] at h
  have hE : ((BPoly.eval {E} (p : ℤ) (q : ℤ) : ℤ) : ℝ) =
      {energy} := by
    simp only [BPoly.eval_cons, BPoly.eval_nil, UPoly.eval_cons, UPoly.eval_nil]; push_cast; ring
  rw [hE] at h
{haves}  simpa only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    {", ".join(names)}] using h

"""


MULTI_HEADER = """\
import Formal.ICG.MultiMax

/-!
# Maximal energy of multi-prime `ICG(n, S)`: kernel-checked region certificates

Generated by `python -m scripts.lean_icg_families` from `checks/expected/icg-families.json`;
do not edit by hand. Each certificate covers one order with two symbolic primes `p, q` on one
region, `p ≥ p₀, q ≥ p + 2` (`lt`) or `q ≥ p₀, p ≥ q + 2` (`gt`); `energy_le_of_certifyM` turns
it into a statement about graph energy at every pair of distinct primes in the region.
-/

namespace Solved.ICG.Multi.Families

open Solved.Cert Solved.ICG.Multi

-- Every maximiser set is identified by the same script, `simp <;> ring_nf`; `ring_nf` is only
-- needed when a divisor has several fixed prime factors, so these three style lints are off here.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

"""


def render_multi(records):
    body = ""
    for r in records:
        if r["result"]["kind"] != "two-symbolic":
            continue
        for region in ("lt", "gt"):
            key = "p<q" if region == "lt" else "p>q"
            if r["result"][key]["certificate"] != "exact":
                if region == "gt":
                    cert = max_certificate(r)
                    body += render_max_cert(cert) + render_max_theorem(cert)
                continue
            cert = multi_certificate(r, region)
            body += render_multi_cert(cert) + render_multi_theorem(cert)
    return MULTI_HEADER + body + "end Solved.ICG.Multi.Families\n"


def multi_from(path):
    return render_multi(json.loads(Path(path).read_text()))


def _math_bivariate(E):
    terms = []
    for i, row in enumerate(E):
        for j, c in enumerate(row):
            if c == 0:
                continue
            mono = ("p" if i == 1 else f"p^{{{i}}}" if i else "") + (
                "q" if j == 1 else f"q^{{{j}}}" if j else ""
            )
            body = str(abs(c)) if not mono else (mono if abs(c) == 1 else f"{abs(c)}{mono}")
            terms.append((i + j, i, "-" if c < 0 else "+", body))
    terms.sort(key=lambda t: (-t[0], -t[1]))
    out = ("-" if terms[0][2] == "-" else "") + terms[0][3]
    for _, _, sign, body in terms[1:]:
        out += f"{sign}{body}"
    return out


def _math_cell(order, cell):
    fixed, sym = 1, ""
    for (r, _), c in zip(order, cell):
        if not c:
            continue
        if isinstance(r, int):
            fixed *= r**c
        else:
            sym += r if c == 1 else f"{r}^{{{c}}}"
    return (str(fixed) if fixed != 1 or not sym else "") + sym


def _math_order(order):
    fixed, sym = 1, ""
    for r, e in order:
        if isinstance(r, int):
            fixed *= r**e
        else:
            sym += r if e == 1 else f"{r}^{{{e}}}"
    return (str(fixed) if fixed != 1 else "") + sym


MULTI_TABLE_BEGIN = "<!-- BEGIN GENERATED MULTI TABLE -->"
MULTI_TABLE_END = "<!-- END GENERATED MULTI TABLE -->"


def render_multi_table(records):
    rows = [
        MULTI_TABLE_BEGIN,
        "",
        "| Order | Primes | Maximal energy | Maximising divisor sets | Lean theorem |",
        "|---|---|---|---|---|",
    ]
    for r in records:
        if r["result"]["kind"] != "two-symbolic":
            continue
        for region, key in (("lt", "p<q"), ("gt", "p>q")):
            if r["result"][key]["certificate"] != "exact":
                if region == "gt":
                    rows.append(_max_table_row(max_certificate(r)))
                continue
            cert = multi_certificate(r, region)
            order = cert["order"]
            big = [f for f, _ in order if isinstance(f, int) and f >= cert["p0"]]
            rng = f"{cert['p0']}\\le p<q" if region == "lt" else f"{cert['p0']}\\le q<p"
            if big:
                rng += ",\\ p,q\\notin\\{" + ",".join(map(str, big)) + "\\}"
            sets = "; ".join(
                _math_set(
                    _math_cell(order, c)
                    for c in sorted(cs, key=lambda c: mixed_enc(cert["shape"].a, c))
                )
                for cs in cert["cells"]
            )
            label = multi_label(order) + "_" + region
            rows.append(
                f"| ${_math_order(order)}$ | ${rng}$ | ${_math_bivariate(cert['E'])}$ | {sets} "
                f"| `energy_{label}` |"
            )
    rows.extend(["", MULTI_TABLE_END])
    return "\n".join(rows)


def _max_table_row(cert):
    order = cert["order"]
    names = [f"E_{j + 1}" for j in range(len(cert["Es"]))]
    sets = "; ".join(
        _math_set(
            _math_cell(order, c) for c in sorted(cs, key=lambda c: mixed_enc(cert["shape"].a, c))
        )
        + f" with ${name}={_math_bivariate(E)}$"
        for name, cs, E in zip(names, cert["cells"], cert["Es"])
    )
    label = multi_label(order) + "_gt"
    return (
        f"| ${_math_order(order)}$ | ${cert['p0']}\\le q<p$ | $\\max\\{{{','.join(names)}\\}}$ "
        f"| {sets} | `energy_{label}` |"
    )


def update_multi_table(text, records):
    if text.count(MULTI_TABLE_BEGIN) != 1 or text.count(MULTI_TABLE_END) != 1:
        raise ValueError("the manuscript needs exactly one generated multi-prime table")
    start = text.index(MULTI_TABLE_BEGIN)
    end = text.index(MULTI_TABLE_END) + len(MULTI_TABLE_END)
    return text[:start] + render_multi_table(records) + text[end:]


def multi_table_from(path, manuscript):
    return update_multi_table(Path(manuscript).read_text(), json.loads(Path(path).read_text()))


# --- regions with several candidate maximisers (Formal/ICG/MultiMax.lean) -------------------

MIX_GRID = 8


def _poly_rows(terms):
    deg = {}
    for i, j, c in terms:
        deg[(i, j)] = deg.get((i, j), 0) + c
    return [
        [deg.get((i, j), 0) for j in range(1 + max(j for _, j in deg))]
        for i in range(1 + max(i for i, _ in deg))
    ]


def max_certificate(record):
    """Lean data for certifyMax: a two-symbolic family on p > q with candidate maximisers."""
    result = record["result"]
    data = result["p>q"]
    if data["certificate"] != "maximum-of-candidates":
        raise ValueError("not a maximum-of-candidates region")
    p0 = result["smallest_symbolic_prime"]
    _, s1, s2 = next(r for r in regions(p0) if r[0] == "gt")
    shape = MultiShape(record["order"], s1, s2)
    N = shape.size
    cells = [[shape.cell(e, kc) for e in range(N)] for kc in range(N - 1)]
    Es = [_poly_rows(t) for t in data["candidate_energies"]]
    tgs = [bsubst(E, s1, s2) for E in Es]
    Dx = max([len(P) for row in cells for P in row] + [len(t) for t in tgs])
    Dy = max([len(r) for row in cells for P in row for r in P] + [len(r) for t in tgs for r in t])
    D = Dx * Dy
    tables = [[bflat(Dx, Dy, P) for P in row] for row in cells]
    flat_t = [bflat(Dx, Dy, t) for t in tgs]
    masks = []
    for divisor_set in data["candidates"]:
        mask = [False] * (N - 1)
        for c in divisor_set:
            mask[mixed_enc(shape.a, c)] = True
        masks.append(mask)
    codes = {sum(1 << k for k, bit in enumerate(mk) if bit) for mk in masks}
    order = list(range(N - 1))
    k = len(Es)
    mixes = [[MIX_GRID if a == i else 0 for a in range(k)] for i in range(k)]
    mixes += [
        [t if a == i else MIX_GRID - t if a == j else 0 for a in range(k)]
        for i in range(k)
        for j in range(i + 1, k)
        for t in range(1, MIX_GRID)
    ]
    best = None
    for i0 in range(k):
        nodes, leaves = search_tables(tables, flat_t[i0], order, N, D)
        if not codes <= set(leaves):
            raise ValueError("a candidate was pruned")
        resid = sorted(L for L in leaves if L not in codes)
        if best is None or (len(resid), nodes) < (len(best[1]), best[2]):
            best = (i0, resid, nodes)
    i0, resid, nodes = best
    residuals = []
    for L in resid:
        acc = [[0] * D for _ in range(N)]
        for kc in range(N - 1):
            if L >> kc & 1:
                acc = [[x + y for x, y in zip(acc[e], tables[kc][e])] for e in range(N)]
        bound = [MIX_GRID * sum(abs(acc[e][d]) for e in range(N)) for d in range(D)]
        for m in mixes:
            z = [sum(m[a] * flat_t[a][d] for a in range(k)) - bound[d] for d in range(D)]
            if z[0] > 0 and all(v >= 0 for v in z):
                residuals.append(([bool(L >> kc & 1) for kc in range(N - 1)], m))
                break
        else:
            raise ValueError("a residual mask has no mixture certificate")
    total = sum(abs(c) for kc in order for f in tables[kc] for c in f)
    w = (4 * N * total + sum(abs(c) for c in flat_t[i0])).bit_length() + 1
    return {
        "order": record["order"],
        "p0": p0,
        "shape": shape,
        "w": w,
        "Dx": Dx,
        "Dy": Dy,
        "Es": Es,
        "i0": i0,
        "ks": order,
        "nodes": nodes,
        "masks": masks,
        "cells": data["candidates"],
        "residuals": residuals,
    }


def render_max_cert(cert):
    s = cert["shape"]
    label = multi_label(cert["order"]) + "_gt"
    Es = (
        "["
        + ", ".join("[" + ", ".join(_lean_list(map(str, r)) for r in E) + "]" for E in cert["Es"])
        + "]"
    )
    resid = _lean_list(
        f"({_lean_bools(L)}, {_lean_list(map(str, m))})" for L, m in cert["residuals"]
    )
    return f"""\
/-- The order `{multi_label(cert["order"]).replace("_", " ")}` on the region `q ≥ {cert["p0"]}, p ≥ q + 2`,
where the maximiser depends on the primes. -/
def shape_{label} : Shape {len(s.a)} :=
  ⟨{_lean_vec(s.a)}, {_lean_vec(s.slot)}, {_lean_vec(s.fixed)}, ⟨{s.s1[0]}, {s.s1[1]}, {s.s1[2]}⟩,
    ⟨{s.s2[0]}, {s.s2[1]}, {s.s2[2]}⟩⟩

/-- The certificate for `{label}` ({cert["nodes"]} search nodes, {len(cert["residuals"])} residual masks). -/
theorem cert_{label} : certifyMax shape_{label} {cert["w"]} {cert["Dx"]} {cert["Dy"]} {MIX_GRID}
    {Es} {cert["i0"]}
    {_lean_list(map(str, cert["ks"]))}
    {_lean_list(_lean_bools(mk) for mk in cert["masks"])}
    {resid} = true := by
  decide +kernel

"""


def render_max_theorem(cert):
    order, p0 = cert["order"], cert["p0"]
    label = multi_label(order) + "_gt"
    shape = f"shape_{label}"
    n = _order_text(order)
    k = len(cert["Es"])
    texts, codes_l = [], []
    for cells in cert["cells"]:
        coded = sorted(cells, key=lambda c: mixed_enc(cert["shape"].a, c))
        codes_l.append([mixed_enc(cert["shape"].a, c) for c in coded])
        texts.append("{" + ", ".join(_cell_text(order, c) for c in coded) + "}")
    energies = [_bivariate_text(E) for E in cert["Es"]]
    graph = f"ICGBridge.energy (ICGBridge.icgAdj ({n}) S) (ICGBridge.icgAdj_isHermitian _ _)"
    big = [r for r, _ in order if isinstance(r, int) and r >= p0]
    extra = "".join(f" (hp{f} : p ≠ {f}) (hq{f} : q ≠ {f})" for f in big)
    claims = [f"(S = {t} → {graph} = {e})" for t, e in zip(texts, energies)]
    others = " → ".join(f"S ≠ {t}" for t in texts)
    below = " ∨ ".join(f"{graph} < {e}" for e in energies)
    docs = "; ".join(
        f"`{t}` with energy `{e.replace('(p : ℝ)', 'p').replace('(q : ℝ)', 'q')}`"
        for t, e in zip(texts, energies)
    )
    haves = ""
    for j, (mask, t, codes, E, e) in enumerate(
        zip(cert["masks"], texts, codes_l, cert["Es"], energies)
    ):
        El = "[" + ", ".join(_lean_list(map(str, r)) for r in E) + "]"
        haves += f"""\
  have h{j} : divsOfMask (rOf {shape} p q) {shape}.a {_lean_bools(mask)} = {t} := by
    rw [divsOfMask, show List.filter (bit {_lean_bools(mask)})
      (List.range (size {shape}.a - 1)) = {_lean_list(map(str, codes))} from rfl]
    simp [pw, rOf, {shape}, Fin.prod_univ_succ, dec, stride, rad] <;> ring_nf
  have e{j} : ((BPoly.eval {El} (p : ℤ) (q : ℤ) : ℤ) : ℝ) = {e} := by
    simp only [BPoly.eval_cons, BPoly.eval_nil, UPoly.eval_cons, UPoly.eval_nil]; push_cast; ring
"""
    parts = []
    for j in range(k):
        parts.append(
            f"fun hS{j} => by\n      have := hc (_, _) (List.mem_iff_getElem.2 ⟨{j}, by decide, rfl⟩)"
            f" (hS{j}.trans h{j}.symm)\n      rwa [e{j}] at this"
        )
    rcases_l = " | ".join("rfl" for _ in range(k))
    nots = " ".join(f"n{j}" for j in range(k))
    ne_cases = "\n".join(f"    · rw [h{j}]; exact n{j}" for j in range(k))

    def disj(j):
        inner = f"(by rwa [e{j}] at hlt)"
        out = inner if j == k - 1 else f"Or.inl {inner}"
        for _ in range(j):
            out = f"Or.inr ({out})"
        return out

    e_cases = "\n".join(f"  · exact {disj(j)}" for j in range(k))
    return f"""\
/-- **`n = {n}`, `{p0} ≤ q < p`.** Here the maximiser depends on the primes. For all primes
`p, q` with `{p0} ≤ q < p` and every set `S` of proper divisors of `n`, the candidates are {docs};
every other `S` has energy below one of these, so the maximal energy is the largest of them. -/
theorem energy_{label} {{p q : ℕ}} (hp : p.Prime) (hq : q.Prime) (hq0 : {p0} ≤ q) (hqp : q < p){extra}
    {{S : Finset ℕ}} (hS : S ⊆ ({n}).properDivisors) :
    {" ∧\n    ".join(claims)} ∧
    ({others} →
      {below}) := by
  have hgap : q + 2 ≤ p := add_two_le_of_lt hq hp (by omega) (by omega) hqp
  have hn : pw (rOf {shape} p q) {shape}.a = {n} := by
    simp [pw, rOf, {shape}, Fin.prod_univ_succ]; ring
  have hr : Primes (rOf {shape} p q) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [rOf, {shape}] <;> first | assumption | norm_num
    · fin_cases i <;> fin_cases j <;> simp [rOf, {shape}] at hij ⊢ <;> omega
  have h := energy_of_certifyMax_gt cert_{label} rfl rfl hq0 hgap hr (S := S) (by rw [hn]; exact hS)
  rw [hn] at h
  obtain ⟨hc, hl⟩ := h
{haves}  refine ⟨{", ".join(parts)}, fun {nots} => ?_⟩
  obtain ⟨E, hE, hlt⟩ := hl fun L hL => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with {rcases_l}
{ne_cases}
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with {rcases_l}
{e_cases}

"""
