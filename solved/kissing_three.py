"""Exact certificate data for a Glazyrin-style proof that the kissing number in dimension 3 is 12.

Glazyrin, "A short solution of the kissing number problem in dimension three" (arXiv:2012.15058),
uses the Delsarte-type certificate

    f(t) = c0 + c1 P1(t) + c2 P2(t) + c3 P3(t) + c4 P4(t) + c5 P5(t) + c9 P9(t),   all c_k >= 0,

(`P_k` the Legendre polynomial) and shows `sum_j f(<x_i, x_j>) <= B` for every point `x_i` of a
kissing configuration, whence `c0 N^2 <= sum_{i,j} f <= B N` and `N <= B / c0 < 13`.

The paper's remark warns that rounding its coefficients to eight digits broke the equalities
`f(1) = 1`, `f(-1) = 0.23`.  Those equalities are not needed: only `B / c0 < 13` is.  This module
keeps the paper's eight-digit `c1..c9`, lowers `c0` to `0.09464` (a uniform downward shift of `f`
by `1.87e-5`, which makes `f <= 0` on the non-cap range with an honest margin) and takes
`B = 1.2303`.  Every inequality below is then re-derived in exact rational arithmetic.

Proof architecture (formalized in Lean as far as it goes, see `KissingTwelve*.lean`).  Fix a
configuration point `x`; write `tau = -<x, y>` for the other points `y`, so `tau <= ...`.

* `f <= 0` on `[-0.70711, 1/2]` (certificate `NONCAP`): points with `<x,y> >= -1/sqrt 2` contribute
  nothing positive.
* The remaining points lie in the open cap `tau > 1/sqrt 2 > 0.7071`; at most three fit in it.
* One cap point: `g(tau) := f(-tau) <= R := B - f(1)` on `[0.7071, 1]` (certificate `ONE`).
* Two cap points: the Gram determinant of the projections orthogonal to `x` gives
  `tau1^2 - tau1 tau2 + tau2^2 <= 3/4`; with `g` increasing on `[0.7071, 0.966]` a one-dimensional
  grid (`TWO_GRID`) gives `g(tau1) + g(tau2) <= R`.
* Three cap points: the Gram determinant gives `Q := sum tau_i^2 - (sum tau_i)^2/4 <= 1/2`
  (this is `det Gram(x,y,z,w) >= 0` at pairwise inner products `1/2`, shown from the actual,
  smaller, inner products by a monotonicity argument).  A quadratic majorant
  `phi(tau) = alpha + beta tau + gamma tau^2 >= g(tau)` (`MAJORANT`) then gives
  `sum g(tau_i) <= 3 alpha + beta S + gamma (1/2 + S^2/4) <= R` with `S = sum tau_i`.

This differs from the paper in the three-point case: no deformation of configurations is used, only
Gram determinant inequalities, and the margin is `~0.02` instead of a tight case analysis.
Nothing here is trusted by Lean: the Lean files re-check every certificate.
"""

from __future__ import annotations

from fractions import Fraction
from math import comb

F = Fraction

# Legendre coefficients c_k (k = 0, 1, 2, 3, 4, 5, 9).  c1..c9 are Glazyrin's rounded values; c0 is
# lowered from 0.09465869.
COEFFS: dict[int, Fraction] = {
    0: F(9464, 100000),
    1: F(17273741, 10**8),
    2: F(33128438, 10**8),
    3: F(17275228, 10**8),
    4: F(18905584, 10**8),
    5: F(334265, 10**8),
    9: F(3616728, 10**8),
}
B = F(12303, 10000)  # local bound: sum_j f(<x_i, x_j>) <= B

LO = F(7071, 10000)  # 1/sqrt 2 > LO
LO_NEG = F(-70711, 100000)  # -1/sqrt 2 > LO_NEG  (0.70711^2 > 1/2)
HI_TWO = F(966, 1000)  # in the two-point case both tau <= HI_TWO

Poly = list  # coefficient list, low degree first, entries Fraction


def padd(p: Poly, q: Poly) -> Poly:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else F(0)) + (q[i] if i < len(q) else F(0)) for i in range(n)]


def pscale(p: Poly, c: Fraction) -> Poly:
    return [c * a for a in p]


def pmul(p: Poly, q: Poly) -> Poly:
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def peval(p: Poly, x: Fraction) -> Fraction:
    r = F(0)
    for a in reversed(p):
        r = r * x + a
    return r


def pderiv(p: Poly) -> Poly:
    return [i * p[i] for i in range(1, len(p))] or [F(0)]


def pneg_arg(p: Poly) -> Poly:
    """p(-x)."""
    return [a if i % 2 == 0 else -a for i, a in enumerate(p)]


def legendre(k: int) -> Poly:
    """Legendre polynomial P_k by Bonnet's recurrence, exact."""
    p0, p1 = [F(1)], [F(0), F(1)]
    if k == 0:
        return p0
    for n in range(1, k):
        a = pmul([F(0), F(2 * n + 1, n + 1)], p1)
        b = pscale(p0, F(n, n + 1))
        p0, p1 = p1, padd(a, pscale(b, F(-1)))
    return p1


def f_poly(coeffs: dict[int, Fraction] | None = None) -> Poly:
    coeffs = COEFFS if coeffs is None else coeffs
    out: Poly = [F(0)]
    for k, c in coeffs.items():
        out = padd(out, pscale(legendre(k), c))
    return out


def f_at_one(coeffs: dict[int, Fraction] | None = None) -> Fraction:
    return sum((COEFFS if coeffs is None else coeffs).values(), F(0))  # P_k(1) = 1


def R_bound() -> Fraction:
    return B - f_at_one()


def g_poly() -> Poly:
    """g(tau) = f(-tau)."""
    return pneg_arg(f_poly())


# ---------------------------------------------------------------------------------------------
# Bernstein certificates for  p >= 0 on [a, b]
# ---------------------------------------------------------------------------------------------


def bernstein_coeffs(p: Poly, a: Fraction, b: Fraction, n: int | None = None) -> list[Fraction]:
    """Coefficients beta_i with p(x) = sum_i beta_i C(n,i) s^i (1-s)^(n-i), s = (x-a)/(b-a)."""
    n = (len(p) - 1) if n is None else n
    # shift: q(s) = p(a + (b-a) s)
    q: Poly = [F(0)]
    lin = [a, b - a]
    powr: Poly = [F(1)]
    for c in p:
        q = padd(q, pscale(powr, c))
        powr = pmul(powr, lin)
    q = q + [F(0)] * (n + 1 - len(q))
    return [
        sum((F(comb(i, j), comb(n, j)) * q[j] for j in range(i + 1)), F(0)) for i in range(n + 1)
    ]


def positive_cert(
    p: Poly, a: Fraction, b: Fraction, depth: int = 14
) -> list[tuple[Fraction, Fraction]]:
    """Subintervals covering [a, b] on each of which all Bernstein coefficients of `p` are >= 0."""
    beta = bernstein_coeffs(p, a, b)
    if all(c >= 0 for c in beta):
        return [(a, b)]
    if depth == 0:
        raise ValueError(f"no Bernstein certificate on [{a}, {b}]")
    m = (a + b) / 2
    return positive_cert(p, a, m, depth - 1) + positive_cert(p, m, b, depth - 1)


def verify_cert(p: Poly, a: Fraction, b: Fraction, ivs: list[tuple[Fraction, Fraction]]) -> bool:
    """Independent check: the intervals tile [a, b] and every Bernstein coefficient is >= 0."""
    if not ivs or ivs[0][0] != a or ivs[-1][1] != b:
        return False
    if any(ivs[i][1] != ivs[i + 1][0] for i in range(len(ivs) - 1)):
        return False
    return all(a_ < b_ and all(c >= 0 for c in bernstein_coeffs(p, a_, b_)) for a_, b_ in ivs)


# ---------------------------------------------------------------------------------------------
# The inequalities
# ---------------------------------------------------------------------------------------------


def noncap_poly() -> Poly:
    """-f(t): nonnegative on [LO_NEG, 1/2] (f <= 0 for points outside the cap)."""
    return pscale(f_poly(), F(-1))


def one_poly() -> Poly:
    """R - g(tau): nonnegative on [LO, 1]."""
    return padd([R_bound()], pscale(g_poly(), F(-1)))


def gprime_poly() -> Poly:
    """g'(tau): nonnegative on [LO, HI_TWO] (g increasing)."""
    return pderiv(g_poly())


# quadratic majorant phi(tau) = alpha + beta tau + gamma tau^2 >= g on [LO, 1]
BETA = F(-9, 5)
GAMMA = F(8, 5)
ALPHA = F(4730, 10000)


def majorant_poly() -> Poly:
    return padd([ALPHA, BETA, GAMMA], pscale(g_poly(), F(-1)))


S_LO = 3 * LO
S_HI = F(245, 100)  # > sqrt 6


def three_value(S: Fraction) -> Fraction:
    """3 alpha + beta S + gamma (1/2 + S^2/4): the bound for sum g(tau_i) when sum tau_i = S."""
    return 3 * ALPHA + BETA * S + GAMMA * (F(1, 2) + S * S / 4)


def q2(x: Fraction, y: Fraction) -> Fraction:
    return x * x - x * y + y * y


def two_grid(n: int = 40) -> list[tuple[Fraction, Fraction, Fraction]]:
    """Rows (a_k, a_{k+1}, c_k): for tau1 in [a_k, a_{k+1}] the constraint q2 <= 3/4 forces
    tau2 <= c_k; the row certifies g(a_{k+1}) + g(c_k) <= R."""
    from math import sqrt

    nodes = [LO + (HI_TWO - LO) * F(k, n) for k in range(n + 1)]
    rows = []
    for k in range(n):
        a = nodes[k]
        # smallest rational c (denominator 10^5) with q2(a, c) >= 3/4, capped at HI_TWO
        c = F(int(((float(a) + sqrt(3 - 3 * float(a) ** 2)) / 2) * 10**5) - 3, 10**5)
        while q2(a, c) < F(3, 4):
            c += F(1, 10**5)
        c = min(c, HI_TWO)
        rows.append((a, nodes[k + 1], c))
    return rows


def verify_all() -> dict[str, object]:
    """Exact check of every numeric claim; raises on failure and returns summary numbers."""
    gp = g_poly()
    R = R_bound()
    out: dict[str, object] = {}
    # arithmetic of the final bound
    out["N_bound"] = B / COEFFS[0]
    assert B / COEFFS[0] < 13
    assert all(c > 0 for c in COEFFS.values())
    out["R"] = R
    # f <= 0 off the cap
    ivs = positive_cert(noncap_poly(), LO_NEG, F(1, 2))
    assert verify_cert(noncap_poly(), LO_NEG, F(1, 2), ivs)
    out["noncap_intervals"] = len(ivs)
    # one cap point
    ivs = positive_cert(one_poly(), LO, F(1))
    assert verify_cert(one_poly(), LO, F(1), ivs)
    out["one_intervals"] = len(ivs)
    # monotone g
    ivs = positive_cert(gprime_poly(), LO, HI_TWO)
    assert verify_cert(gprime_poly(), LO, HI_TWO, ivs)
    out["gprime_intervals"] = len(ivs)
    # two points
    worst = F(-1)
    for a, b, c in two_grid():
        assert q2(a, c) >= F(3, 4) and c <= HI_TWO
        v = peval(gp, b) + peval(gp, c)
        assert v <= R, (a, b, c, float(v))
        worst = max(worst, v)
    out["two_worst"] = worst
    # the cap boundary: with tau2 >= LO, q2 <= 3/4 forces tau1 <= HI_TWO
    assert q2(HI_TWO, LO) > F(3, 4) and q2(LO, HI_TWO) > F(3, 4)
    # three points
    ivs = positive_cert(majorant_poly(), LO, F(1))
    assert verify_cert(majorant_poly(), LO, F(1), ivs)
    out["majorant_intervals"] = len(ivs)
    assert GAMMA >= 0
    assert S_HI**2 > 6
    out["three_ends"] = (three_value(S_LO), three_value(S_HI))
    assert three_value(S_LO) <= R and three_value(S_HI) <= R
    return out


# ---------------------------------------------------------------------------------------------
# Lean emitter: formal/Formal/Geometry/Kissing/KissingTwelveNumeric.lean
# ---------------------------------------------------------------------------------------------


def lq(c: Fraction) -> str:
    """A Lean real literal for a rational."""
    if c.denominator == 1:
        return f"({c.numerator} : ℝ)" if c >= 0 else f"(-{-c.numerator} : ℝ)"
    return f"({c.numerator} / {c.denominator} : ℝ)"


def lpoly(p: Poly, v: str) -> str:
    terms = [f"{lq(c)} * {v} ^ {i}" for i, c in enumerate(p) if c != 0]
    return " + ".join(terms) if terms else "0"


def bern_expr(beta: list[Fraction], a: Fraction, b: Fraction, u: str, w: str) -> str:
    n = len(beta) - 1
    scale = (b - a) ** n
    parts = []
    for i, c in enumerate(beta):
        co = c * comb(n, i) / scale
        parts.append(f"{lq(co)} * {u} ^ {i} * {w} ^ {n - i}")
    return " + ".join(parts)


FF_UNFOLD = "ff, leg1, leg2, leg3, leg4, leg5, leg9"


def emit_interval_lemma(name: str, p: Poly, a: Fraction, b: Fraction, expr: str) -> str:
    """`0 <= expr` on [a, b] where expr (in the variable x) equals the polynomial `p`."""
    beta = bernstein_coeffs(p, a, b)
    assert all(c >= 0 for c in beta)
    bern = bern_expr(beta, a, b, "u", "w")
    bern_x = bern_expr(beta, a, b, "(x - " + _par(a) + ")", "(" + _par(b) + " - x)")
    return (
        f"theorem {name} (x : ℝ) (h1 : {lq(a)} ≤ x) (h2 : x ≤ {lq(b)}) : 0 ≤ {expr} := by\n"
        f"  have hu : 0 ≤ x - {lq(a)} := by linarith\n"
        f"  have hw : 0 ≤ {lq(b)} - x := by linarith\n"
        f"  have key : ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → 0 ≤ {bern} := by\n"
        f"    intro u w hu hw\n    positivity\n"
        f"  have e : {expr} = {bern_x} := by\n"
        f"    try simp only [{FF_UNFOLD}]\n    ring\n"
        f"  rw [e]\n  exact key _ _ hu hw\n"
    )


def _par(c: Fraction) -> str:
    return lq(c)


def emit_chain(
    name: str, parts: str, ivs: list[tuple[Fraction, Fraction]], a: Fraction, b: Fraction, expr: str
) -> str:
    """Glue the interval lemmas `parts_i` into `name` on [a, b]."""
    lines = [f"theorem {name} (x : ℝ) (h1 : {lq(a)} ≤ x) (h2 : x ≤ {lq(b)}) : 0 ≤ {expr} := by"]
    indent = "  "
    for i, (lo, hi) in enumerate(ivs):
        if i == len(ivs) - 1:
            lines.append(f"{indent}exact {parts}_{i} x h1 h2")
        else:
            lines.append(f"{indent}rcases le_total x {lq(hi)} with h | h")
            lines.append(f"{indent}· exact {parts}_{i} x h1 h")
            lines.append(f"{indent}have h1 := h")
    return "\n".join(lines) + "\n"


def emit_poly_ineq(name: str, p: Poly, a: Fraction, b: Fraction, expr: str) -> str:
    ivs = positive_cert(p, a, b)
    assert verify_cert(p, a, b, ivs)
    out = [emit_interval_lemma(f"{name}_{i}", p, lo, hi, expr) for i, (lo, hi) in enumerate(ivs)]
    out.append(emit_chain(name, name, ivs, a, b, expr))
    return "\n".join(out)


def render_numeric() -> str:
    R = R_bound()
    gp = g_poly()
    head = f"""import Mathlib
import Formal.Geometry.Kissing.KissingTwelveDelsarte

/-!
# Stage 2 of the kissing number 12 in dimension 3: rational certificates (generated)

Generated by `python -m scripts.lean_kissing_three` (solved/kissing_three.py).  Do not edit by hand.
Every polynomial inequality for the certificate `ff` is re-proved here from a Bernstein
representation (`ring` identity plus `positivity`); the generator is not trusted.

With `g(τ) = ff(-τ)` and `R = {R}`:
* `ff_nonpos`   : `ff t ≤ 0` for `-0.70711 ≤ t ≤ 1/2` (points outside the cap);
* `ff_one`      : `g(τ) ≤ R` for `τ ∈ [0.7071, 1]`   (one cap point);
* `gg_mono`     : `g` is monotone on `[0.7071, 0.966]`;
* `two_pt`      : `τ₁² - τ₁τ₂ + τ₂² ≤ 3/4` implies `g(τ₁) + g(τ₂) ≤ R`;
* `three_pt`    : `Q(τ) ≤ 1/2` implies `g(τ₁) + g(τ₂) + g(τ₃) ≤ R`.
-/

open Polynomial

namespace Formal.Geometry.Kissing
namespace KissingTwelve

open KissingDelsarte

/-- The bound `R = 12303/10000 - ff 1` for the sum over the cap points. -/
noncomputable def RR : ℝ := {lq(R)}

noncomputable def gP : ℝ[X] := {" + ".join(f"C {lq(c)} * X ^ {i}" for i, c in enumerate(gp) if c != 0)}

theorem ff_neg_eq (x : ℝ) : ff (-x) = gP.eval x := by
  simp only [{FF_UNFOLD}, gP]
  simp
  ring

theorem ff_one_val : ff 1 = {lq(f_at_one())} := by
  simp only [{FF_UNFOLD}]
  norm_num

"""
    parts = [head]
    # 1. f <= 0 off the cap
    parts.append(emit_poly_ineq("noncap_nn", noncap_poly(), LO_NEG, F(1, 2), "-ff x"))
    parts.append(
        f"theorem ff_nonpos (t : ℝ) (h1 : {lq(LO_NEG)} ≤ t) (h2 : t ≤ 1 / 2) : ff t ≤ 0 := by\n"
        f"  have := noncap_nn t h1 h2\n  linarith\n"
    )
    # 2. one cap point
    parts.append(emit_poly_ineq("one_nn", one_poly(), LO, F(1), f"({lq(R)} - ff (-x))"))
    parts.append(
        f"theorem ff_one (x : ℝ) (h1 : {lq(LO)} ≤ x) (h2 : x ≤ 1) : ff (-x) ≤ RR := by\n"
        f"  have := one_nn x h1 h2\n  unfold RR\n  linarith\n"
    )
    # 3. monotonicity of g on [LO, HI_TWO]
    gd = gprime_poly()
    parts.append(emit_poly_ineq("gd_nn", gd, LO, HI_TWO, lpoly(gd, "x")))
    parts.append(
        f"""theorem gg_mono : MonotoneOn (fun x : ℝ => ff (-x)) (Set.Icc {lq(LO)} {lq(HI_TWO)}) := by
  have h : (fun x : ℝ => ff (-x)) = fun x => gP.eval x := by
    funext x
    exact ff_neg_eq x
  rw [h]
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) gP.continuous.continuousOn
    gP.differentiable.differentiableOn
  intro x hx
  simp only [interior_Icc, Set.mem_Ioo] at hx
  rw [Polynomial.deriv]
  have e : gP.derivative.eval x = {lpoly(gd, "x")} := by
    simp [gP, derivative_mul]
    ring
  rw [e]
  exact gd_nn x hx.1.le hx.2.le
"""
    )
    # 4. two points
    parts.append(_emit_two())
    # 5. three points
    parts.append(_emit_three())
    parts.append("end KissingTwelve\nend Formal.Geometry.Kissing\n")
    return "\n".join(parts)


def _emit_two() -> str:
    rows = two_grid()
    out = [
        f"""theorem q_strict {{a c x y : ℝ}} (ha : 7 / 10 ≤ a) (hax : a ≤ x) (hx1 : x ≤ 1) (hc : 7 / 10 ≤ c)
    (hcy : c ≤ y) (hy1 : y ≤ 1) (h : a < x ∨ c < y) :
    a ^ 2 - a * c + c ^ 2 < x ^ 2 - x * y + y ^ 2 := by
  have h1 : a ^ 2 - a * y + y ^ 2 ≤ x ^ 2 - x * y + y ^ 2 := by nlinarith
  have h2 : a ^ 2 - a * c + c ^ 2 ≤ a ^ 2 - a * y + y ^ 2 := by nlinarith
  rcases h with h | h
  · have : a ^ 2 - a * y + y ^ 2 < x ^ 2 - x * y + y ^ 2 := by nlinarith
    linarith
  · have : a ^ 2 - a * c + c ^ 2 < a ^ 2 - a * y + y ^ 2 := by nlinarith
    linarith

theorem two_le_hi {{x y : ℝ}} (_hx : {lq(LO)} ≤ x) (hx1 : x ≤ 1) (hy : {lq(LO)} ≤ y) (hy1 : y ≤ 1)
    (hq : x ^ 2 - x * y + y ^ 2 ≤ 3 / 4) : x ≤ {lq(HI_TWO)} := by
  by_contra h
  push Not at h
  have := q_strict (a := {lq(HI_TWO)}) (c := {lq(LO)}) (x := x) (y := y) (by norm_num) h.le hx1
    (by norm_num) hy hy1 (Or.inl h)
  norm_num at this
  linarith
"""
    ]
    for k, (a, b, c) in enumerate(rows):
        out.append(
            f"""theorem two_cell_{k} {{x y : ℝ}} (h1 : {lq(a)} ≤ x) (h2 : x ≤ {lq(b)}) (hy : {lq(LO)} ≤ y)
    (hy1 : y ≤ 1) (hq : x ^ 2 - x * y + y ^ 2 ≤ 3 / 4) : ff (-x) + ff (-y) ≤ RR := by
  have hyc : y ≤ {lq(c)} := by
    by_contra h
    push Not at h
    have := q_strict (a := {lq(a)}) (c := {lq(c)}) (x := x) (y := y) (by norm_num) h1
      (by linarith) (by norm_num) h.le hy1 (Or.inr h)
    norm_num at this
    linarith
  have m1 : ff (-x) ≤ ff (-{lq(b)}) :=
    gg_mono ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ h2
  have m2 : ff (-y) ≤ ff (-{lq(c)}) :=
    gg_mono ⟨hy, by linarith⟩ ⟨by norm_num, by norm_num⟩ hyc
  have num : ff (-{lq(b)}) + ff (-{lq(c)}) ≤ RR := by
    simp only [RR, {FF_UNFOLD}]
    norm_num
  linarith
"""
        )
    lines = [
        f"theorem two_pt {{x y : ℝ}} (hx : {lq(LO)} ≤ x) (hx1 : x ≤ 1) (hy : {lq(LO)} ≤ y) (hy1 : y ≤ 1)",
        "    (hq : x ^ 2 - x * y + y ^ 2 ≤ 3 / 4) : ff (-x) + ff (-y) ≤ RR := by",
        "  have hxH := two_le_hi hx hx1 hy hy1 hq",
    ]
    for k, (a, b, c) in enumerate(rows):
        if k == len(rows) - 1:
            lines.append(f"  exact two_cell_{k} hx hxH hy hy1 hq")
        else:
            lines.append(f"  rcases le_total x {lq(b)} with h | h")
            lines.append(f"  · exact two_cell_{k} hx h hy hy1 hq")
            lines.append("  replace hx := h")
    out.append("\n".join(lines) + "\n")
    return "\n".join(out)


def _emit_three() -> str:
    mp = majorant_poly()
    expr = f"({lq(ALPHA)} + {lq(BETA)} * x + {lq(GAMMA)} * x ^ 2 - ff (-x))"
    body = emit_poly_ineq("maj_nn", mp, LO, F(1), expr)
    body += f"""
theorem three_pt {{x y z : ℝ}} (hx : {lq(LO)} ≤ x) (hx1 : x ≤ 1) (hy : {lq(LO)} ≤ y) (hy1 : y ≤ 1)
    (hz : {lq(LO)} ≤ z) (hz1 : z ≤ 1)
    (hQ : x ^ 2 + y ^ 2 + z ^ 2 - (x + y + z) ^ 2 / 4 ≤ 1 / 2) :
    ff (-x) + ff (-y) + ff (-z) ≤ RR := by
  have mx := maj_nn x hx hx1
  have my := maj_nn y hy hy1
  have mz := maj_nn z hz hz1
  have hS : x + y + z ≤ {lq(S_HI)} := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have hS' : {lq(S_LO)} ≤ x + y + z := by linarith
  have hsum : ff (-x) + ff (-y) + ff (-z) ≤
      3 * {lq(ALPHA)} + {lq(BETA)} * (x + y + z) + {lq(GAMMA)} * (x ^ 2 + y ^ 2 + z ^ 2) := by
    nlinarith
  have hW : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 / 2 + (x + y + z) ^ 2 / 4 := by linarith
  have hfin : 3 * {lq(ALPHA)} + {lq(BETA)} * (x + y + z) +
      {lq(GAMMA)} * (1 / 2 + (x + y + z) ^ 2 / 4) ≤ RR := by
    unfold RR
    nlinarith [mul_nonneg (sub_nonneg.2 hS) (sub_nonneg.2 hS')]
  nlinarith
"""
    return body
