import Mathlib
import Formal.Geometry.Kissing.KissingDelsarte

/-!
# Stage 3 of the kissing number 12 in dimension 3: geometry of the cap around `-x`

For a unit vector `x` and unit vectors `y` write `t = ⟪x, y⟫`.  A *cap point* is a `y` with
`t < -0.70711` (so `-t > 1/√2`).  Projecting orthogonally to `x`, `ŷ = y - t x` has
`⟪ŷ, ẑ⟫ = ⟪y,z⟫ - t s` and `‖ŷ‖² = 1 - t²`.  Pairs of cap points with `⟪y,z⟫ ≤ 1/2` have strictly
negative projected inner products, and the plane `x^⊥` is two-dimensional.  We prove, with no
deformation argument, exactly the inequalities consumed by the numeric stage:

* `cap_not_four`  : at most three pairwise `≤ 1/2` cap points exist (no four);
* `cap_two`       : `t² - t s + s² ≤ 3/4` for two cap points;
* `cap_three`     : `Q(t, s, r) = t² + s² + r² - (t + s + r)²/4 ≤ 1/2` for three cap points.

The key identity is a Binet-Cauchy / Parseval identity for the plane `x^⊥` (`parseval_coord`).
-/

namespace Formal.Geometry.Kissing
namespace KissingTwelve

open KissingDelsarte

/-- Coordinates of the signed area `⟨v, x × Y⟩`. -/
def delta (x y v : V3) : ℝ :=
  v 0 * (x 1 * y 2 - x 2 * y 1) + v 1 * (x 2 * y 0 - x 0 * y 2) + v 2 * (x 0 * y 1 - x 1 * y 0)

/-- Parseval in the plane `x^⊥` with orthogonal basis `Y, x × Y`. -/
theorem parseval (x y v w : V3) (hx : inner ℝ x x = 1) (hxy : inner ℝ x y = 0)
    (hvx : inner ℝ v x = 0) (hwx : inner ℝ w x = 0) :
    delta x y v * delta x y w =
      inner ℝ y y * inner ℝ v w - inner ℝ v y * inner ℝ w y := by
  simp only [inner3, delta] at *
  have e : (v 0 * (x 1 * y 2 - x 2 * y 1) + v 1 * (x 2 * y 0 - x 0 * y 2) +
        v 2 * (x 0 * y 1 - x 1 * y 0)) *
      (w 0 * (x 1 * y 2 - x 2 * y 1) + w 1 * (x 2 * y 0 - x 0 * y 2) +
        w 2 * (x 0 * y 1 - x 1 * y 0)) =
      (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) *
          ((x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * (y 0 * y 0 + y 1 * y 1 + y 2 * y 2) -
            (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) -
        (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) *
          ((w 0 * x 0 + w 1 * x 1 + w 2 * x 2) * (y 0 * y 0 + y 1 * y 1 + y 2 * y 2) -
            (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2)) +
        (v 0 * y 0 + v 1 * y 1 + v 2 * y 2) *
          ((w 0 * x 0 + w 1 * x 1 + w 2 * x 2) * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) -
            (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2)) := by
    ring
  rw [e, hx, hxy, hvx, hwx]
  ring

/-- Orthogonal projection of `y` to `x^⊥` (for unit `x`). -/
noncomputable def proj (x y : V3) : V3 := y - inner ℝ x y • x

theorem proj_inner_x {x : V3} (hx : ‖x‖ = 1) (y : V3) : inner ℝ (proj x y) x = 0 := by
  have : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  unfold proj
  rw [inner_sub_left, inner_smul_left, this, real_inner_comm x y]
  simp

theorem proj_inner {x : V3} (hx : ‖x‖ = 1) (y z : V3) :
    inner ℝ (proj x y) (proj x z) = inner ℝ y z - inner ℝ x y * inner ℝ x z := by
  have h : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  unfold proj
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h,
    real_inner_comm x y]
  simp

theorem proj_norm_sq {x y : V3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    inner ℝ (proj x y) (proj x y) = 1 - inner ℝ x y ^ 2 := by
  rw [proj_inner hx]
  have : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  rw [this]; ring

/-- Cauchy–Schwarz for projections, in inner-product form. -/
theorem proj_cs {x : V3} (y z : V3) :
    inner ℝ (proj x y) (proj x z) ^ 2 ≤
      inner ℝ (proj x y) (proj x y) * inner ℝ (proj x z) (proj x z) :=
  real_inner_mul_inner_self_le _ _ |>.trans_eq' (by ring)

/-- Threshold: cap points have `t < -70711/100000`; then `t s > 1/2` for two cap points. -/
theorem cap_mul {t s : ℝ} (ht : t < -70711 / 100000) (hs : s < -70711 / 100000) :
    1 / 2 < t * s := by nlinarith

/-- Two cap points: `t² - t s + s² ≤ 3/4`. -/
theorem cap_two {x y z : V3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hyz : inner ℝ y z ≤ 1 / 2) (hty : inner ℝ x y < -70711 / 100000)
    (htz : inner ℝ x z < -70711 / 100000) :
    inner ℝ x y ^ 2 - inner ℝ x y * inner ℝ x z + inner ℝ x z ^ 2 ≤ 3 / 4 := by
  have hcs := proj_cs (x := x) y z
  rw [proj_inner hx, proj_norm_sq hx hy, proj_norm_sq hx hz] at hcs
  have hm := cap_mul hty htz
  have hg : inner ℝ y z - inner ℝ x y * inner ℝ x z < 0 := by linarith
  have hg2 : inner ℝ y z - inner ℝ x y * inner ℝ x z ≤ 1 / 2 - inner ℝ x y * inner ℝ x z := by
    linarith
  have h2 : (inner ℝ x y * inner ℝ x z - 1 / 2) ^ 2 ≤
      (inner ℝ y z - inner ℝ x y * inner ℝ x z) ^ 2 := by nlinarith
  nlinarith

theorem three_alg {σ1 σ2 σ3 h12 h13 h23 m12 m13 m23 : ℝ} (hA : 0 < σ1) (hσ2 : 0 ≤ σ2)
    (hσ3 : 0 ≤ σ3) (hm12 : 0 ≤ m12) (hm13 : 0 ≤ m13) (hm23 : 0 ≤ m23) (hh12 : m12 ≤ h12)
    (hh13 : m13 ≤ h13) (hh23 : m23 ≤ h23)
    (hid : (σ1 * h23 + h12 * h13) ^ 2 = (σ1 * σ2 - h12 ^ 2) * (σ1 * σ3 - h13 ^ 2)) :
    0 ≤ σ1 * σ2 * σ3 - σ2 * m13 ^ 2 - σ3 * m12 ^ 2 - σ1 * m23 ^ 2 - 2 * m12 * m13 * m23 := by
  have hD : σ1 * σ2 * σ3 - σ2 * h13 ^ 2 - σ3 * h12 ^ 2 - σ1 * h23 ^ 2 - 2 * h12 * h13 * h23 = 0 := by
    have : σ1 * (σ1 * σ2 * σ3 - σ2 * h13 ^ 2 - σ3 * h12 ^ 2 - σ1 * h23 ^ 2 -
        2 * h12 * h13 * h23) = 0 := by linear_combination -hid
    exact (mul_eq_zero.1 this).resolve_left hA.ne'
  have e1 : m13 ^ 2 ≤ h13 ^ 2 := pow_le_pow_left₀ hm13 hh13 2
  have e2 : m12 ^ 2 ≤ h12 ^ 2 := pow_le_pow_left₀ hm12 hh12 2
  have e3 : m23 ^ 2 ≤ h23 ^ 2 := pow_le_pow_left₀ hm23 hh23 2
  have e4 : m12 * m13 * m23 ≤ h12 * h13 * h23 := by
    have := mul_le_mul hh12 hh13 hm13 (hm12.trans hh12)
    exact mul_le_mul this hh23 hm23 (mul_nonneg (hm12.trans hh12) (hm13.trans hh13))
  have f1 := mul_le_mul_of_nonneg_left e1 hσ2
  have f2 := mul_le_mul_of_nonneg_left e2 hσ3
  have f3 := mul_le_mul_of_nonneg_left e3 hA.le
  nlinarith

/-- Three cap points: `Q ≤ 1/2`. -/
theorem cap_three {x y z w : V3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hyz : inner ℝ y z ≤ 1 / 2) (hyw : inner ℝ y w ≤ 1 / 2) (hzw : inner ℝ z w ≤ 1 / 2)
    (hty : inner ℝ x y < -70711 / 100000) (htz : inner ℝ x z < -70711 / 100000)
    (htw : inner ℝ x w < -70711 / 100000) :
    inner ℝ x y ^ 2 + inner ℝ x z ^ 2 + inner ℝ x w ^ 2 -
      (inner ℝ x y + inner ℝ x z + inner ℝ x w) ^ 2 / 4 ≤ 1 / 2 := by
  have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  set Y := proj x y with hYdef
  set Z := proj x z with hZdef
  set W := proj x w with hWdef
  have hYx : inner ℝ Y x = 0 := proj_inner_x hx y
  have hZx : inner ℝ Z x = 0 := proj_inner_x hx z
  have hWx : inner ℝ W x = 0 := proj_inner_x hx w
  have hxY : inner ℝ x Y = 0 := by rw [real_inner_comm]; exact hYx
  have pyz : inner ℝ Y Z = inner ℝ y z - inner ℝ x y * inner ℝ x z := proj_inner hx y z
  have pyw : inner ℝ Y W = inner ℝ y w - inner ℝ x y * inner ℝ x w := proj_inner hx y w
  have pzw : inner ℝ Z W = inner ℝ z w - inner ℝ x z * inner ℝ x w := proj_inner hx z w
  have nY : inner ℝ Y Y = 1 - inner ℝ x y ^ 2 := proj_norm_sq hx hy
  have nZ : inner ℝ Z Z = 1 - inner ℝ x z ^ 2 := proj_norm_sq hx hz
  have nW : inner ℝ W W = 1 - inner ℝ x w ^ 2 := proj_norm_sq hx hw
  have m12 := cap_mul hty htz
  have m13 := cap_mul hty htw
  have m23 := cap_mul htz htw
  -- A = ‖Y‖² > 0
  have hA : 0 < inner ℝ Y Y := by
    have h0 : 0 ≤ inner ℝ Y Y := real_inner_self_nonneg
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have : Y = 0 := inner_self_eq_zero.1 h.symm
      have : inner ℝ Y Z = 0 := by rw [this]; simp
      linarith
  have p23 := parseval x Y Z W hxx hxY hZx hWx
  have p22 := parseval x Y Z Z hxx hxY hZx hZx
  have p33 := parseval x Y W W hxx hxY hWx hWx
  rw [real_inner_comm Y Z] at p23 p22
  rw [real_inner_comm Y W] at p23 p33
  have hid : (inner ℝ Y Y * (inner ℝ x z * inner ℝ x w - inner ℝ z w) +
        (inner ℝ x y * inner ℝ x z - inner ℝ y z) * (inner ℝ x y * inner ℝ x w - inner ℝ y w)) ^ 2 =
      (inner ℝ Y Y * inner ℝ Z Z - (inner ℝ x y * inner ℝ x z - inner ℝ y z) ^ 2) *
        (inner ℝ Y Y * inner ℝ W W - (inner ℝ x y * inner ℝ x w - inner ℝ y w) ^ 2) := by
    have e : (delta x Y Z * delta x Y W) ^ 2 = (delta x Y Z * delta x Y Z) * (delta x Y W * delta x Y W) := by
      ring
    rw [p23, p22, p33] at e
    rw [pyz, pyw, pzw] at e
    linear_combination e
  have := three_alg (σ1 := inner ℝ Y Y) (σ2 := inner ℝ Z Z) (σ3 := inner ℝ W W)
    (h12 := inner ℝ x y * inner ℝ x z - inner ℝ y z)
    (h13 := inner ℝ x y * inner ℝ x w - inner ℝ y w)
    (h23 := inner ℝ x z * inner ℝ x w - inner ℝ z w)
    (m12 := inner ℝ x y * inner ℝ x z - 1 / 2) (m13 := inner ℝ x y * inner ℝ x w - 1 / 2)
    (m23 := inner ℝ x z * inner ℝ x w - 1 / 2) hA real_inner_self_nonneg real_inner_self_nonneg
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hid
  rw [nY, nZ, nW] at this
  generalize inner ℝ x y = a at *
  generalize inner ℝ x z = b at *
  generalize inner ℝ x w = c at *
  have e : (1 - a ^ 2) * (1 - b ^ 2) * (1 - c ^ 2) - (1 - b ^ 2) * (a * c - 1 / 2) ^ 2 -
      (1 - c ^ 2) * (a * b - 1 / 2) ^ 2 - (1 - a ^ 2) * (b * c - 1 / 2) ^ 2 -
      2 * (a * b - 1 / 2) * (a * c - 1 / 2) * (b * c - 1 / 2) =
      1 / 2 - (a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 4) := by ring
  linarith

theorem neg_helper {A g a b d : ℝ} (hA : 0 < A) (hg : g < 0) (ha : a < 0) (hb : b < 0)
    (h : d = A * g - a * b) : d < 0 := by
  have h1 := mul_pos_of_neg_of_neg ha hb
  have h2 := mul_neg_of_pos_of_neg hA hg
  linarith

/-- No four cap points with pairwise inner products `≤ 1/2`. -/
theorem cap_not_four {x y z w v : V3} (hx : ‖x‖ = 1) (_hy : ‖y‖ = 1) (_hz : ‖z‖ = 1)
    (_hw : ‖w‖ = 1) (_hv : ‖v‖ = 1) (hyz : inner ℝ y z ≤ 1 / 2) (hyw : inner ℝ y w ≤ 1 / 2)
    (hyv : inner ℝ y v ≤ 1 / 2) (hzw : inner ℝ z w ≤ 1 / 2) (hzv : inner ℝ z v ≤ 1 / 2)
    (hwv : inner ℝ w v ≤ 1 / 2) (hty : inner ℝ x y < -70711 / 100000)
    (htz : inner ℝ x z < -70711 / 100000) (htw : inner ℝ x w < -70711 / 100000)
    (htv : inner ℝ x v < -70711 / 100000) : False := by
  have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  set Y := proj x y with hYdef
  have hYx : inner ℝ Y x = 0 := proj_inner_x hx y
  have hxY : inner ℝ x Y = 0 := by rw [real_inner_comm]; exact hYx
  have pyz : inner ℝ Y (proj x z) = inner ℝ y z - inner ℝ x y * inner ℝ x z := proj_inner hx y z
  have pyw : inner ℝ Y (proj x w) = inner ℝ y w - inner ℝ x y * inner ℝ x w := proj_inner hx y w
  have pyv : inner ℝ Y (proj x v) = inner ℝ y v - inner ℝ x y * inner ℝ x v := proj_inner hx y v
  have pzw : inner ℝ (proj x z) (proj x w) = inner ℝ z w - inner ℝ x z * inner ℝ x w :=
    proj_inner hx z w
  have pzv : inner ℝ (proj x z) (proj x v) = inner ℝ z v - inner ℝ x z * inner ℝ x v :=
    proj_inner hx z v
  have pwv : inner ℝ (proj x w) (proj x v) = inner ℝ w v - inner ℝ x w * inner ℝ x v :=
    proj_inner hx w v
  have m12 := cap_mul hty htz
  have m13 := cap_mul hty htw
  have m14 := cap_mul hty htv
  have m23 := cap_mul htz htw
  have m24 := cap_mul htz htv
  have m34 := cap_mul htw htv
  have hA : 0 < inner ℝ Y Y := by
    have h0 : 0 ≤ inner ℝ Y Y := real_inner_self_nonneg
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have : Y = 0 := inner_self_eq_zero.1 h.symm
      have : inner ℝ Y (proj x z) = 0 := by rw [this]; simp
      linarith
  have q23 := parseval x Y (proj x z) (proj x w) hxx hxY (proj_inner_x hx z) (proj_inner_x hx w)
  have q24 := parseval x Y (proj x z) (proj x v) hxx hxY (proj_inner_x hx z) (proj_inner_x hx v)
  have q34 := parseval x Y (proj x w) (proj x v) hxx hxY (proj_inner_x hx w) (proj_inner_x hx v)
  rw [pzw, real_inner_comm Y (proj x z), real_inner_comm Y (proj x w), pyz, pyw] at q23
  rw [pzv, real_inner_comm Y (proj x z), real_inner_comm Y (proj x v), pyz, pyv] at q24
  rw [pwv, real_inner_comm Y (proj x w), real_inner_comm Y (proj x v), pyw, pyv] at q34
  generalize delta x Y (proj x z) = d2 at *
  generalize delta x Y (proj x w) = d3 at *
  generalize delta x Y (proj x v) = d4 at *
  generalize inner ℝ Y Y = A at *
  have n23 : d2 * d3 < 0 := neg_helper hA (by linarith) (by linarith) (by linarith) q23
  have n24 : d2 * d4 < 0 := neg_helper hA (by linarith) (by linarith) (by linarith) q24
  have n34 : d3 * d4 < 0 := neg_helper hA (by linarith) (by linarith) (by linarith) q34
  have h1 := mul_pos_of_neg_of_neg n23 n24
  have h2 := mul_neg_of_pos_of_neg h1 n34
  have h3 : d2 * d3 * (d2 * d4) * (d3 * d4) = (d2 * d3 * d4) ^ 2 := by ring
  rw [h3] at h2
  exact absurd h2 (not_lt.2 (sq_nonneg _))

end KissingTwelve
end Formal.Geometry.Kissing
