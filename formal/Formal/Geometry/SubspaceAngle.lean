import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Principal Angles Between Subspaces, Two-Donor Edit Collision, and Orthogonalization

Kernel-checked Lean 4.34.1 / Mathlib theorems for the Bjorck-Golub rank-1
projector Frobenius identity, exact two-donor minimum-norm simultaneous edit
optimality, whitened cosine scale invariance, Gram-Schmidt orthogonalized
residual Pythagoras, and collinear opposing-edit norm blow-up.
-/

namespace Formal.Geometry.SubspaceAngle

open scoped BigOperators

/-- Theorem 1 (Bjorck-Golub Rank-1 Projector Principal-Angle Identity):
For unit vectors `u, v : ι → ℝ`, the squared Frobenius distance between rank-1
projectors `u uᵀ` and `v vᵀ` equals `2 (1 - ⟨u, v⟩^2)`. -/
theorem proj_frob_principal {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    ∑ i, ∑ j, (u i * u j - v i * v j) ^ 2 =
      2 * (1 - (∑ i, u i * v i) ^ 2) := by
  have hexp : ∀ i j : ι, (u i * u j - v i * v j) ^ 2 =
      u i ^ 2 * u j ^ 2 - 2 * ((u i * v i) * (u j * v j)) + v i ^ 2 * v j ^ 2 := by
    intro i j
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
           ← Finset.sum_mul]
  rw [hu, hv]
  ring

/-- Theorem 2 (Two-Donor Minimum-Norm Simultaneous Edit Theorem):
In any real inner product space, for unit vectors `u, v` with inner product
`c = inner ℝ u v` satisfying `c^2 < 1`, the explicit vector
`w* = ((a - b c)/(1 - c^2)) • u + ((b - a c)/(1 - c^2)) • v` satisfies
`inner ℝ w* u = a`, `inner ℝ w* v = b`, exact norm
`‖w*‖^2 = (a^2 + b^2 - 2 a b c)/(1 - c^2)`, and global Pythagorean optimality
`‖w‖^2 = ‖w*‖^2 + ‖w - w*‖^2 ≥ ‖w*‖^2` for every `w` meeting both constraints. -/
theorem two_donor_min_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : E) (a b : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hc : (inner ℝ u v) ^ 2 < 1)
    (hwu : inner ℝ w u = a) (hwv : inner ℝ w v = b) :
    let c := inner ℝ u v
    let wStar := ((a - b * c) / (1 - c ^ 2)) • u + ((b - a * c) / (1 - c ^ 2)) • v
    (inner ℝ wStar u = a) ∧
    (inner ℝ wStar v = b) ∧
    (‖wStar‖ ^ 2 = (a ^ 2 + b ^ 2 - 2 * a * b * c) / (1 - c ^ 2)) ∧
    (‖w‖ ^ 2 = ‖wStar‖ ^ 2 + ‖w - wStar‖ ^ 2) ∧
    (‖wStar‖ ^ 2 ≤ ‖w‖ ^ 2) := by
  dsimp only
  set c := inner ℝ u v
  set d := 1 - c ^ 2
  have hd : 0 < d := by linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd
  set α := (a - b * c) / d
  set β := (b - a * c) / d
  set wStar := α • u + β • v
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : inner ℝ v u = c := real_inner_comm u v
  have hwuStar : inner ℝ wStar u = a := by
    simp only [wStar, inner_add_left, inner_smul_left, RCLike.conj_to_real, huu, hvu]
    have hd1 : 1 - c ^ 2 ≠ 0 := hd_ne
    dsimp only [α, β, d]
    field_simp [hd1]
    ring
  have hwvStar : inner ℝ wStar v = b := by
    simp only [wStar, inner_add_left, inner_smul_left, RCLike.conj_to_real, hvv]
    change α * c + β * 1 = b
    have hd1 : 1 - c ^ 2 ≠ 0 := hd_ne
    dsimp only [α, β, d]
    field_simp [hd1]
    ring
  have hnormStar : ‖wStar‖ ^ 2 = (a ^ 2 + b ^ 2 - 2 * a * b * c) / d := by
    rw [← real_inner_self_eq_norm_sq]
    have hexp : inner ℝ wStar wStar = α * inner ℝ wStar u + β * inner ℝ wStar v := by
      simp only [wStar, inner_add_right, inner_smul_right]
    rw [hexp, hwuStar, hwvStar]
    have hd1 : 1 - c ^ 2 ≠ 0 := hd_ne
    dsimp only [α, β, d]
    field_simp [hd1]
    ring
  have hortho : inner ℝ (w - wStar) wStar = 0 := by
    have h1 : inner ℝ (w - wStar) u = 0 := by rw [inner_sub_left, hwu, hwuStar, sub_self]
    have h2 : inner ℝ (w - wStar) v = 0 := by rw [inner_sub_left, hwv, hwvStar, sub_self]
    simp only [wStar, inner_add_right, inner_smul_right, h1, h2]
    ring
  have hpyth : ‖w‖ ^ 2 = ‖wStar‖ ^ 2 + ‖w - wStar‖ ^ 2 := by
    have hsplit : w = wStar + (w - wStar) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, real_inner_comm, hortho]
    ring
  exact ⟨hwuStar, hwvStar, hnormStar, hpyth, by nlinarith [sq_nonneg ‖w - wStar‖]⟩

/-- Theorem 3 (Whitened Cosine Positive-Scale Invariance):
For vectors `x, z` in a real inner product space and any positive scale `s > 0`,
the cosine similarity `inner ℝ (s • x) (s • z) / (‖s • x‖ * ‖s • z‖)` is
identically invariant under scaling. -/
theorem mahalanobis_invar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : E) (s : ℝ) (hs : 0 < s) :
    inner ℝ (s • x) (s • z) / (‖s • x‖ * ‖s • z‖) = inner ℝ x z / (‖x‖ * ‖z‖) := by
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hs)]
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have h1 : s * (s * inner ℝ x z) = (s * s) * inner ℝ x z := by ring
  have h2 : s * ‖x‖ * (s * ‖z‖) = (s * s) * (‖x‖ * ‖z‖) := by ring
  rw [h1, h2, mul_div_mul_left _ _ (mul_ne_zero hs_ne hs_ne)]

/-- Theorem 4 (Gram-Schmidt Orthogonalized Donor-2 Residual):
For unit vector `u` (`‖u‖ = 1`) and any `v`, the orthogonalized component
`vPerp = v - (inner ℝ v u) • u` is orthogonal to `u` and obeys exact Pythagoras
`‖v‖^2 = (inner ℝ v u)^2 + ‖vPerp‖^2`. -/
theorem ortho_donor_resid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (hu : ‖u‖ = 1) :
    let vPerp := v - (inner ℝ v u) • u
    (inner ℝ vPerp u = 0) ∧
    (‖v‖ ^ 2 = (inner ℝ v u) ^ 2 + ‖vPerp‖ ^ 2) := by
  dsimp only
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hortho : inner ℝ (v - (inner ℝ v u) • u) u = 0 := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, huu]
    ring
  have hpyth : ‖v‖ ^ 2 = (inner ℝ v u) ^ 2 + ‖v - (inner ℝ v u) • u‖ ^ 2 := by
    have hsplit : v = (inner ℝ v u) • u + (v - (inner ℝ v u) • u) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
        inner_smul_left, RCLike.conj_to_real, real_inner_comm (v - (inner ℝ v u) • u) u, hortho]
    ring
  exact ⟨hortho, hpyth⟩

/-- Theorem 5 (Collinear Opposing-Edit Norm Blow-Up):
For opposing unit constraints `(a, b) = (1, -1)` and alignment `c ∈ (0, 1)`,
the minimum squared edit norm `(1^2 + (-1)^2 - 2(1)(-1)c) / (1 - c^2)` equals
`2 / (1 - c)`, strictly exceeds `2`, and exceeds `2 / ε` whenever `1 - c ≤ ε`. -/
theorem collinear_blowup (c eps : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) (_heps : 0 < eps) (hclose : 1 - c ≤ eps) :
    ((1 ^ 2 + (-1 : ℝ) ^ 2 - 2 * 1 * (-1) * c) / (1 - c ^ 2) = 2 / (1 - c)) ∧
    (2 < 2 / (1 - c)) ∧
    (2 / eps ≤ 2 / (1 - c)) := by
  have h1c : 0 < 1 - c := by linarith
  have h1pc : 0 < 1 + c := by linarith
  have h1c2 : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
  have hid : (1 ^ 2 + (-1 : ℝ) ^ 2 - 2 * 1 * (-1) * c) / (1 - c ^ 2) = 2 / (1 - c) := by
    rw [h1c2]
    field_simp [ne_of_gt h1c, ne_of_gt h1pc]
    ring
  have hgt2 : 2 < 2 / (1 - c) := by
    rw [lt_div_iff₀ h1c]
    nlinarith
  have hblow : 2 / eps ≤ 2 / (1 - c) :=
    div_le_div_of_nonneg_left (by norm_num) h1c hclose
  exact ⟨hid, hgt2, hblow⟩

end Formal.Geometry.SubspaceAngle
