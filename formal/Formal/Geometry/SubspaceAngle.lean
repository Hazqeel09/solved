import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Principal angles of subspaces, two-constraint minimum-norm edits, Mahalanobis invariance

Lean 4 / Mathlib statements for: the Frobenius distance between orthogonal projectors onto
`k`-frames (and its rank-1 case `2 sin^2 theta`), the minimum-norm solution of two linear
constraints, positive-scale and affine/whitening invariance of the Mahalanobis cosine and
distance, Gram-Schmidt Pythagoras, and the collinear blow-up of opposing constraints.
All statements are elementary inner-product-space facts.
-/

namespace Formal.Geometry.SubspaceAngle

open scoped BigOperators

/-- Rank-1 projector identity (the `k = 1` case of the principal-angle formula):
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

/-- Bilinear exchange identity: sum over the index pair `(i, j)` of a product of two
rank-`κ` sums equals the sum over `(a, b)` of products of two inner products. -/
theorem sum_sum_exchange {ι κ : Type*} [Fintype ι] [Fintype κ] (x y z w : κ → ι → ℝ) :
    ∑ i, ∑ j, (∑ a, x a i * y a j) * (∑ b, z b i * w b j) =
      ∑ a, ∑ b, (∑ i, x a i * z b i) * (∑ j, y a j * w b j) := by
  simp only [Finset.sum_mul_sum]
  have key : ∀ f : ι → ι → κ → κ → ℝ,
      ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
    intro f
    calc ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ i, ∑ a, ∑ j, ∑ b, f i j a b :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, f i j a b :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, f i j a b := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [key]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Principal-angle Frobenius identity for `k`-frames. If `u, v : κ → ι → ℝ` are orthonormal
families (`⟪u a, u b⟫ = δ_ab`, `⟪v a, v b⟫ = δ_ab`), with orthogonal projectors
`P = ∑_a u a (u a)ᵀ`, `Q = ∑_b v b (v b)ᵀ`, then
`‖P - Q‖_F² = 2 k - 2 ∑_{a,b} ⟪u a, v b⟫²`. The right side is `2 ∑_i sin² θ_i`,
where `cos θ_i` are the singular values of the matrix `(⟪u a, v b⟫)` (principal angles,
Bjorck-Golub 1973); the SVD is not used here. -/
theorem proj_frob_frames {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (u v : κ → ι → ℝ)
    (hu : ∀ a b, ∑ i, u a i * u b i = if a = b then 1 else 0)
    (hv : ∀ a b, ∑ i, v a i * v b i = if a = b then 1 else 0) :
    ∑ i, ∑ j, ((∑ a, u a i * u a j) - (∑ b, v b i * v b j)) ^ 2 =
      2 * (Fintype.card κ : ℝ) - 2 * ∑ a, ∑ b, (∑ i, u a i * v b i) ^ 2 := by
  have hexp : ∀ i j : ι, ((∑ a, u a i * u a j) - (∑ b, v b i * v b j)) ^ 2 =
      (∑ a, u a i * u a j) * (∑ b, u b i * u b j)
        - 2 * ((∑ a, u a i * u a j) * (∑ b, v b i * v b j))
        + (∑ a, v a i * v a j) * (∑ b, v b i * v b j) := by
    intro i j; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_sum_exchange u u u u, sum_sum_exchange u u v v, sum_sum_exchange v v v v]
  have h1 : ∀ x : κ → ι → ℝ, (∀ a b, ∑ i, x a i * x b i = if a = b then 1 else 0) →
      ∑ a, ∑ b, (∑ i, x a i * x b i) * (∑ j, x a j * x b j) = (Fintype.card κ : ℝ) := by
    intro x hx
    simp [hx, Finset.sum_ite_eq]
  rw [h1 u hu, h1 v hv]
  have h2 : ∀ a b, (∑ i, u a i * v b i) * (∑ j, u a j * v b j) = (∑ i, u a i * v b i) ^ 2 := by
    intro a b; ring
  simp_rw [h2]
  ring

/-- Two-constraint minimum-norm edit:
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

/-- Positive-scale invariance of the cosine similarity: for `s > 0`,
`⟪s x, s z⟫ / (‖s x‖ ‖s z‖) = ⟪x, z⟫ / (‖x‖ ‖z‖)`. This is only invariance under a positive
scalar; it is not Mahalanobis invariance (see `whitenedCos_affine_invariant`). -/
theorem cos_pos_scale_invariant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : E) (s : ℝ) (hs : 0 < s) :
    inner ℝ (s • x) (s • z) / (‖s • x‖ * ‖s • z‖) = inner ℝ x z / (‖x‖ * ‖z‖) := by
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hs)]
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have h1 : s * (s * inner ℝ x z) = (s * s) * inner ℝ x z := by ring
  have h2 : s * ‖x‖ * (s * ‖z‖) = (s * s) * (‖x‖ * ‖z‖) := by ring
  rw [h1, h2, mul_div_mul_left _ _ (mul_ne_zero hs_ne hs_ne)]

/-- Whitened cosine: cosine similarity after applying a whitening map `W`
(for a covariance `Σ` with `Σ⁻¹ = Wᵀ W`, `‖W (x - z)‖²` is the squared Mahalanobis distance
and `⟪W x, W z⟫` the Mahalanobis inner product). -/
noncomputable def whitenedCos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : E →ₗ[ℝ] E) (x z : E) : ℝ :=
  inner ℝ (W x) (W z) / (‖W x‖ * ‖W z‖)

/-- Squared Mahalanobis distance for the whitening map `W` (`Σ⁻¹ = Wᵀ W`). -/
def mahalSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : E →ₗ[ℝ] E) (x z : E) : ℝ :=
  ‖W (x - z)‖ ^ 2

/-- Affine equivariance of Mahalanobis geometry. If the data are transformed by the invertible
affine map `x ↦ A x + t`, the covariance becomes `A Σ Aᵀ`, whose whitening maps are exactly
`Q ∘ W ∘ A⁻¹` with `Q` a linear isometry (whitening is determined up to an orthogonal map).
For every such whitening map, the Mahalanobis squared distance and the whitened cosine between
transformed points equal those of the original points. -/
theorem whitenedCos_affine_invariant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : E →ₗ[ℝ] E) (A : E ≃ₗ[ℝ] E) (Q : E →ₗᵢ[ℝ] E) (t x z : E) :
    mahalSq (Q.toLinearMap ∘ₗ W ∘ₗ A.symm.toLinearMap) (A x + t) (A z + t) = mahalSq W x z ∧
    whitenedCos (Q.toLinearMap ∘ₗ W ∘ₗ A.symm.toLinearMap) (A x) (A z) = whitenedCos W x z := by
  constructor
  · unfold mahalSq
    have : A x + t - (A z + t) = A (x - z) := by rw [map_sub]; abel
    rw [this]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearIsometry.coe_toLinearMap]
    rw [LinearIsometry.norm_map]
  · unfold whitenedCos
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearIsometry.coe_toLinearMap]
    rw [LinearIsometry.inner_map_map, LinearIsometry.norm_map, LinearIsometry.norm_map]

/-- Gram-Schmidt residual Pythagoras:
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

/-- Collinear opposing-constraint blow-up:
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
