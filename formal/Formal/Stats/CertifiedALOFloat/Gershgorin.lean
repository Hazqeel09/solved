import Mathlib
import Formal.Stats.CertifiedALO

/-!
# Certified ALO in floating point, part 1: a-posteriori positive definiteness

Rump-style verification of positive definiteness, over the reals. Given an *arbitrary* matrix
`R` (in practice an approximate inverse Cholesky factor computed in floating point) and an
entrywise enclosure `|M - Mc| ≤ Mr` of a symmetric matrix `M`, if `R Mc R'` is strictly diagonally
dominant after subtracting the radius `|R| Mr |R|'` (a finite computation on rationals), then
`R M R' ≥ δ I`. Hence `M` is positive definite, `R` is invertible and `x' M⁻¹ x ≤ ‖R x‖² / δ`.
Nothing about how `R` was computed is assumed.
-/

namespace Formal.Stats.CertifiedALOFloat

open Finset Matrix Formal.Stats.CertifiedALO

variable {m : ℕ}

/-- Off-diagonal absolute row sum. -/
def offAbs (Z : Matrix (Fin m) (Fin m) ℝ) (l : Fin m) : ℝ :=
  ∑ k, if k = l then 0 else |Z l k|

lemma prod_ge (a b z : ℝ) : -(|z| * (a ^ 2 + b ^ 2) / 2) ≤ a * z * b := by
  have h1 : |a * z * b| ≤ |z| * (a ^ 2 + b ^ 2) / 2 := by
    rw [abs_mul, abs_mul]
    have := mul_nonneg (abs_nonneg z) (sq_nonneg (|a| - |b|))
    have e1 : |a| ^ 2 = a ^ 2 := sq_abs a
    have e2 : |b| ^ 2 = b ^ 2 := sq_abs b
    have key : |z| * (a ^ 2 + b ^ 2) / 2 - |a| * |z| * |b| = |z| * (|a| - |b|) ^ 2 / 2 := by
      rw [← e1, ← e2]; ring
    linarith
  have := neg_abs_le (a * z * b)
  linarith

/-- Gershgorin for quadratic forms: a symmetric matrix whose rows satisfy
`Z_ll - ∑_{k≠l}|Z_lk| ≥ δ` has `u'Zu ≥ δ u'u`. -/
lemma gersh_psd {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : ∀ l k, Z l k = Z k l) {δ : ℝ}
    (h : ∀ l, δ ≤ Z l l - offAbs Z l) (u : Fin m → ℝ) :
    δ * (u ⬝ᵥ u) ≤ u ⬝ᵥ Z *ᵥ u := by
  set W : Fin m → Fin m → ℝ := fun l k => if k = l then 0 else |Z l k| with hW
  have hWs : ∀ l k, W l k = W k l := by
    intro l k
    by_cases hkl : k = l
    · subst hkl; rfl
    · have : l ≠ k := fun e => hkl e.symm
      simp [hW, hkl, this, hZ l k]
  have e : u ⬝ᵥ Z *ᵥ u = ∑ l, ∑ k, u l * Z l k * u k := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  have key : ∀ l k, (if k = l then Z l l * u l ^ 2 else 0) - W l k * (u l ^ 2 + u k ^ 2) / 2
      ≤ u l * Z l k * u k := by
    intro l k
    by_cases hk : k = l
    · subst hk; simp [hW]; apply le_of_eq; ring
    · simp only [hk, ite_false, hW]
      have := prod_ge (u l) (u k) (Z l k)
      linarith
  have h1 : ∑ l, ∑ k, ((if k = l then Z l l * u l ^ 2 else 0) - W l k * (u l ^ 2 + u k ^ 2) / 2)
      ≤ ∑ l, ∑ k, u l * Z l k * u k :=
    Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => key l k
  have hA : ∑ l, ∑ k, (if k = l then Z l l * u l ^ 2 else 0) = ∑ l, Z l l * u l ^ 2 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp
  have hB : ∑ l, ∑ k, W l k * u l ^ 2 = ∑ l, offAbs Z l * u l ^ 2 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul]; rfl
  have hC : ∑ l, ∑ k, W l k * u k ^ 2 = ∑ l, offAbs Z l * u l ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => hWs k l
  have hsplit : ∑ l, ∑ k, ((if k = l then Z l l * u l ^ 2 else 0) - W l k * (u l ^ 2 + u k ^ 2) / 2)
      = ∑ l, (Z l l - offAbs Z l) * u l ^ 2 := by
    have : ∀ l k, ((if k = l then Z l l * u l ^ 2 else 0) - W l k * (u l ^ 2 + u k ^ 2) / 2)
        = (if k = l then Z l l * u l ^ 2 else 0) - (W l k * u l ^ 2) / 2 - (W l k * u k ^ 2) / 2 := by
      intro l k; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [hA, hB, hC]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have h2 : δ * (u ⬝ᵥ u) ≤ ∑ l, (Z l l - offAbs Z l) * u l ^ 2 := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have := mul_le_mul_of_nonneg_right (h l) (sq_nonneg (u l))
    nlinarith
  rw [e]
  linarith

/-- Entrywise enclosure propagates through a triple product with exact outer factors. -/
lemma encl_triple {p q s t : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (Y : Matrix (Fin s) (Fin t) ℝ)
    (M Mc Mr : Matrix (Fin q) (Fin s) ℝ) (h : ∀ a b, |M a b - Mc a b| ≤ Mr a b) (a : Fin p)
    (b : Fin t) :
    |(X * M * Y) a b - (X * Mc * Y) a b| ≤ (X.map abs * Mr * Y.map abs) a b := by
  have e : (X * M * Y) a b - (X * Mc * Y) a b =
      ∑ s', ∑ q', X a q' * (M q' s' - Mc q' s') * Y s' b := by
    simp only [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun q' _ => by ring
  rw [e]
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.map_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun q' _ => ?_
  rw [abs_mul, abs_mul]
  have := h q' s'
  have h0 : 0 ≤ |X a q'| := abs_nonneg _
  have h1 : 0 ≤ |Y s' b| := abs_nonneg _
  calc |X a q'| * |M q' s' - Mc q' s'| * |Y s' b| ≤ |X a q'| * Mr q' s' * |Y s' b| := by gcongr
    _ = _ := by ring

/-- **Interval positive-definiteness check.** -/
lemma ipd_psd (R M Mc Mr : Matrix (Fin m) (Fin m) ℝ) (hM : Mᵀ = M)
    (h : ∀ a b, |M a b - Mc a b| ≤ Mr a b) {δ : ℝ}
    (hchk : ∀ l, δ ≤ (R * Mc * Rᵀ) l l - (R.map abs * Mr * (R.map abs)ᵀ) l l -
      ∑ k, if k = l then 0 else (|(R * Mc * Rᵀ) l k| + (R.map abs * Mr * (R.map abs)ᵀ) l k))
    (u : Fin m → ℝ) : δ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R * M * Rᵀ) *ᵥ u := by
  have henc : ∀ l k, |(R * M * Rᵀ) l k - (R * Mc * Rᵀ) l k| ≤
      (R.map abs * Mr * (R.map abs)ᵀ) l k := by
    intro l k
    have := encl_triple R Rᵀ M Mc Mr h l k
    rwa [Matrix.transpose_map] at this
  have hsymm : ∀ l k, (R * M * Rᵀ) l k = (R * M * Rᵀ) k l := by
    intro l k
    have : (R * M * Rᵀ)ᵀ = R * M * Rᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hM, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    exact (congrFun (congrFun this l) k).symm
  refine gersh_psd hsymm (fun l => ?_) u
  have h1 := hchk l
  have hd := abs_le.mp (henc l l)
  have hoff : offAbs (R * M * Rᵀ) l ≤
      ∑ k, if k = l then 0 else (|(R * Mc * Rᵀ) l k| + (R.map abs * Mr * (R.map abs)ᵀ) l k) := by
    unfold offAbs
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = l
    · simp [hk]
    · simp only [hk, ite_false]
      have := abs_sub_abs_le_abs_sub ((R * M * Rᵀ) l k) ((R * Mc * Rᵀ) l k)
      have := henc l k
      linarith
  linarith

section cong

variable (R M : Matrix (Fin m) (Fin m) ℝ)

lemma dot_mulVec_transpose (u y : Fin m → ℝ) : u ⬝ᵥ R *ᵥ y = Rᵀ *ᵥ u ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

lemma qf_cong (u : Fin m → ℝ) :
    (Rᵀ *ᵥ u) ⬝ᵥ M *ᵥ (Rᵀ *ᵥ u) = u ⬝ᵥ (R * M * Rᵀ) *ᵥ u := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_mulVec_transpose R u]

lemma cs_dot (a b : Fin m → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simpa [dotProduct, sq] using this

lemma dot_self_nn (a : Fin m → ℝ) : 0 ≤ a ⬝ᵥ a := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- `R M R' ≥ δ I` with `δ > 0` forces `R` to be invertible. -/
lemma isUnit_of_cong {δ : ℝ} (hδ : 0 < δ)
    (hpd : ∀ u, δ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R * M * Rᵀ) *ᵥ u) : IsUnit R.det := by
  have hT : IsUnit Rᵀ.det := by
    refine (Matrix.isUnit_iff_isUnit_det Rᵀ).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)
    intro a b hab
    have h0 : Rᵀ *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    have h1 := hpd (a - b)
    rw [← qf_cong, h0] at h1
    simp only [Matrix.mulVec_zero, dotProduct_zero] at h1
    have h2 : (a - b) ⬝ᵥ (a - b) ≤ 0 := by nlinarith
    have h3 : (a - b) ⬝ᵥ (a - b) = 0 := le_antisymm h2 (dot_self_nn _)
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h3)
  rwa [Matrix.det_transpose] at hT

lemma exists_preimage (hR : IsUnit R.det) (x : Fin m → ℝ) : ∃ u, Rᵀ *ᵥ u = x := by
  have hT : IsUnit Rᵀ.det := by rwa [Matrix.det_transpose]
  refine ⟨(Rᵀ)⁻¹ *ᵥ x, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hT, Matrix.one_mulVec]

lemma psd_of_cong (hR : IsUnit R.det) (hpd : ∀ u, 0 ≤ u ⬝ᵥ (R * M * Rᵀ) *ᵥ u)
    (x : Fin m → ℝ) : 0 ≤ x ⬝ᵥ M *ᵥ x := by
  obtain ⟨u, rfl⟩ := exists_preimage R hR x
  rw [qf_cong]; exact hpd u

lemma posDef_of_cong (hM : Mᵀ = M) {δ : ℝ} (hδ : 0 < δ)
    (hpd : ∀ u, δ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R * M * Rᵀ) *ᵥ u) : M.PosDef := by
  have hR := isUnit_of_cong R M hδ hpd
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_symm hM) ?_
  intro x hx
  obtain ⟨u, rfl⟩ := exists_preimage R hR x
  rw [show star (Rᵀ *ᵥ u) = Rᵀ *ᵥ u from star_trivial _, qf_cong]
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hx
  have hu0 : 0 < u ⬝ᵥ u := by
    rcases lt_or_eq_of_le (dot_self_nn u) with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hu
  have := hpd u
  nlinarith

/-- `x' M⁻¹ x ≤ ‖R x‖² / δ`. -/
lemma inv_bound (hM : M.PosDef) {δ : ℝ} (hδ : 0 < δ)
    (hpd : ∀ u, δ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R * M * Rᵀ) *ᵥ u) (x : Fin m → ℝ) :
    x ⬝ᵥ M⁻¹ *ᵥ x ≤ ((R *ᵥ x) ⬝ᵥ (R *ᵥ x)) / δ := by
  have hR := isUnit_of_cong R M hδ hpd
  set w := M⁻¹ *ᵥ x with hw
  have hMw : M *ᵥ w = x := posDef_mulVec_inv hM x
  obtain ⟨u, hu⟩ := exists_preimage R hR w
  set Q := x ⬝ᵥ w with hQ
  have hQ1 : Q = u ⬝ᵥ (R * M * Rᵀ) *ᵥ u := by
    rw [← qf_cong, hu, hMw, dotProduct_comm]
  have hQ2 : Q = (R *ᵥ x) ⬝ᵥ u := by
    rw [hQ, ← hu, dot_mulVec_transpose, Matrix.transpose_transpose]
  have h1 := hpd u
  have hu0 := dot_self_nn u
  have hx0 := dot_self_nn (R *ᵥ x)
  have hQ0 : 0 ≤ Q := by rw [hQ1]; nlinarith
  have h2 := cs_dot (R *ᵥ x) u
  rw [← hQ2] at h2
  rw [le_div_iff₀ hδ]
  rcases hQ0.eq_or_lt with h0 | h0
  · rw [← h0]; nlinarith
  · have h3 : δ * Q ≤ (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
      have : Q * (δ * Q) ≤ Q * ((R *ᵥ x) ⬝ᵥ (R *ᵥ x)) := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hx0]
      exact le_of_mul_le_mul_left this h0
    show Q * δ ≤ _
    linarith

end cong

end Formal.Stats.CertifiedALOFloat
