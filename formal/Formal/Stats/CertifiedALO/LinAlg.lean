import Mathlib

/-!
# Certified ALO, part 3: finite-dimensional linear algebra used by the certificate

Cauchy-Schwarz in the `N` geometry, inverse order reversal for quadratic forms, and the
"second-step" lemma: if `e^{-κ} N ≤ P ≤ e^{κ} N` and `P z = ĝ` then
`‖N⁻¹ĝ - z‖_N ≤ (e^κ - 1) ‖ĝ‖_{N⁻¹}` (a spectrum-free form of `‖I - T₀⁻¹‖ ≤ e^κ - 1`).
-/

namespace Formal.Stats.CertifiedALO

open Finset Matrix

variable {m : ℕ}

/-- Quadratic form `v' M v`. -/
def qf (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) : ℝ := v ⬝ᵥ M *ᵥ v

/-- `‖u‖_N = sqrt(u' N u)`. -/
noncomputable def nnorm (N : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) : ℝ := Real.sqrt (qf N u)

lemma bf_comm {M : Matrix (Fin m) (Fin m) ℝ} (hM : Mᵀ = M) (x y : Fin m → ℝ) :
    x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]

/-- Cauchy-Schwarz for a positive semidefinite symmetric form. -/
lemma cs_psd {M : Matrix (Fin m) (Fin m) ℝ} (hM : Mᵀ = M) (hpsd : ∀ v, 0 ≤ qf M v)
    (x y : Fin m → ℝ) : (x ⬝ᵥ M *ᵥ y) ^ 2 ≤ qf M x * qf M y := by
  have key : ∀ t : ℝ, 0 ≤ qf M y * (t * t) + 2 * (x ⬝ᵥ M *ᵥ y) * t + qf M x := by
    intro t
    have h := hpsd (x + t • y)
    have e : qf M (x + t • y) = qf M y * (t * t) + 2 * (x ⬝ᵥ M *ᵥ y) * t + qf M x := by
      simp only [qf, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [bf_comm hM y x]
      ring
    linarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

lemma posDef_pos {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef) {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < qf N v := by
  have := hN.dotProduct_mulVec_pos hv
  simpa [qf] using this

lemma posDef_psd {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef) (v : Fin m → ℝ) : 0 ≤ qf N v := by
  by_cases hv : v = 0
  · simp [hv, qf]
  · exact (posDef_pos hN hv).le

lemma posDef_symm {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef) : Nᵀ = N := by
  have := hN.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

lemma posDef_mulVec_inv {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef) (x : Fin m → ℝ) :
    N *ᵥ (N⁻¹ *ᵥ x) = x := by
  have hu : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hu, Matrix.one_mulVec]

lemma posDef_inv_mulVec {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef) (x : Fin m → ℝ) :
    N⁻¹ *ᵥ (N *ᵥ x) = x := by
  have hu : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hu, Matrix.one_mulVec]

lemma posDef_inv_symm {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef) : N⁻¹ᵀ = N⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, posDef_symm hN]

/-- Cauchy-Schwarz in the `N` geometry: `(x·e)² ≤ (x' N⁻¹ x)(e' N e)`. -/
lemma cs_dual {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef) (x e : Fin m → ℝ) :
    (x ⬝ᵥ e) ^ 2 ≤ qf N⁻¹ x * qf N e := by
  have hs := posDef_symm hN
  set w := N⁻¹ *ᵥ x with hw
  have hNw : N *ᵥ w = x := posDef_mulVec_inv hN x
  have h1 : x ⬝ᵥ e = w ⬝ᵥ N *ᵥ e := by
    calc x ⬝ᵥ e = e ⬝ᵥ x := dotProduct_comm _ _
      _ = e ⬝ᵥ N *ᵥ w := by rw [hNw]
      _ = w ⬝ᵥ N *ᵥ e := bf_comm hs e w
  have h2 : qf N w = qf N⁻¹ x := by
    unfold qf
    rw [hNw]; simp only [hw]; rw [dotProduct_comm]
  rw [h1, ← h2]
  exact cs_psd hs (posDef_psd hN) w e


/-- Inverse order reversal without inverse matrices: if `θ H ≤ c N` as forms, `N w = x`,
`H h = x`, then `θ x·w ≤ c x·h`. -/
lemma dual_le {H N : Matrix (Fin m) (Fin m) ℝ} (hH : Hᵀ = H) (hHpsd : ∀ v, 0 ≤ qf H v)
    {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hle : ∀ v, θ * qf H v ≤ c * qf N v)
    {x w h : Fin m → ℝ} (hw : N *ᵥ w = x) (hh : H *ᵥ h = x) :
    θ * (x ⬝ᵥ w) ≤ c * (x ⬝ᵥ h) := by
  have key : ∀ v, 2 * (x ⬝ᵥ v) - qf H v ≤ x ⬝ᵥ h := by
    intro v
    have h1 := hHpsd (v - h)
    have e : qf H (v - h) = qf H v - 2 * (x ⬝ᵥ v) + x ⬝ᵥ h := by
      simp only [qf, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hh]
      rw [bf_comm hH h v, hh, dotProduct_comm h x, dotProduct_comm v x]
      ring
    linarith
  set k := θ / c with hk
  have hkpos : 0 < k := div_pos hθ hc
  have hk1 := key (k • w)
  have e1 : x ⬝ᵥ (k • w) = k * (x ⬝ᵥ w) := by simp [dotProduct_smul]
  have e2 : qf H (k • w) = k ^ 2 * qf H w := by
    simp only [qf, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  have hqN : qf N w = x ⬝ᵥ w := by
    unfold qf; rw [hw, dotProduct_comm]
  have hw1 := hle w
  rw [hqN] at hw1
  rw [e1, e2] at hk1
  have hθc : k * c = θ := by rw [hk]; field_simp
  have : k ^ 2 * qf H w ≤ k * (x ⬝ᵥ w) := by
    have : qf H w ≤ (c / θ) * (x ⬝ᵥ w) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hθ]; linarith
    calc k ^ 2 * qf H w ≤ k ^ 2 * ((c / θ) * (x ⬝ᵥ w)) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg k)
      _ = k * (x ⬝ᵥ w) * (k * c / θ) := by ring
      _ = k * (x ⬝ᵥ w) := by rw [hθc, div_self hθ.ne', mul_one]
  have h3 : k * (x ⬝ᵥ w) ≤ x ⬝ᵥ h := by nlinarith
  have h4 : θ * (x ⬝ᵥ w) = c * (k * (x ⬝ᵥ w)) := by rw [← hθc]; ring
  rw [h4]
  exact mul_le_mul_of_nonneg_left h3 hc.le

/-- Polarisation: a form bound `|a'Da| ≤ c a'Ma` gives `(a'Db)² ≤ c² (a'Ma)(b'Mb)`. -/
lemma polar_bound {Mi D : Matrix (Fin m) (Fin m) ℝ} (hD : Dᵀ = D) {c : ℝ}
    (hbd : ∀ a, |qf D a| ≤ c * qf Mi a) (a b : Fin m → ℝ) :
    (a ⬝ᵥ D *ᵥ b) ^ 2 ≤ c ^ 2 * qf Mi a * qf Mi b := by
  have key : ∀ s : ℝ, 0 ≤ c * qf Mi a * (s * s) + (-2 * (a ⬝ᵥ D *ᵥ b)) * s + c * qf Mi b := by
    intro s
    have h1 := (abs_le.mp (hbd (s • a + b))).2
    have h2 := (abs_le.mp (hbd (s • a - b))).1
    have eD : qf D (s • a + b) - qf D (s • a - b) = 4 * s * (a ⬝ᵥ D *ᵥ b) := by
      simp only [qf, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      rw [bf_comm hD b a]
      ring
    have eM : qf Mi (s • a + b) + qf Mi (s • a - b) = 2 * s ^ 2 * qf Mi a + 2 * qf Mi b := by
      simp only [qf, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      ring
    have h3 : 4 * s * (a ⬝ᵥ D *ᵥ b) ≤ c * (2 * s ^ 2 * qf Mi a + 2 * qf Mi b) := by
      rw [← eM]; linarith
    nlinarith [h3]
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

/-- **Second-step bound (spectrum-free).** If `P` is symmetric with
`L⁻¹ N ≤ P ≤ L N` (`L ≥ 1`), `N` positive definite and `P z = g`, then
`‖N⁻¹ g - z‖_N² ≤ (L-1)² g' N⁻¹ g`. -/
theorem second_step_norm_bound {N P : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef)
    (hP : Pᵀ = P) {L : ℝ} (hL : 1 ≤ L)
    (hlo : ∀ v, (1 / L) * qf N v ≤ qf P v) (hhi : ∀ v, qf P v ≤ L * qf N v)
    {g z : Fin m → ℝ} (hz : P *ᵥ z = g) :
    qf N (N⁻¹ *ᵥ g - z) ≤ (L - 1) ^ 2 * qf N⁻¹ g := by
  have hLpos : 0 < L := by linarith
  have hPpd : P.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP
    · intro v hv
      have := posDef_pos hN hv
      have h2 := hlo v
      have : 0 < (1 / L) * qf N v := by positivity
      simpa [qf] using lt_of_lt_of_le this h2
  have hNi := hN.inv
  have hPi := hPpd.inv
  have hNis := posDef_inv_symm hN
  have hPis := posDef_inv_symm hPpd
  set D := N⁻¹ - P⁻¹ with hDdef
  have hD : Dᵀ = D := by rw [hDdef, Matrix.transpose_sub, hNis, hPis]
  have hbd : ∀ a, |qf D a| ≤ (L - 1) * qf N⁻¹ a := by
    intro a
    have hFN : 0 ≤ qf N⁻¹ a := posDef_psd hNi a
    have eD : qf D a = qf N⁻¹ a - qf P⁻¹ a := by
      simp only [qf, hDdef, Matrix.sub_mulVec, dotProduct_sub]
    have hB := dual_le (H := N) (N := P) (posDef_symm hN) (posDef_psd hN)
      (θ := 1 / L) (c := 1) (by positivity) one_pos
      (by intro v; simpa using hlo v) (x := a) (w := P⁻¹ *ᵥ a) (h := N⁻¹ *ᵥ a)
      (posDef_mulVec_inv hPpd a) (posDef_mulVec_inv hN a)
    have hA := dual_le (H := P) (N := N) hP (posDef_psd hPpd)
      (θ := 1) (c := L) one_pos hLpos
      (by intro v; simpa using hhi v) (x := a) (w := N⁻¹ *ᵥ a) (h := P⁻¹ *ᵥ a)
      (posDef_mulVec_inv hN a) (posDef_mulVec_inv hPpd a)
    change (1 / L) * qf P⁻¹ a ≤ 1 * qf N⁻¹ a at hB
    change 1 * qf N⁻¹ a ≤ L * qf P⁻¹ a at hA
    rw [eD, abs_le]
    set FN := qf N⁻¹ a
    set FP := qf P⁻¹ a
    have hFP1 : FP ≤ L * FN := by
      have : FP ≤ L * FN := by
        have h := mul_le_mul_of_nonneg_left hB hLpos.le
        have e : L * (1 / L * FP) = FP := by field_simp
        linarith
      exact this
    have hFP2 : (2 - L) * FN ≤ FP := by
      by_contra hcon
      replace hcon := not_le.mp hcon
      nlinarith [mul_nonneg (sq_nonneg (L - 1)) hFN]
    constructor <;> nlinarith
  have hy : D *ᵥ g = N⁻¹ *ᵥ g - z := by
    rw [hDdef, Matrix.sub_mulVec]
    congr 1
    rw [← hz, posDef_inv_mulVec hPpd]
  set y := N⁻¹ *ᵥ g - z with hydef
  have hpol := polar_bound (Mi := N⁻¹) hD hbd (N *ᵥ y) g
  rw [hy] at hpol
  have e1 : (N *ᵥ y) ⬝ᵥ y = qf N y := by unfold qf; rw [dotProduct_comm]
  have e2 : qf N⁻¹ (N *ᵥ y) = qf N y := by
    unfold qf; rw [posDef_inv_mulVec hN, dotProduct_comm]
  rw [e1, e2] at hpol
  have hY : 0 ≤ qf N y := posDef_psd hN y
  have hG : 0 ≤ qf N⁻¹ g := posDef_psd hNi g
  by_cases h0 : qf N y = 0
  · rw [h0]; positivity
  · have hYp : 0 < qf N y := lt_of_le_of_ne hY (Ne.symm h0)
    have : qf N y * qf N y ≤ qf N y * ((L - 1) ^ 2 * qf N⁻¹ g) := by nlinarith
    exact le_of_mul_le_mul_left this hYp

end Formal.Stats.CertifiedALO
