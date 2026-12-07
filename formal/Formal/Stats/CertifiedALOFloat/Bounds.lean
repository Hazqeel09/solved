import Mathlib
import Formal.Stats.CertifiedALO
import Formal.Stats.CertifiedALOFloat.Gershgorin
import Formal.Stats.CertifiedALOFloat.Exp
import Formal.Stats.CertifiedALOFloat.Enclose

/-!
# Certified ALO in floating point, part 4: bounds on `N⁻¹`, `d`, `q`, `λ_max(M)`, `γ`

All bounds are consequences of two a-posteriori facts about an arbitrary matrix `R`:
`R H R' ≥ δ I` (`δ > 0`) and `η_i ≤ η_B < 1`. They give the Loewner bound
`N⁻¹ ⪯ R'R / (δ (1 - η_B))`.
-/

namespace Formal.Stats.CertifiedALOFloat

open Finset Matrix Formal.Stats.CertifiedALO

variable {n m K : ℕ} [NeZero K] {A : Fin n → Matrix (Fin K) (Fin m) ℝ} {y : Fin n → Fin K}
  {lam : Fin m → ℝ} {i : Fin n} {φh : Fin m → ℝ}

lemma mulVec_apply_eq_dot (B : Matrix (Fin K) (Fin m) ℝ) (w : Fin m → ℝ) (c : Fin K) :
    (B *ᵥ w) c = (Bᵀ *ᵥ Pi.single c (1 : ℝ)) ⬝ᵥ w := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dot_single_one]

/-- `N⁻¹ ⪯ R'R / (δ (1 - η_B))`. -/
lemma Ninv_bound (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (R : Matrix (Fin m) (Fin m) ℝ) {etaB δ : ℝ} (hδ : 0 < δ)
    (he : eta A lam i φh ≤ etaB)
    (hpd : ∀ u, δ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R * Hfull A lam φh * Rᵀ) *ᵥ u) (x : Fin m → ℝ) :
    qf (Nmat A lam i φh)⁻¹ x * (δ * (1 - etaB)) ≤ (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
  have h1 := Ninv_le_Hinv hlam hH hη x
  have h2 := inv_bound R (Hfull A lam φh) hH hδ hpd x
  have h3 : 0 ≤ qf (Nmat A lam i φh)⁻¹ x := posDef_psd (Nmat_posDef hlam hH hη).inv x
  have h4 : qf (Hfull A lam φh)⁻¹ x ≤ ((R *ᵥ x) ⬝ᵥ (R *ᵥ x)) / δ := h2
  rw [le_div_iff₀ hδ] at h4
  have h5 : (1 - etaB) * qf (Nmat A lam i φh)⁻¹ x ≤ (1 - eta A lam i φh) * qf (Nmat A lam i φh)⁻¹ x :=
    mul_le_mul_of_nonneg_right (by linarith) h3
  nlinarith

lemma qf_N_Ninv (hN : (Nmat A lam i φh).PosDef) (r : Fin m → ℝ) :
    qf (Nmat A lam i φh) ((Nmat A lam i φh)⁻¹ *ᵥ r) = qf (Nmat A lam i φh)⁻¹ r := by
  unfold qf
  rw [posDef_mulVec_inv hN, dotProduct_comm]

/-- Functional bound: `|u · N⁻¹ r| ≤ ν ε` from `‖R u‖ ≤ ν` and `‖R r‖ ≤ ε δ (1 - η_B)`. -/
lemma func_bound (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (R : Matrix (Fin m) (Fin m) ℝ) {etaB δ : ℝ} (hδ : 0 < δ)
    (he : eta A lam i φh ≤ etaB) (hηB : etaB < 1)
    (hpd : ∀ u, δ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R * Hfull A lam φh * Rᵀ) *ᵥ u)
    (r : Fin m → ℝ) {εp : ℝ} (hε : 0 ≤ εp)
    (hr : (R *ᵥ r) ⬝ᵥ (R *ᵥ r) ≤ (εp * (δ * (1 - etaB))) ^ 2)
    (u : Fin m → ℝ) {ν : ℝ} (hν : 0 ≤ ν) (hu : (R *ᵥ u) ⬝ᵥ (R *ᵥ u) ≤ ν ^ 2) :
    |u ⬝ᵥ (Nmat A lam i φh)⁻¹ *ᵥ r| ≤ ν * εp := by
  have hN := Nmat_posDef hlam hH hη
  have hP : 0 < δ * (1 - etaB) := mul_pos hδ (by linarith)
  set P := δ * (1 - etaB) with hPdef
  have h1 := Ninv_bound hlam hH hη R hδ he hpd u
  have h2 := Ninv_bound hlam hH hη R hδ he hpd r
  have hq1 : qf (Nmat A lam i φh)⁻¹ u * P ≤ ν ^ 2 := h1.trans hu
  have hq2 : qf (Nmat A lam i φh)⁻¹ r * P ≤ (εp * P) ^ 2 := h2.trans hr
  have hcs := cs_dual hN u ((Nmat A lam i φh)⁻¹ *ᵥ r)
  rw [qf_N_Ninv hN] at hcs
  have a0 : 0 ≤ qf (Nmat A lam i φh)⁻¹ u := posDef_psd hN.inv u
  have b0 : 0 ≤ qf (Nmat A lam i φh)⁻¹ r := posDef_psd hN.inv r
  have hprod : (qf (Nmat A lam i φh)⁻¹ u * P) * (qf (Nmat A lam i φh)⁻¹ r * P) ≤
      ν ^ 2 * (εp * P) ^ 2 :=
    mul_le_mul hq1 hq2 (mul_nonneg b0 hP.le) (sq_nonneg ν)
  have hsq : (u ⬝ᵥ (Nmat A lam i φh)⁻¹ *ᵥ r) ^ 2 * P ^ 2 ≤ (ν * εp) ^ 2 * P ^ 2 := by
    calc (u ⬝ᵥ (Nmat A lam i φh)⁻¹ *ᵥ r) ^ 2 * P ^ 2
        ≤ (qf (Nmat A lam i φh)⁻¹ u * qf (Nmat A lam i φh)⁻¹ r) * P ^ 2 :=
          mul_le_mul_of_nonneg_right hcs (sq_nonneg P)
      _ = (qf (Nmat A lam i φh)⁻¹ u * P) * (qf (Nmat A lam i φh)⁻¹ r * P) := by ring
      _ ≤ ν ^ 2 * (εp * P) ^ 2 := hprod
      _ = (ν * εp) ^ 2 * P ^ 2 := by ring
  have hsq' := le_of_mul_le_mul_right hsq (pow_pos hP 2)
  exact abs_le_of_sq_le_sq hsq' (mul_nonneg hν hε)

/-- `dstep - dt = -N⁻¹ r` for `r = N dt - A_i' g_i`. -/
lemma dstep_sub (hN : (Nmat A lam i φh).PosDef) (dt : Fin m → ℝ) :
    dstep A y lam i φh - dt =
      -((Nmat A lam i φh)⁻¹ *ᵥ (Nmat A lam i φh *ᵥ dt - (A i)ᵀ *ᵥ gi A y i φh)) := by
  rw [Matrix.mulVec_sub, posDef_inv_mulVec hN]
  unfold dstep
  abel

lemma dot_neg_N (u r : Fin m → ℝ) (N : Matrix (Fin m) (Fin m) ℝ) :
    u ⬝ᵥ (-(N *ᵥ r)) = -(u ⬝ᵥ N *ᵥ r) := by
  simp

/-- `q` bound. -/
lemma qbar_le (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (R : Matrix (Fin m) (Fin m) ℝ) {etaB δ : ℝ} (hδ : 0 < δ)
    (he : eta A lam i φh ≤ etaB)
    (hpd : ∀ u, δ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R * Hfull A lam φh * Rᵀ) *ᵥ u) {qB : ℝ} (hqB : 0 ≤ qB)
    (hq : ∀ j, j ≠ i → ∀ c c', (R *ᵥ ((A j)ᵀ *ᵥ (Pi.single c (1 : ℝ) - Pi.single c' 1))) ⬝ᵥ
        (R *ᵥ ((A j)ᵀ *ᵥ (Pi.single c (1 : ℝ) - Pi.single c' 1))) ≤ δ * (1 - etaB) * qB ^ 2) :
    qbar A lam i φh ≤ qB := by
  have h1η : 0 < 1 - eta A lam i φh := by linarith
  have hsq : 0 < Real.sqrt (1 - eta A lam i φh) := Real.sqrt_pos.mpr h1η
  have hsB : Real.sqrt (1 - etaB) ≤ Real.sqrt (1 - eta A lam i φh) :=
    Real.sqrt_le_sqrt (by linarith)
  unfold qbar
  refine Real.iSup_le (fun j => ?_) hqB
  have hbd : 0 ≤ qB * Real.sqrt (1 - etaB) := mul_nonneg hqB (Real.sqrt_nonneg _)
  have hqj : qj A lam φh j.1 ≤ qB * Real.sqrt (1 - etaB) := by
    unfold qj
    refine Real.iSup_le (fun c => Real.iSup_le (fun c' => ?_) hbd) hbd
    have hb := inv_bound R (Hfull A lam φh) hH hδ hpd ((A j.1)ᵀ *ᵥ (Pi.single c (1 : ℝ) - Pi.single c' 1))
    have hpq : pairQuad A lam φh j.1 c c' ≤ qB ^ 2 * (1 - etaB) := by
      rw [pairQuad_eq]
      have := hq j.1 j.2 c c'
      refine hb.trans ?_
      rw [div_le_iff₀ hδ]
      nlinarith
    calc Real.sqrt (pairQuad A lam φh j.1 c c') ≤ Real.sqrt (qB ^ 2 * (1 - etaB)) :=
          Real.sqrt_le_sqrt hpq
      _ = qB * Real.sqrt (1 - etaB) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hqB]
  rw [div_le_iff₀ hsq]
  exact hqj.trans (mul_le_mul_of_nonneg_left hsB hqB)

lemma frob_bound (W : Matrix (Fin m) (Fin K) ℝ) (b : Fin K → ℝ) :
    (W *ᵥ b) ⬝ᵥ (W *ᵥ b) ≤ (∑ l, ∑ c, W l c ^ 2) * (b ⬝ᵥ b) := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W l) b
  simpa [sq, Finset.sum_mul] using this

/-- `λ_max(M)` bound. -/
lemma lmax_le (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (R : Matrix (Fin m) (Fin m) ℝ) {etaB δ : ℝ} (hδ : 0 < δ)
    (he : eta A lam i φh ≤ etaB) (hηB : etaB < 1)
    (hpd : ∀ u, δ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R * Hfull A lam φh * Rᵀ) *ᵥ u) {LB : ℝ} (hLB : 0 ≤ LB)
    (hL : ∑ l, ∑ c, (R * (A i)ᵀ) l c ^ 2 ≤ δ * (1 - etaB) * LB) :
    lmax (Mmat A lam i φh) ≤ LB := by
  have hP : 0 < δ * (1 - etaB) := mul_pos hδ (by linarith)
  unfold lmax
  refine Real.iSup_le (fun b => ?_) hLB
  have hb := b.2
  have h1 : b.1 ⬝ᵥ Mmat A lam i φh *ᵥ b.1 = qf (Nmat A lam i φh)⁻¹ ((A i)ᵀ *ᵥ b.1) := by
    rw [qf_inv_AT]; rfl
  rw [h1]
  have h2 := Ninv_bound hlam hH hη R hδ he hpd ((A i)ᵀ *ᵥ b.1)
  have h3 := frob_bound (R * (A i)ᵀ) b.1
  rw [hb, mul_one, ← Matrix.mulVec_mulVec] at h3
  have : qf (Nmat A lam i φh)⁻¹ ((A i)ᵀ *ᵥ b.1) * (δ * (1 - etaB)) ≤ LB * (δ * (1 - etaB)) := by
    nlinarith
  exact le_of_mul_le_mul_right this hP

/-- `γ` bound. -/
lemma gam_le (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (R : Matrix (Fin m) (Fin m) ℝ) {etaB δ : ℝ} (hδ : 0 < δ)
    (he : eta A lam i φh ≤ etaB) (hηB : etaB < 1)
    (hpd : ∀ u, δ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R * Hfull A lam φh * Rᵀ) *ᵥ u) {γB : ℝ} (hγB : 0 ≤ γB)
    (gc gr : Fin m → ℝ) (hg : ∀ a, |ghat A y lam i φh a - gc a| ≤ gr a)
    (hγ : ∑ l, (|(R *ᵥ gc) l| + (R.map abs *ᵥ gr) l) ^ 2 ≤ γB ^ 2 * (δ * (1 - etaB))) :
    gam A y lam i φh ≤ γB := by
  have hP : 0 < δ * (1 - etaB) := mul_pos hδ (by linarith)
  have h2 := Ninv_bound hlam hH hη R hδ he hpd (ghat A y lam i φh)
  have hRg : ∀ l, |(R *ᵥ ghat A y lam i φh) l| ≤ |(R *ᵥ gc) l| + (R.map abs *ᵥ gr) l := by
    intro l
    have := encl_mulVec' R (ghat A y lam i φh) gc gr hg l
    have h5 := abs_sub_abs_le_abs_sub ((R *ᵥ ghat A y lam i φh) l) ((R *ᵥ gc) l)
    linarith
  have h3 := dot_le_of_abs _ _ hRg
  have : qf (Nmat A lam i φh)⁻¹ (ghat A y lam i φh) * (δ * (1 - etaB)) ≤
      γB ^ 2 * (δ * (1 - etaB)) := by linarith
  have h4 := le_of_mul_le_mul_right this hP
  unfold gam
  calc Real.sqrt (qf (Nmat A lam i φh)⁻¹ (ghat A y lam i φh)) ≤ Real.sqrt (γB ^ 2) :=
        Real.sqrt_le_sqrt h4
    _ = γB := Real.sqrt_sq hγB

end Formal.Stats.CertifiedALOFloat
