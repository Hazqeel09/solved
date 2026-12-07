import Mathlib
import Formal.Stats.CertifiedALO.Loss

/-!
# Certified ALO, part 9: Lemma 3(b)-(c) and Result 3 (closed forms of the ALO point)

The exact rank-`K` Woodbury downdate is ported from `woodbury_rank_k_downdate` in
`arah/lean/Arah/CertifiedAlo.lean`; the invertibility of `I - ΓS` and `I - SΓ` from `η_i < 1`
(which that file takes as hypotheses) is proved here.
-/

namespace Formal.Stats.CertifiedALO

open Finset Matrix

/-- Ported (credit: `arah/lean/Arah/CertifiedAlo.lean`, `woodbury_rank_k_downdate`): exact
rank-`K` Woodbury downdate. -/
theorem woodbury_rank_k_downdate {m K : ℕ}
    (H : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin K) (Fin m) ℝ) (S : Matrix (Fin K) (Fin K) ℝ)
    (hH : IsUnit H.det) (hH_sym : H.IsSymm)
    (hGS : IsUnit (1 - A * H⁻¹ * Aᵀ * S).det)
    (hSG : IsUnit (1 - S * (A * H⁻¹ * Aᵀ)).det)
    (g : Fin m → ℝ) :
    let Γ := A * H⁻¹ * Aᵀ
    let T := (1 - Γ * S)⁻¹
    let U := (1 - S * Γ)⁻¹
    let N := H - Aᵀ * S * A
    let Ninv := H⁻¹ + H⁻¹ * Aᵀ * S * T * A * H⁻¹
    let s := H⁻¹ *ᵥ g
    let av := A *ᵥ s
    let c := T *ᵥ av
    N * Ninv = 1 ∧
      Ninv * Aᵀ = H⁻¹ * Aᵀ * U ∧
      A * Ninv * Aᵀ = Γ * U ∧
      A *ᵥ (Ninv *ᵥ g) = c ∧
      g ⬝ᵥ (Ninv *ᵥ g) = g ⬝ᵥ s + av ⬝ᵥ (S *ᵥ c) := by
  intro Γ T U N Ninv s av c
  have hHHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH
  have hGST : (1 - Γ * S) * T = 1 := Matrix.mul_nonsing_inv (1 - Γ * S) hGS
  have hSGU : (1 - S * Γ) * U = 1 := Matrix.mul_nonsing_inv (1 - S * Γ) hSG
  have hUSG : U * (1 - S * Γ) = 1 := Matrix.nonsing_inv_mul (1 - S * Γ) hSG
  have hT_id : T - Γ * S * T = 1 := by
    simpa [sub_mul, one_mul] using hGST
  have hT_eq : 1 + Γ * S * T = T := by
    calc
      1 + Γ * S * T = (T - Γ * S * T) + Γ * S * T := by rw [hT_id]
      _ = T := sub_add_cancel T (Γ * S * T)
  have hpush : 1 + S * T * Γ = U := by
    have hmul : (1 - S * Γ) * (1 + S * T * Γ) = 1 := by
      calc
        (1 - S * Γ) * (1 + S * T * Γ)
            = 1 - S * Γ + S * T * Γ - S * Γ * S * T * Γ := by
              noncomm_ring
        _ = 1 - S * Γ + S * (T - Γ * S * T) * Γ := by
              noncomm_ring
        _ = 1 - S * Γ + S * 1 * Γ := by rw [hT_id]
        _ = 1 := by noncomm_ring
    calc
      1 + S * T * Γ = 1 * (1 + S * T * Γ) := (one_mul _).symm
      _ = U * (1 - S * Γ) * (1 + S * T * Γ) := by rw [hUSG]
      _ = U * ((1 - S * Γ) * (1 + S * T * Γ)) := Matrix.mul_assoc _ _ _
      _ = U := by rw [hmul, mul_one]
  have hNNinv : N * Ninv = 1 := by
    calc
      N * Ninv = (H - Aᵀ * S * A) * (H⁻¹ + H⁻¹ * Aᵀ * S * T * A * H⁻¹) := rfl
      _ = H * H⁻¹ + (H * H⁻¹) * Aᵀ * S * T * A * H⁻¹
            - Aᵀ * S * A * H⁻¹
            - Aᵀ * S * (A * H⁻¹ * Aᵀ) * S * T * A * H⁻¹ := by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
      _ = 1 + Aᵀ * S * (T - Γ * S * T) * A * H⁻¹ - Aᵀ * S * A * H⁻¹ := by
          rw [hHHinv, Matrix.one_mul]
          simp only [Γ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          abel
      _ = 1 + Aᵀ * S * (1 : Matrix (Fin K) (Fin K) ℝ) * A * H⁻¹ - Aᵀ * S * A * H⁻¹ := by
          rw [hT_id]
      _ = 1 := by simp only [Matrix.mul_one, add_sub_cancel_right]
  have hNinvAT : Ninv * Aᵀ = H⁻¹ * Aᵀ * U := by
    calc
      Ninv * Aᵀ = H⁻¹ * Aᵀ + H⁻¹ * Aᵀ * S * T * (A * H⁻¹ * Aᵀ) := by
        simp only [Ninv, Matrix.add_mul, Matrix.mul_assoc]
      _ = H⁻¹ * Aᵀ * (1 + S * T * Γ) := by
        simp only [Γ, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      _ = H⁻¹ * Aᵀ * U := by rw [hpush]
  have hANinvAT : A * Ninv * Aᵀ = Γ * U := by
    calc
      A * Ninv * Aᵀ = A * (Ninv * Aᵀ) := Matrix.mul_assoc A Ninv Aᵀ
      _ = A * (H⁻¹ * Aᵀ * U) := by rw [hNinvAT]
      _ = Γ * U := by simp only [Γ, Matrix.mul_assoc]
  have hANinvg : A *ᵥ (Ninv *ᵥ g) = c := by
    calc
      A *ᵥ (Ninv *ᵥ g)
          = (A * Ninv) *ᵥ g := Matrix.mulVec_mulVec g A Ninv
      _ = (A * H⁻¹ + (A * H⁻¹ * Aᵀ) * S * T * A * H⁻¹) *ᵥ g := by
          simp only [Ninv, Matrix.mul_add, Matrix.mul_assoc]
      _ = ((1 + Γ * S * T) * (A * H⁻¹)) *ᵥ g := by
          simp only [Γ, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = (T * (A * H⁻¹)) *ᵥ g := by rw [hT_eq]
      _ = T *ᵥ (A *ᵥ (H⁻¹ *ᵥ g)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = c := rfl
  have hHinv_sym : H⁻¹ᵀ = H⁻¹ := by
    calc
      H⁻¹ᵀ = Hᵀ⁻¹ := Matrix.transpose_nonsing_inv H
      _ = H⁻¹ := by rw [hH_sym.eq]
  have hquad : g ⬝ᵥ (Ninv *ᵥ g) = g ⬝ᵥ s + av ⬝ᵥ (S *ᵥ c) := by
    have hsplit :
        Ninv *ᵥ g = s + H⁻¹ *ᵥ (Aᵀ *ᵥ (S *ᵥ c)) := by
      simp only [Ninv, add_mulVec, s, c, av]
      congr 1
      simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hsplit, dotProduct_add]
    congr 1
    calc
      g ⬝ᵥ (H⁻¹ *ᵥ (Aᵀ *ᵥ (S *ᵥ c)))
          = (g ᵥ* H⁻¹) ⬝ᵥ (Aᵀ *ᵥ (S *ᵥ c)) := Matrix.dotProduct_mulVec _ _ _
      _ = (H⁻¹ᵀ *ᵥ g) ⬝ᵥ (Aᵀ *ᵥ (S *ᵥ c)) := by rw [← Matrix.mulVec_transpose]
      _ = s ⬝ᵥ (Aᵀ *ᵥ (S *ᵥ c)) := by rw [hHinv_sym]
      _ = (s ᵥ* Aᵀ) ⬝ᵥ (S *ᵥ c) := Matrix.dotProduct_mulVec _ _ _
      _ = av ⬝ᵥ (S *ᵥ c) := by rw [Matrix.vecMul_transpose]
  exact ⟨hNNinv, hNinvAT, hANinvAT, hANinvg, hquad⟩


section lemma3bc

variable {n m K : ℕ} [NeZero K] {A : Fin n → Matrix (Fin K) (Fin m) ℝ} {y : Fin n → Fin K}
  {lam : Fin m → ℝ} {i : Fin n} {φh : Fin m → ℝ}

lemma isUnit_det_of_ker {M : Matrix (Fin K) (Fin K) ℝ} (h : ∀ x, M *ᵥ x = 0 → x = 0) :
    IsUnit M.det := by
  refine (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)
  intro a b hab
  have : M *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
  exact sub_eq_zero.mp (h _ this)

lemma Nker (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef) (hη : eta A lam i φh < 1)
    (v : Fin m → ℝ) (hv : Nmat A lam i φh *ᵥ v = 0) : v = 0 := by
  by_contra hne
  have := posDef_pos (Nmat_posDef hlam hH hη) hne
  simp [qf, hv] at this

lemma Nmat_mulVec (v : Fin m → ℝ) :
    Nmat A lam i φh *ᵥ v =
      Hfull A lam φh *ᵥ v - (A i)ᵀ *ᵥ (Si A i φh *ᵥ (A i *ᵥ v)) := by
  unfold Nmat
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- **Lemma 3(b), invertibility.** `η_i < 1` makes `I - Γ_i S_i` and `I - S_i Γ_i` invertible. -/
theorem lemma3b_invertible (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) :
    IsUnit (1 - Gam A lam φh i * Si A i φh).det ∧ IsUnit (1 - Si A i φh * Gam A lam φh i).det := by
  have hHi := posDef_mulVec_inv hH
  constructor
  · refine isUnit_det_of_ker fun x hx => ?_
    have hx' : x = Gam A lam φh i *ᵥ (Si A i φh *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hx
      exact sub_eq_zero.mp hx
    set v := (Hfull A lam φh)⁻¹ *ᵥ ((A i)ᵀ *ᵥ (Si A i φh *ᵥ x)) with hv
    have hAv : A i *ᵥ v = x := by
      calc A i *ᵥ v = Gam A lam φh i *ᵥ (Si A i φh *ᵥ x) := by
            unfold Gam; simp only [hv, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = x := hx'.symm
    have hNv : Nmat A lam i φh *ᵥ v = 0 := by
      rw [Nmat_mulVec, hAv, hv, hHi, sub_self]
    have := Nker hlam hH hη v hNv
    rw [this, Matrix.mulVec_zero] at hAv
    exact hAv.symm
  · refine isUnit_det_of_ker fun x hx => ?_
    have hx' : x = Si A i φh *ᵥ (Gam A lam φh i *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hx
      exact sub_eq_zero.mp hx
    set v := (Hfull A lam φh)⁻¹ *ᵥ ((A i)ᵀ *ᵥ x) with hv
    have hAv : Gam A lam φh i *ᵥ x = A i *ᵥ v := by
      unfold Gam; simp only [hv, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hNv : Nmat A lam i φh *ᵥ v = 0 := by
      rw [Nmat_mulVec, ← hAv, ← hx', hv, hHi, sub_self]
    have := Nker hlam hH hη v hNv
    rw [this, Matrix.mulVec_zero] at hAv
    rw [hAv, Matrix.mulVec_zero] at hx'
    exact hx'

/-- **Lemma 3(b)-(c) and Result 3.** Assume `H ≻ 0`, `Λ ≥ 0`, `η_i < 1`. With `T = (I-ΓS)⁻¹`,
`U = (I-SΓ)⁻¹`:
`N⁻¹ = H⁻¹ + H⁻¹A'STAH⁻¹`; `N⁻¹A' = H⁻¹A'U`; `M = A N⁻¹ A' = ΓU` (symmetric PSD);
`z~_i = z_i + Γ h` with `h = U g_i`; `d = H⁻¹ A' h`; with `s = H⁻¹ĝ`, `a_v = A s`:
`c = T a_v` and `γ² = ĝ's + a_v' S T a_v`. -/
theorem lemma3_bc_result3 (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) :
    let H := Hfull A lam φh
    let S := Si A i φh
    let Γ := Gam A lam φh i
    let T := (1 - Γ * S)⁻¹
    let U := (1 - S * Γ)⁻¹
    let h := U *ᵥ gi A y i φh
    let s := H⁻¹ *ᵥ ghat A y lam i φh
    let av := A i *ᵥ s
    IsUnit (1 - Γ * S).det ∧ IsUnit (1 - S * Γ).det ∧
    (Nmat A lam i φh)⁻¹ = H⁻¹ + H⁻¹ * (A i)ᵀ * S * T * A i * H⁻¹ ∧
    (Nmat A lam i φh)⁻¹ * (A i)ᵀ = H⁻¹ * (A i)ᵀ * U ∧
    Mmat A lam i φh = Γ * U ∧ (Mmat A lam i φh)ᵀ = Mmat A lam i φh ∧
      (∀ b, 0 ≤ qf (Mmat A lam i φh) b) ∧
    A i *ᵥ phiT A y lam i φh = A i *ᵥ φh + Γ *ᵥ h ∧
    dstep A y lam i φh = H⁻¹ *ᵥ ((A i)ᵀ *ᵥ h) ∧
    cvec A y lam i φh = T *ᵥ av ∧
    gam A y lam i φh ^ 2 = ghat A y lam i φh ⬝ᵥ s + av ⬝ᵥ (S *ᵥ (T *ᵥ av)) := by
  intro H S Γ T U h s av
  obtain ⟨hGS, hSG⟩ := lemma3b_invertible (A := A) (lam := lam) (i := i) (φh := φh) hlam hH hη
  have hHu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hw := woodbury_rank_k_downdate H (A i) S hHu (Hfull_symm (A := A) (lam := lam) (φh := φh))
    hGS hSG (ghat A y lam i φh)
  obtain ⟨hNN, hNA, hANA, hAc, hq⟩ := hw
  have hN := Nmat_posDef hlam hH hη
  have hNinv : (Nmat A lam i φh)⁻¹ = H⁻¹ + H⁻¹ * (A i)ᵀ * S * T * A i * H⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    exact hNN
  have hNA' : (Nmat A lam i φh)⁻¹ * (A i)ᵀ = H⁻¹ * (A i)ᵀ * U := by
    rw [hNinv]; exact hNA
  have hM : Mmat A lam i φh = Γ * U := by
    unfold Mmat
    rw [Matrix.mul_assoc, hNA']
    show A i * (H⁻¹ * (A i)ᵀ * U) = (A i * H⁻¹ * (A i)ᵀ) * U
    simp only [Matrix.mul_assoc]
  have hd : dstep A y lam i φh = H⁻¹ *ᵥ ((A i)ᵀ *ᵥ h) := by
    unfold dstep
    rw [Matrix.mulVec_mulVec, hNA', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine ⟨hGS, hSG, hNinv, hNA', hM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Mmat
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      posDef_inv_symm hN, Matrix.mul_assoc]
  · intro b
    have := posDef_psd hN.inv ((A i)ᵀ *ᵥ b)
    rw [qf_inv_AT] at this
    exact this
  · unfold phiT
    rw [Matrix.mulVec_add, hd]
    congr 1
    show A i *ᵥ (H⁻¹ *ᵥ ((A i)ᵀ *ᵥ h)) = (A i * H⁻¹ * (A i)ᵀ) *ᵥ h
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · exact hd
  · unfold cvec
    have : (Nmat A lam i φh)⁻¹ = H⁻¹ + H⁻¹ * (A i)ᵀ * S * T * A i * H⁻¹ := hNinv
    rw [this]; exact hAc
  · have := hq
    unfold gam
    rw [Real.sq_sqrt (posDef_psd hN.inv _)]
    unfold qf
    rw [hNinv]
    exact this

end lemma3bc

end Formal.Stats.CertifiedALO
