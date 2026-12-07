import Mathlib
import Formal.Stats.CertifiedALO.Woodbury

/-!
# Certified ALO, part 10: `η_i` is the largest eigenvalue of `S_i Γ_i`; Result 2

* `eta_isGreatest_eigenvalue`: the quantity `η_i` (defined as the largest generalised Rayleigh
  quotient) is a real eigenvalue of `S_i Γ_i`, it is `≥ 0`, and every real eigenvalue of
  `S_i Γ_i` is `≤ η_i`. This is the manuscript's `η_i = λ_max(S_i Γ_i)`.
* `result2_sharpness` and `exact_of_gamma_zero`: the a-posteriori sharpness corollary and the
  `γ = 0` case.
-/

namespace Formal.Stats.CertifiedALO

open Finset Matrix

variable {n m K : ℕ} [NeZero K] {A : Fin n → Matrix (Fin K) (Fin m) ℝ} {y : Fin n → Fin K}
  {lam : Fin m → ℝ} {i : Fin n} {φh : Fin m → ℝ}

lemma Si_one : Si A i φh *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  have hs := sum_sm (A i *ᵥ φh)
  have hent : ∀ c c', Si A i φh c c' =
      (if c = c' then sm (A i *ᵥ φh) c else 0) - sm (A i *ᵥ φh) c * sm (A i *ᵥ φh) c' := by
    intro c c'
    simp [Si, covMat, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  funext c
  simp only [Matrix.mulVec, dotProduct, hent, mul_one, Pi.zero_apply, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.mul_sum, hs]; ring

lemma exists_zero_eigenvector :
    ∃ w : Fin K → ℝ, w ≠ 0 ∧ (Si A i φh * Gam A lam φh i) *ᵥ w = 0 := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective (Si A i φh * Gam A lam φh i).mulVec := by
    intro a b hab
    by_contra hne
    exact hcon (a - b) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, hab, sub_self])
  have hu : IsUnit (Si A i φh * Gam A lam φh i) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hSu : IsUnit (Si A i φh) := isUnit_of_mul_isUnit_left hu
  have hSinj := Matrix.mulVec_injective_iff_isUnit.mpr hSu
  have h1 : (fun _ : Fin K => (1 : ℝ)) = 0 := hSinj (by rw [Si_one, Matrix.mulVec_zero])
  have := congrFun h1 ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
  simp at this

/-- Every real eigenvalue of `S_i Γ_i` is at most `η_i`. -/
theorem eigenvalue_le_eta (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (t : ℝ) (w : Fin K → ℝ) (hw : w ≠ 0) (hev : (Si A i φh * Gam A lam φh i) *ᵥ w = t • w) :
    t ≤ eta A lam i φh := by
  by_cases ht : t ≤ 0
  · exact ht.trans (eta_nonneg hH)
  · replace ht := not_le.mp ht
    set v := (Hfull A lam φh)⁻¹ *ᵥ ((A i)ᵀ *ᵥ w) with hv
    have hAv : A i *ᵥ v = Gam A lam φh i *ᵥ w := by
      unfold Gam; simp only [hv, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hSAv : Si A i φh *ᵥ (A i *ᵥ v) = t • w := by
      rw [hAv, Matrix.mulVec_mulVec, hev]
    have hHv : Hfull A lam φh *ᵥ v = (A i)ᵀ *ᵥ w := by
      rw [hv]; exact posDef_mulVec_inv hH _
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero] at hSAv
      have : t • w = 0 := hSAv.symm
      rcases smul_eq_zero.mp this with h | h
      · exact ht.ne' h
      · exact hw h
    have hq := posDef_pos hH hv0
    have h1 : (A i *ᵥ v) ⬝ᵥ Si A i φh *ᵥ (A i *ᵥ v) = t * qf (Hfull A lam φh) v := by
      rw [hSAv, dotProduct_smul, smul_eq_mul]
      unfold qf
      rw [hHv, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h2 := ratio_le_eta hlam hH (i := i) v
    rw [h1] at h2
    exact le_of_mul_le_mul_right h2 hq


/-- **`η_i = λ_max(S_i Γ_i)`.** `η_i` is a real eigenvalue of `S_i Γ_i` and every real eigenvalue
of `S_i Γ_i` is at most `η_i`; also `η_i ≥ 0`. -/
theorem eta_isGreatest_eigenvalue (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef) :
    IsGreatest {t : ℝ | ∃ w : Fin K → ℝ, w ≠ 0 ∧
      (Si A i φh * Gam A lam φh i) *ᵥ w = t • w} (eta A lam i φh) ∧ 0 ≤ eta A lam i φh := by
  refine ⟨⟨?_, fun t ⟨w, hw, hev⟩ => eigenvalue_le_eta hlam hH t w hw hev⟩, eta_nonneg hH⟩
  rcases (eta_nonneg (A := A) (lam := lam) (i := i) hH).eq_or_lt with h0 | hpos
  · obtain ⟨w, hw, hz⟩ := exists_zero_eigenvector (A := A) (lam := lam) (i := i) (φh := φh)
    exact ⟨w, hw, by rw [← h0, zero_smul]; exact hz⟩
  · set H := Hfull A lam φh with hHdef
    have hne : Nonempty {v : Fin m → ℝ // v ≠ 0} := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : eta A lam i φh = 0 := by unfold eta; exact Real.iSup_of_isEmpty _
      linarith
    obtain ⟨⟨v1, hv1⟩⟩ := hne
    set E : Set (Fin m → ℝ) := {v | qf H v = 1} with hE
    have hEc : IsCompact E := by
      refine (isCompact_nball hH 0 1).of_isClosed_subset ?_ ?_
      · exact isClosed_eq (continuous_qf H) continuous_const
      · intro v hv; simp [hE] at hv; simp [hv]
    have hEne : E.Nonempty := by
      have hp := posDef_pos hH hv1
      obtain ⟨r, e, hr, he, hre, _⟩ := unit_decomp (N := H) v1 hp
      exact ⟨e, he⟩
    have hqS : ∀ v, (A i *ᵥ v) ⬝ᵥ Si A i φh *ᵥ (A i *ᵥ v) = qf ((A i)ᵀ * Si A i φh * A i) v :=
      fun v => (quadSi_eq A i φh v).symm
    obtain ⟨v0, hv0, hmax⟩ := hEc.exists_isMaxOn hEne (continuous_qf ((A i)ᵀ * Si A i φh * A i)).continuousOn
    set η0 := qf ((A i)ᵀ * Si A i φh * A i) v0 with hη0
    have hbound : ∀ v, qf ((A i)ᵀ * Si A i φh * A i) v ≤ η0 * qf H v := by
      intro v
      by_cases hv : v = 0
      · subst hv; simp [qf]
      · have hp := posDef_pos hH hv
        obtain ⟨r, e, hr, he, hre, hr2⟩ := unit_decomp (N := H) v hp
        have h1 := hmax (show e ∈ E from he)
        simp only [Set.mem_setOf_eq] at h1
        rw [← hre, qf_smul, qf_smul, he, mul_one]
        nlinarith [sq_nonneg r]
    haveI : Nonempty {v : Fin m → ℝ // v ≠ 0} := ⟨⟨v1, hv1⟩⟩
    have heta : eta A lam i φh = η0 := by
      apply le_antisymm
      · refine ciSup_le fun v => ?_
        have hp := posDef_pos hH v.2
        rw [div_le_iff₀ hp, hqS]
        exact hbound v.1
      · have hb : BddAbove (Set.range fun v : {v : Fin m → ℝ // v ≠ 0} =>
            ((A i *ᵥ v.1) ⬝ᵥ Si A i φh *ᵥ (A i *ᵥ v.1)) / qf H v.1) :=
          ⟨1, by rintro _ ⟨w, rfl⟩; exact eta_ratio_le_one hlam hH w⟩
        have hv0ne : v0 ≠ 0 := by
          intro h; subst h; simp [hE, qf] at hv0
        have := le_ciSup hb ⟨v0, hv0ne⟩
        have hv0' : qf H v0 = 1 := hv0
        rw [hv0', div_one] at this
        calc η0 = (A i *ᵥ v0) ⬝ᵥ Si A i φh *ᵥ (A i *ᵥ v0) := (hqS v0).symm
          _ ≤ eta A lam i φh := this
    rw [heta] at hpos ⊢
    -- the kernel of η0 H - A'SA contains v0
    set Mx : Matrix (Fin m) (Fin m) ℝ := η0 • H - (A i)ᵀ * Si A i φh * A i with hMx
    have hMs : Mxᵀ = Mx := by
      have hSs : (Si A i φh)ᵀ = Si A i φh := covMat_symm _
      rw [hMx, Matrix.transpose_sub, Matrix.transpose_smul, hHdef, Hfull_symm,
        Matrix.transpose_mul, Matrix.transpose_mul, hSs, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    have hMq : ∀ v, qf Mx v = η0 * qf H v - qf ((A i)ᵀ * Si A i φh * A i) v := by
      intro v
      simp only [hMx, qf, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    have hMpsd : ∀ v, 0 ≤ qf Mx v := fun v => by rw [hMq]; linarith [hbound v]
    have hMv0 : qf Mx v0 = 0 := by
      rw [hMq]; have : qf H v0 = 1 := hv0
      rw [this]; ring
    have hker : Mx *ᵥ v0 = 0 := by
      have h1 := fun x => cs_psd hMs hMpsd x v0
      have h2 : ∀ x, (x ⬝ᵥ Mx *ᵥ v0) = 0 := by
        intro x
        have := h1 x
        rw [hMv0, mul_zero] at this
        exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
      exact dotProduct_self_eq_zero.mp (h2 _)
    have hkey : (A i)ᵀ *ᵥ (Si A i φh *ᵥ (A i *ᵥ v0)) = η0 • (H *ᵥ v0) := by
      have : η0 • (H *ᵥ v0) - (A i)ᵀ *ᵥ (Si A i φh *ᵥ (A i *ᵥ v0)) = 0 := by
        rw [← hker, hMx, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
      exact (sub_eq_zero.mp this).symm
    set w := Si A i φh *ᵥ (A i *ᵥ v0) with hw
    have hwne : w ≠ 0 := by
      intro h0'
      have : η0 = 0 := by
        have h3 : η0 = (A i *ᵥ v0) ⬝ᵥ w := by rw [hη0, ← hqS]
        rw [h3, h0', dotProduct_zero]
      linarith
    refine ⟨w, hwne, ?_⟩
    have : (A i)ᵀ *ᵥ w = η0 • (H *ᵥ v0) := hkey
    show (Si A i φh * Gam A lam φh i) *ᵥ w = η0 • w
    have e : Gam A lam φh i *ᵥ w = η0 • (A i *ᵥ v0) := by
      unfold Gam
      rw [← hHdef, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_smul,
        posDef_inv_mulVec hH, Matrix.mulVec_smul]
    rw [← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul]


/-- **Result 2 (a-posteriori sharpness).** If `r₂ < ‖c‖` then `z*_i ≠ z~_i` and the ratio of the
certified logit bound `‖c‖ + r₂` to the true error `‖z*_i - z~_i‖` is at most
`(‖c‖ + r₂)/(‖c‖ - r₂)`. -/
theorem result2_sharpness (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (ha : acert A y lam i φh < 1) (φs : Fin m → ℝ)
    (hmin : ∀ φ, Gobj A y lam i φs ≤ Gobj A y lam i φ)
    (hr : rTwo A y lam i φh < l2 (cvec A y lam i φh)) :
    0 < l2 (A i *ᵥ φs - A i *ᵥ phiT A y lam i φh) ∧
    (l2 (cvec A y lam i φh) + rTwo A y lam i φh) / l2 (A i *ᵥ φs - A i *ᵥ phiT A y lam i φh) ≤
      (l2 (cvec A y lam i φh) + rTwo A y lam i φh) /
        (l2 (cvec A y lam i φh) - rTwo A y lam i φh) :=
  (triangle_sharpness _ _ _ _ (thm1_ii hlam hH hη ha φs hmin).1).2.2 hr

/-- **Result 2 (`γ = 0`).** If `γ = 0` then `ĝ = 0` and the ALO point `φ~` is the exact
minimiser of the leave-`i`-out objective. -/
theorem exact_of_gamma_zero (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (hγ : gam A y lam i φh = 0) :
    ghat A y lam i φh = 0 ∧ ∀ φ, Gobj A y lam i (phiT A y lam i φh) ≤ Gobj A y lam i φ := by
  have hN := Nmat_posDef hlam hH hη
  have ha : acert A y lam i φh < 1 := by unfold acert; rw [hγ]; simp
  have hg2 := gam_sq (y := y) hlam hH hη
  rw [hγ] at hg2
  have hg0 : ghat A y lam i φh = 0 := by
    by_contra hne
    have := posDef_pos hN.inv hne
    simp only [qf] at this hg2
    linarith [this]
  refine ⟨hg0, ?_⟩
  obtain ⟨_, ⟨φs, hφs, _⟩, hloc⟩ := thm1_i (y := y) hlam hH hη ha
  have htau : tau A y lam i φh = 0 := by
    rcases tau_cases (A := A) (y := y) (lam := lam) (i := i) (φh := φh) with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h, hγ]; simp
    · rw [h, hγ]; simp
  have h1 := hloc φs hφs
  rw [htau] at h1
  have h2 : qf (Nmat A lam i φh) (φs - phiT A y lam i φh) ≤ 0 := by
    have := (Real.sqrt_le_iff.mp h1).2
    simpa using this
  have h3 : φs - phiT A y lam i φh = 0 := by
    by_contra hne
    have := posDef_pos hN hne
    linarith
  have h4 : φs = phiT A y lam i φh := sub_eq_zero.mp h3
  rw [← h4]
  exact hφs

/-- **Corollary (the headline bound).** For every minimiser `φ*`, the exact leave-`i`-out logits
are within `√λ_max(M) · τ` of the ALO logits: `‖z*_i - z~_i‖₂ ≤ √λ_max(M) · (-ln(1-a)/q)`. -/
theorem logit_error_le_tau (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (ha : acert A y lam i φh < 1) (φs : Fin m → ℝ)
    (hmin : ∀ φ, Gobj A y lam i φs ≤ Gobj A y lam i φ) :
    l2 (A i *ᵥ φs - A i *ᵥ phiT A y lam i φh) ≤
      Real.sqrt (lmax (Mmat A lam i φh)) * tau A y lam i φh := by
  have hN := Nmat_posDef hlam hH hη
  obtain ⟨_, _, hloc⟩ := thm1_i (y := y) hlam hH hη ha
  have hn := hloc φs hmin
  set u := φs - phiT A y lam i φh with hu
  set b := A i *ᵥ u with hb
  have hbeq : A i *ᵥ φs - A i *ᵥ phiT A y lam i φh = b := by
    rw [hb, hu, Matrix.mulVec_sub]
  rw [hbeq]
  have hτ := tau_nonneg (y := y) (lam := lam) (i := i) (φh := φh) ha
  have hx : (A i)ᵀ *ᵥ b ⬝ᵥ u = b ⬝ᵥ b := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have hcs := cs_dual hN ((A i)ᵀ *ᵥ b) u
  have hqM : qf (Nmat A lam i φh)⁻¹ ((A i)ᵀ *ᵥ b) = qf (Mmat A lam i φh) b := by
    rw [qf_inv_AT]; rfl
  rw [hx, hqM] at hcs
  have hray := rayleigh_le (Mmat A lam i φh) b
  have hqu : qf (Nmat A lam i φh) u ≤ tau A y lam i φh ^ 2 := (Real.sqrt_le_iff.mp hn).2
  have hMb : 0 ≤ qf (Mmat A lam i φh) b := by
    have := posDef_psd hN.inv ((A i)ᵀ *ᵥ b); rw [hqM] at this; exact this
  have hBB : (b ⬝ᵥ b) ^ 2 ≤ lmax (Mmat A lam i φh) * (b ⬝ᵥ b) * tau A y lam i φh ^ 2 := by
    calc (b ⬝ᵥ b) ^ 2 ≤ qf (Mmat A lam i φh) b * qf (Nmat A lam i φh) u := hcs
      _ ≤ (lmax (Mmat A lam i φh) * (b ⬝ᵥ b)) * tau A y lam i φh ^ 2 :=
          mul_le_mul hray hqu (posDef_psd hN u) (hMb.trans hray)
  by_cases h0 : b ⬝ᵥ b = 0
  · rw [l2_eq_sqrt, h0]; simp only [Real.sqrt_zero]; exact mul_nonneg (Real.sqrt_nonneg _) hτ
  · have hBp : 0 < b ⬝ᵥ b := lt_of_le_of_ne (dot_self_nonneg' b) (Ne.symm h0)
    have h1 : b ⬝ᵥ b ≤ lmax (Mmat A lam i φh) * tau A y lam i φh ^ 2 := by nlinarith
    have hlm : 0 ≤ lmax (Mmat A lam i φh) := by
      by_contra hneg
      have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le (sq_nonneg (tau A y lam i φh))
      linarith
    rw [l2_eq_sqrt]
    calc Real.sqrt (b ⬝ᵥ b) ≤ Real.sqrt (lmax (Mmat A lam i φh) * tau A y lam i φh ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = Real.sqrt (lmax (Mmat A lam i φh)) * tau A y lam i φh := by
          rw [Real.sqrt_mul hlm, Real.sqrt_sq hτ]

end Formal.Stats.CertifiedALO
