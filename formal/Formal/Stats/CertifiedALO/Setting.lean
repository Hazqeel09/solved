import Mathlib
import Formal.Stats.CertifiedALO.Objective
import Formal.Stats.CertifiedALO.LinAlg

/-!
# Certified ALO, part 4: the certificate quantities and Lemma 3 (a), (d)

Definitions of `H`, `N`, `Γ_j`, `q_j`, `η_i`, the ALO step `d`, `γ`, `ρ`, `q`, `a`, `τ`, `κ`
exactly as in the manuscript, and the consequences of `η_i < 1`: `N ≥ (1-η_i) H`, positive
definiteness of `N`, the range bound `range(A_j u) ≤ q ‖u‖_N` and the `N⁻¹ ≤ H⁻¹/(1-η)` order.
-/

namespace Formal.Stats.CertifiedALO

open Finset Matrix

variable {n m K : ℕ} [NeZero K]

section defs

variable (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (y : Fin n → Fin K) (lam : Fin m → ℝ)
  (i : Fin n) (φh : Fin m → ℝ)

/-- `H = Hess F(φ̂)` (all samples). -/
noncomputable def Hfull : Matrix (Fin m) (Fin m) ℝ := hessS A lam Finset.univ φh

/-- `S_i = diag π_i - π_i π_i'` at `φ̂`. -/
noncomputable def Si : Matrix (Fin K) (Fin K) ℝ := covMat (A i *ᵥ φh)

/-- `N = H - A_i' S_i A_i` (Hessian of the leave-`i`-out objective at `φ̂`). -/
noncomputable def Nmat : Matrix (Fin m) (Fin m) ℝ := Hfull A lam φh - (A i)ᵀ * Si A i φh * A i

/-- `Γ_j = A_j H⁻¹ A_j'`. -/
noncomputable def Gam (j : Fin n) : Matrix (Fin K) (Fin K) ℝ :=
  A j * (Hfull A lam φh)⁻¹ * (A j)ᵀ

/-- `(e_c - e_c')' Γ_j (e_c - e_c')`. -/
noncomputable def pairQuad (j : Fin n) (c c' : Fin K) : ℝ :=
  (Pi.single c (1 : ℝ) - Pi.single c' 1) ⬝ᵥ
    (Gam A lam φh j) *ᵥ (Pi.single c (1 : ℝ) - Pi.single c' 1)

/-- `q_j = max_{c<c'} ((e_c - e_c')' Γ_j (e_c - e_c'))^{1/2}` (the maximum over all ordered
pairs is the same since the form is symmetric and vanishes on the diagonal). -/
noncomputable def qj (j : Fin n) : ℝ :=
  ⨆ c : Fin K, ⨆ c' : Fin K, Real.sqrt (pairQuad A lam φh j c c')

/-- `η_i = λ_max(S_i Γ_i)`, realised as the largest generalised Rayleigh quotient
`max_v (A_i v)' S_i (A_i v) / (v' H v)` (see `eta_isGreatest_eigenvalue`). -/
noncomputable def eta : ℝ :=
  ⨆ v : {v : Fin m → ℝ // v ≠ 0},
    ((A i *ᵥ v.1) ⬝ᵥ Si A i φh *ᵥ (A i *ᵥ v.1)) / qf (Hfull A lam φh) v.1

/-- `q = max_{j≠i} q_j / sqrt(1 - η_i)`. -/
noncomputable def qbar : ℝ :=
  ⨆ j : {j : Fin n // j ≠ i}, qj A lam φh j.1 / Real.sqrt (1 - eta A lam i φh)

/-- `g_i = π_i - e_{y_i}`. -/
noncomputable def gi : Fin K → ℝ := sm (A i *ᵥ φh) - Pi.single (y i) 1

/-- The ALO step `d = N⁻¹ A_i' g_i`. -/
noncomputable def dstep : Fin m → ℝ := (Nmat A lam i φh)⁻¹ *ᵥ ((A i)ᵀ *ᵥ gi A y i φh)

/-- The ALO point `φ~ = φ̂ + d`. -/
noncomputable def phiT : Fin m → ℝ := φh + dstep A y lam i φh

/-- `ĝ = ∇G(φ~)`, computed exactly. -/
noncomputable def ghat : Fin m → ℝ := gradS A y lam (Finset.univ.erase i) (phiT A y lam i φh)

/-- `γ = (ĝ' N⁻¹ ĝ)^{1/2}`. -/
noncomputable def gam : ℝ := Real.sqrt (qf (Nmat A lam i φh)⁻¹ (ghat A y lam i φh))

/-- `ρ = max_{j≠i} range(A_j d)`. -/
noncomputable def rho : ℝ := maxRng A i (dstep A y lam i φh)

/-- `a = q γ e^ρ`. -/
noncomputable def acert : ℝ :=
  qbar A lam i φh * gam A y lam i φh * Real.exp (rho A y lam i φh)

/-- `τ = -ln(1-a)/q` (`τ = γ e^ρ` if `q = 0`). -/
noncomputable def tau : ℝ :=
  if qbar A lam i φh = 0 then gam A y lam i φh * Real.exp (rho A y lam i φh)
  else -Real.log (1 - acert A y lam i φh) / qbar A lam i φh

/-- `κ = ρ + q τ`. -/
noncomputable def kappa : ℝ := rho A y lam i φh + qbar A lam i φh * tau A y lam i φh

/-- The leave-`i`-out objective `G`. -/
noncomputable def Gobj (φ : Fin m → ℝ) : ℝ := objS A y lam (Finset.univ.erase i) φ

end defs

section lemma3

variable (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (y : Fin n → Fin K) (lam : Fin m → ℝ)
  (i : Fin n) (φh : Fin m → ℝ)

lemma covMat_symm (z : Fin K → ℝ) : (covMat z)ᵀ = covMat z := by
  unfold covMat
  rw [Matrix.transpose_sub, Matrix.diagonal_transpose, Matrix.transpose_vecMulVec]

lemma hessS_symm (s : Finset (Fin n)) (φ : Fin m → ℝ) : (hessS A lam s φ)ᵀ = hessS A lam s φ := by
  unfold hessS
  rw [Matrix.transpose_add, Matrix.transpose_sum, Matrix.diagonal_transpose]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, covMat_symm, Matrix.transpose_transpose,
    Matrix.mul_assoc]

lemma Nmat_eq : Nmat A lam i φh = hessS A lam (Finset.univ.erase i) φh := by
  have := Finset.add_sum_erase Finset.univ
    (fun j => (A j)ᵀ * covMat (A j *ᵥ φh) * A j) (Finset.mem_univ i)
  unfold Nmat Hfull Si hessS
  rw [← this]
  abel

lemma qf_Nmat (w : Fin m → ℝ) : qf (Nmat A lam i φh) w = hessQ A lam i φh w := by
  rw [Nmat_eq]; rfl

lemma Nmat_symm : (Nmat A lam i φh)ᵀ = Nmat A lam i φh := by
  rw [Nmat_eq, hessS_symm]

lemma quadSi_eq (v : Fin m → ℝ) :
    qf ((A i)ᵀ * Si A i φh * A i) v = (A i *ᵥ v) ⬝ᵥ Si A i φh *ᵥ (A i *ᵥ v) := by
  unfold qf
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

lemma quadSi_nonneg (v : Fin m → ℝ) : 0 ≤ (A i *ᵥ v) ⬝ᵥ Si A i φh *ᵥ (A i *ᵥ v) := by
  unfold Si
  rw [← pvar_eq_quad]
  exact pvar_nonneg _ _ fun c => (sm_pos _ c).le

lemma qf_Hfull (v : Fin m → ℝ) :
    qf (Hfull A lam φh) v = qf (Nmat A lam i φh) v + (A i *ᵥ v) ⬝ᵥ Si A i φh *ᵥ (A i *ᵥ v) := by
  rw [← quadSi_eq]
  unfold Nmat qf
  simp only [Matrix.sub_mulVec, dotProduct_sub]
  ring

lemma qf_Nmat_nonneg (hlam : ∀ a, 0 ≤ lam a) (v : Fin m → ℝ) :
    0 ≤ qf (Nmat A lam i φh) v := by
  rw [qf_Nmat]; exact hessQ_nonneg A lam hlam i φh v

variable {A lam i φh}

lemma eta_ratio_le_one (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (v : {v : Fin m → ℝ // v ≠ 0}) :
    ((A i *ᵥ v.1) ⬝ᵥ Si A i φh *ᵥ (A i *ᵥ v.1)) / qf (Hfull A lam φh) v.1 ≤ 1 := by
  have hpos := posDef_pos hH v.2
  rw [div_le_one hpos]
  have := qf_Hfull A lam i φh v.1
  have := qf_Nmat_nonneg A lam i φh hlam v.1
  linarith

lemma ratio_le_eta (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef) (v : Fin m → ℝ) :
    (A i *ᵥ v) ⬝ᵥ Si A i φh *ᵥ (A i *ᵥ v) ≤ eta A lam i φh * qf (Hfull A lam φh) v := by
  by_cases hv : v = 0
  · subst hv; simp [qf]
  · have hpos := posDef_pos hH hv
    have hb : BddAbove (Set.range fun v : {v : Fin m → ℝ // v ≠ 0} =>
        ((A i *ᵥ v.1) ⬝ᵥ Si A i φh *ᵥ (A i *ᵥ v.1)) / qf (Hfull A lam φh) v.1) :=
      ⟨1, by rintro _ ⟨w, rfl⟩; exact eta_ratio_le_one hlam hH w⟩
    have := le_ciSup hb ⟨v, hv⟩
    unfold eta
    rw [← div_le_iff₀ hpos]
    exact this

lemma eta_nonneg (hH : (Hfull A lam φh).PosDef) : 0 ≤ eta A lam i φh :=
  Real.iSup_nonneg fun v => div_nonneg (quadSi_nonneg A i φh _) (posDef_pos hH v.2).le


lemma isHermitian_of_symm {M : Matrix (Fin m) (Fin m) ℝ} (h : Mᵀ = M) : M.IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- **Lemma 3(a).** `N ≥ (1 - η_i) H` as quadratic forms. -/
lemma lemma3a (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef) (v : Fin m → ℝ) :
    (1 - eta A lam i φh) * qf (Hfull A lam φh) v ≤ qf (Nmat A lam i φh) v := by
  have h1 := ratio_le_eta hlam hH (i := i) v
  have h2 := qf_Hfull A lam i φh v
  linarith

/-- **Lemma 3(a), second half.** `η_i < 1` implies `N` is positive definite. -/
theorem Nmat_posDef (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) : (Nmat A lam i φh).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_symm (Nmat_symm A lam i φh)) ?_
  intro v hv
  have h1 := lemma3a hlam hH (i := i) v
  have h2 := posDef_pos hH hv
  have : 0 < (1 - eta A lam i φh) * qf (Hfull A lam φh) v := mul_pos (by linarith) h2
  simpa [qf] using lt_of_lt_of_le this h1

lemma Hfull_symm : (Hfull A lam φh)ᵀ = Hfull A lam φh := hessS_symm A lam _ _

/-- `N⁻¹ ≤ H⁻¹/(1 - η)` as quadratic forms (consequence of Lemma 3(a)). -/
lemma Ninv_le_Hinv (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (x : Fin m → ℝ) :
    (1 - eta A lam i φh) * qf (Nmat A lam i φh)⁻¹ x ≤ qf (Hfull A lam φh)⁻¹ x := by
  have hN := Nmat_posDef hlam hH hη
  have := dual_le (H := Hfull A lam φh) (N := Nmat A lam i φh) Hfull_symm (posDef_psd hH)
    (θ := 1 - eta A lam i φh) (c := 1) (by linarith) one_pos
    (by intro v; simpa using lemma3a hlam hH (i := i) v) (x := x)
    (w := (Nmat A lam i φh)⁻¹ *ᵥ x) (h := (Hfull A lam φh)⁻¹ *ᵥ x)
    (posDef_mulVec_inv hN x) (posDef_mulVec_inv hH x)
  simpa [qf] using this

lemma qf_inv_AT (B : Matrix (Fin K) (Fin m) ℝ) (Hi : Matrix (Fin m) (Fin m) ℝ)
    (d : Fin K → ℝ) : qf Hi (Bᵀ *ᵥ d) = d ⬝ᵥ (B * Hi * Bᵀ) *ᵥ d := by
  have : (B * Hi * Bᵀ) *ᵥ d = B *ᵥ (Hi *ᵥ (Bᵀ *ᵥ d)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [this, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rfl

lemma qj_nonneg (j : Fin n) : 0 ≤ qj A lam φh j :=
  Real.iSup_nonneg fun c => Real.iSup_nonneg fun c' => Real.sqrt_nonneg _

lemma sqrt_quad_le_qj (j : Fin n) (c c' : Fin K) :
    Real.sqrt (pairQuad A lam φh j c c') ≤ qj A lam φh j := by
  have h1 : Real.sqrt (pairQuad A lam φh j c c') ≤ ⨆ c' : Fin K, Real.sqrt (pairQuad A lam φh j c c') :=
    le_ciSup (f := fun c' => Real.sqrt (pairQuad A lam φh j c c')) (Set.finite_range _).bddAbove c'
  refine h1.trans ?_
  exact le_ciSup (f := fun c => ⨆ c' : Fin K, Real.sqrt (pairQuad A lam φh j c c'))
    (Set.finite_range _).bddAbove c


lemma diff_eq_dot (B : Matrix (Fin K) (Fin m) ℝ) (u : Fin m → ℝ) (c c' : Fin K) :
    (B *ᵥ u) c - (B *ᵥ u) c' = (Bᵀ *ᵥ (Pi.single c (1 : ℝ) - Pi.single c' 1)) ⬝ᵥ u := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, sub_dotProduct,
    dot_single_one, dot_single_one]

lemma pairQuad_eq (j : Fin n) (c c' : Fin K) :
    pairQuad A lam φh j c c' =
      qf (Hfull A lam φh)⁻¹ ((A j)ᵀ *ᵥ (Pi.single c (1 : ℝ) - Pi.single c' 1)) := by
  rw [qf_inv_AT]; rfl

/-- **Lemma 3(d).** For `j ≠ i`: `range(A_j u) ≤ q_j (1 - η_i)^{-1/2} ‖u‖_N`. -/
theorem lemma3d (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (j : Fin n) (u : Fin m → ℝ) :
    rng (A j *ᵥ u) ≤ qj A lam φh j / Real.sqrt (1 - eta A lam i φh) *
      nnorm (Nmat A lam i φh) u := by
  have hN := Nmat_posDef hlam hH hη
  have h1η : 0 < 1 - eta A lam i φh := by linarith
  have hsq : 0 < Real.sqrt (1 - eta A lam i φh) := Real.sqrt_pos.mpr h1η
  have hq0 := qj_nonneg (A := A) (lam := lam) (φh := φh) j
  have hB : 0 ≤ qj A lam φh j / Real.sqrt (1 - eta A lam i φh) * nnorm (Nmat A lam i φh) u :=
    mul_nonneg (div_nonneg hq0 hsq.le) (Real.sqrt_nonneg _)
  refine rng_le _ _ hB fun c c' => ?_
  rw [diff_eq_dot]
  set x := (A j)ᵀ *ᵥ (Pi.single c (1 : ℝ) - Pi.single c' 1) with hx
  have hcs := cs_dual hN x u
  have hqH : qf (Hfull A lam φh)⁻¹ x ≤ qj A lam φh j ^ 2 := by
    rw [← pairQuad_eq]
    have hnn : 0 ≤ pairQuad A lam φh j c c' := by
      rw [pairQuad_eq]; exact posDef_psd hH.inv _
    calc pairQuad A lam φh j c c' = Real.sqrt (pairQuad A lam φh j c c') ^ 2 :=
          (Real.sq_sqrt hnn).symm
      _ ≤ qj A lam φh j ^ 2 := by
          have := sqrt_quad_le_qj (A := A) (lam := lam) (φh := φh) j c c'
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
  have hN1 := Ninv_le_Hinv hlam hH hη x
  have hQ : 0 ≤ qf (Nmat A lam i φh) u := posDef_psd hN u
  have h2 : (x ⬝ᵥ u) ^ 2 ≤ (qj A lam φh j ^ 2 / (1 - eta A lam i φh)) * qf (Nmat A lam i φh) u := by
    have : qf (Nmat A lam i φh)⁻¹ x ≤ qj A lam φh j ^ 2 / (1 - eta A lam i φh) := by
      rw [le_div_iff₀ h1η]; nlinarith
    exact hcs.trans (mul_le_mul_of_nonneg_right this hQ)
  have h3 : |x ⬝ᵥ u| ≤ Real.sqrt ((qj A lam φh j ^ 2 / (1 - eta A lam i φh)) *
      qf (Nmat A lam i φh) u) := Real.abs_le_sqrt h2
  have h4 : Real.sqrt ((qj A lam φh j ^ 2 / (1 - eta A lam i φh)) * qf (Nmat A lam i φh) u) =
      qj A lam φh j / Real.sqrt (1 - eta A lam i φh) * nnorm (Nmat A lam i φh) u := by
    rw [Real.sqrt_mul (div_nonneg (sq_nonneg _) h1η.le), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hq0]
    rfl
  exact (le_abs_self _).trans (h3.trans h4.le)

/-- `range(A_j u) ≤ q ‖u‖_N` for `j ≠ i` with the manuscript's `q`. -/
theorem range_le_qbar (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (j : Fin n) (hj : j ≠ i) (u : Fin m → ℝ) :
    rng (A j *ᵥ u) ≤ qbar A lam i φh * nnorm (Nmat A lam i φh) u := by
  refine (lemma3d hlam hH hη j u).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact le_ciSup (f := fun j : {j : Fin n // j ≠ i} =>
    qj A lam φh j.1 / Real.sqrt (1 - eta A lam i φh)) (Set.finite_range _).bddAbove ⟨j, hj⟩

lemma qbar_nonneg : 0 ≤ qbar A lam i φh :=
  Real.iSup_nonneg fun j => div_nonneg (qj_nonneg j.1) (Real.sqrt_nonneg _)

end lemma3

end Formal.Stats.CertifiedALO
