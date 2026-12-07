import Mathlib
import Formal.Stats.CertifiedALO.Theorem1

/-!
# Certified ALO, part 7: mean-value Hessian, gradient at the minimiser, Theorem 1(ii) (second step)
-/

namespace Formal.Stats.CertifiedALO

open Finset Matrix MeasureTheory

variable {n m K : ℕ} [NeZero K]

section meanvalue

variable (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (y : Fin n → Fin K) (lam : Fin m → ℝ)
  (s : Finset (Fin n))

lemma continuous_sm_apply (c : Fin K) : Continuous (fun z : Fin K → ℝ => sm z c) := by
  unfold sm
  refine Continuous.div (Real.continuous_exp.comp (continuous_apply c))
    (continuous_finsetSum _ fun c' _ => Real.continuous_exp.comp (continuous_apply c')) fun z => ?_
  exact (Finset.sum_pos (fun c _ => Real.exp_pos _) ⟨0, Finset.mem_univ _⟩).ne'

lemma continuous_covMat_apply (c c' : Fin K) :
    Continuous (fun z : Fin K → ℝ => covMat z c c') := by
  unfold covMat
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  by_cases h : c = c'
  · simp only [h, if_true]
    exact (continuous_sm_apply c').sub ((continuous_sm_apply c').mul (continuous_sm_apply c'))
  · simp only [h, if_false]
    exact continuous_const.sub ((continuous_sm_apply c).mul (continuous_sm_apply c'))

lemma continuous_hessS_apply (a b : Fin m) :
    Continuous (fun φ : Fin m → ℝ => hessS A lam s φ a b) := by
  unfold hessS
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Continuous.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun c' _ => ?_)
    continuous_const
  refine Continuous.mul (continuous_finsetSum _ fun c _ => Continuous.mul continuous_const ?_)
    continuous_const
  exact (continuous_covMat_apply c c').comp (Continuous.matrix_mulVec continuous_const continuous_id)

lemma continuous_line (φ0 u : Fin m → ℝ) : Continuous (fun t : ℝ => φ0 + t • u) := by
  fun_prop

lemma qf_eq_sum (M : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) :
    qf M w = ∑ a, ∑ b, w a * M a b * w b := by
  unfold qf dotProduct Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma gradS_zero_of_min {p : Fin m → ℝ} (hmin : ∀ φ, objS A y lam s p ≤ objS A y lam s φ) :
    gradS A y lam s p = 0 := by
  have hdot : ∀ w, gradS A y lam s p ⬝ᵥ w = 0 := by
    intro w
    have h := hasDerivAt_objS_line A y lam s p w 0
    have hlm : IsLocalMin (fun t : ℝ => objS A y lam s (p + t • w)) 0 :=
      Filter.Eventually.of_forall fun t => by simpa using hmin (p + t • w)
    have := hlm.hasDerivAt_eq_zero h
    simpa using this
  have := hdot (gradS A y lam s p)
  exact dotProduct_self_eq_zero.mp this

/-- **Mean-value Hessian.** `P = ∫₀¹ D²G(φ₀ + t u) dt` is symmetric, satisfies
`P u = ∇G(φ₀+u) - ∇G(φ₀)`, and inherits every two-sided quadratic-form bound that holds
pointwise along the segment. -/
lemma mean_value_hessian (φ0 u : Fin m → ℝ) :
    ∃ P : Matrix (Fin m) (Fin m) ℝ, Pᵀ = P ∧
      P *ᵥ u = gradS A y lam s (φ0 + u) - gradS A y lam s φ0 ∧
      ∀ (w : Fin m → ℝ) (lo hi : ℝ),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, lo ≤ qf (hessS A lam s (φ0 + t • u)) w ∧
          qf (hessS A lam s (φ0 + t • u)) w ≤ hi) → lo ≤ qf P w ∧ qf P w ≤ hi := by
  have hcont : ∀ a b, Continuous (fun t : ℝ => hessS A lam s (φ0 + t • u) a b) := fun a b =>
    (continuous_hessS_apply A lam s a b).comp (continuous_line φ0 u)
  have hint : ∀ a b, IntervalIntegrable (fun t : ℝ => hessS A lam s (φ0 + t • u) a b) volume 0 1 :=
    fun a b => (hcont a b).intervalIntegrable _ _
  refine ⟨Matrix.of fun a b => ∫ t in (0 : ℝ)..1, hessS A lam s (φ0 + t • u) a b, ?_, ?_, ?_⟩
  · ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have := congrFun (congrFun (hessS_symm A lam s (φ0 + t • u)) a) b
    simpa using this
  · ext a
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun t : ℝ => gradS A y lam s (φ0 + t • u) ⬝ᵥ Pi.single a (1 : ℝ))
        (Pi.single a (1 : ℝ) ⬝ᵥ hessS A lam s (φ0 + t • u) *ᵥ u) t :=
      fun t _ => hasDerivAt_gradS_line_dot A y lam s φ0 u _ t
    have hint2 : IntervalIntegrable
        (fun t : ℝ => Pi.single a (1 : ℝ) ⬝ᵥ hessS A lam s (φ0 + t • u) *ᵥ u) volume 0 1 := by
      have : Continuous (fun t : ℝ => Pi.single a (1 : ℝ) ⬝ᵥ hessS A lam s (φ0 + t • u) *ᵥ u) := by
        simp only [dotProduct, Matrix.mulVec, Pi.single_apply]
        refine continuous_finsetSum _ fun b _ => ?_
        refine Continuous.mul continuous_const ?_
        exact continuous_finsetSum _ fun c _ => (hcont b c).mul continuous_const
      exact this.intervalIntegrable _ _
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint2
    simp only [zero_smul, add_zero, one_smul, dotProduct_single, mul_one] at this
    have e1 : ∀ t : ℝ, Pi.single a (1 : ℝ) ⬝ᵥ hessS A lam s (φ0 + t • u) *ᵥ u =
        ∑ b, hessS A lam s (φ0 + t • u) a b * u b := by
      intro t
      simp [dotProduct_comm, Matrix.mulVec, dotProduct, Pi.single_apply]
    simp only [e1] at this
    rw [intervalIntegral.integral_finset_sum (fun b _ => (hint a b).mul_const (u b))] at this
    have e2 : (Matrix.of fun a b => ∫ t in (0 : ℝ)..1, hessS A lam s (φ0 + t • u) a b) *ᵥ u =
        fun a => ∑ b, (∫ t in (0 : ℝ)..1, hessS A lam s (φ0 + t • u) a b) * u b := by
      funext a; simp [Matrix.mulVec, dotProduct]
    rw [e2]
    simp only [Pi.sub_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [intervalIntegral.integral_mul_const]
  · intro w lo hi h
    have hqc : Continuous (fun t : ℝ => qf (hessS A lam s (φ0 + t • u)) w) := by
      simp only [qf_eq_sum]
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
      exact (continuous_const.mul (hcont a b)).mul continuous_const
    have hq : qf (Matrix.of fun a b => ∫ t in (0 : ℝ)..1, hessS A lam s (φ0 + t • u) a b) w =
        ∫ t in (0 : ℝ)..1, qf (hessS A lam s (φ0 + t • u)) w := by
      simp only [qf_eq_sum, Matrix.of_apply]
      have hI : ∀ a b, IntervalIntegrable
          (fun t : ℝ => w a * hessS A lam s (φ0 + t • u) a b * w b) volume 0 1 := fun a b =>
        ((continuous_const.mul (hcont a b)).mul continuous_const).intervalIntegrable _ _
      have hIa : ∀ a, IntervalIntegrable
          (fun t : ℝ => ∑ b, w a * hessS A lam s (φ0 + t • u) a b * w b) volume 0 1 := fun a =>
        (continuous_finsetSum _ fun b _ =>
          (continuous_const.mul (hcont a b)).mul continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_finset_sum (fun a _ => hIa a)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [intervalIntegral.integral_finset_sum (fun b _ => hI a b)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    rw [hq]
    constructor
    · have := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one' ℝ) (intervalIntegrable_const (c := lo))
        (hqc.intervalIntegrable (μ := volume) 0 1) (fun t ht => (h t ht).1)
      simpa using this
    · have := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one' ℝ) (hqc.intervalIntegrable (μ := volume) 0 1)
        (intervalIntegrable_const (c := hi)) (fun t ht => (h t ht).2)
      simpa using this

end meanvalue


section l2

variable {K : ℕ}

/-- Euclidean norm `‖v‖₂` on `R^K`. -/
noncomputable def l2 (v : Fin K → ℝ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin K))‖

lemma l2_nonneg (v : Fin K → ℝ) : 0 ≤ l2 v := norm_nonneg _

lemma l2_sq (v : Fin K → ℝ) : l2 v ^ 2 = v ⬝ᵥ v := by
  unfold l2
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

lemma l2_eq_sqrt (v : Fin K → ℝ) : l2 v = Real.sqrt (v ⬝ᵥ v) := by
  rw [← l2_sq, Real.sqrt_sq (l2_nonneg v)]

/-- `λ_max(M)` of a symmetric matrix as the maximal Rayleigh quotient on the unit sphere. -/
noncomputable def lmax (M : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  ⨆ b : {b : Fin K → ℝ // b ⬝ᵥ b = 1}, b.1 ⬝ᵥ M *ᵥ b.1

lemma rayleigh_le (M : Matrix (Fin K) (Fin K) ℝ) (b : Fin K → ℝ) :
    b ⬝ᵥ M *ᵥ b ≤ lmax M * (b ⬝ᵥ b) := by
  have hbdd : BddAbove (Set.range fun b : {b : Fin K → ℝ // b ⬝ᵥ b = 1} => b.1 ⬝ᵥ M *ᵥ b.1) := by
    refine ⟨∑ c, ∑ c', |M c c'|, ?_⟩
    rintro _ ⟨v, rfl⟩
    have hv : ∀ c, |v.1 c| ≤ 1 := fun c =>
      abs_le_of_dot_self_le v.1 1 zero_le_one (by simp [v.2]) c
    have := qf_eq_sum M v.1
    change qf M v.1 ≤ _
    rw [this]
    refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => ?_
    calc v.1 c * M c c' * v.1 c' ≤ |v.1 c * M c c' * v.1 c'| := le_abs_self _
      _ = |v.1 c| * |M c c'| * |v.1 c'| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |M c c'| * 1 := by
          gcongr
          · exact hv c
          · exact hv c'
      _ = |M c c'| := by ring
  by_cases hu : 0 < b ⬝ᵥ b
  · have hs := Real.sq_sqrt hu.le
    have hp : Real.sqrt (b ⬝ᵥ b) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    set r := Real.sqrt (b ⬝ᵥ b)
    have hv : (r⁻¹ • b) ⬝ᵥ (r⁻¹ • b) = 1 := by
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← hs]; field_simp
    have h1 := le_ciSup hbdd ⟨r⁻¹ • b, hv⟩
    have e : qf M b = r ^ 2 * qf M (r⁻¹ • b) := by
      rw [qf_smul, inv_pow]; field_simp
    have h2 : qf M b ≤ r ^ 2 * lmax M := by
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
    change qf M b ≤ _
    rw [hs] at h2
    linarith
  · have : b ⬝ᵥ b = 0 := le_antisymm (not_lt.mp hu) (dot_self_nonneg' b)
    have hb : b = 0 := dotProduct_self_eq_zero.mp this
    subst hb
    simp

/-- Triangle inequality sandwich (Theorem 1(ii) and Result 2); the structure follows
`triangle_sharpness_sandwich` in `arah/lean/Arah/CertifiedAlo.lean`. -/
theorem triangle_sharpness (zs zt c : Fin K → ℝ) (r2 : ℝ) (hstep : l2 (zs - (zt - c)) ≤ r2) :
    l2 c - r2 ≤ l2 (zs - zt) ∧ l2 (zs - zt) ≤ l2 c + r2 ∧
      (r2 < l2 c → 0 < l2 (zs - zt) ∧
        (l2 c + r2) / l2 (zs - zt) ≤ (l2 c + r2) / (l2 c - r2)) := by
  have h1 : ∀ a b : Fin K → ℝ, l2 (a - b) ≤ l2 a + l2 b := by
    intro a b
    unfold l2
    simpa [WithLp.toLp_sub] using norm_sub_le (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin K))
      (WithLp.toLp 2 b)
  have hsplit : zs - zt = (zs - (zt - c)) - c := by abel
  have hc : c = (zs - (zt - c)) - (zs - zt) := by abel
  have hup : l2 (zs - zt) ≤ l2 c + r2 := by
    rw [hsplit]; have := h1 (zs - (zt - c)) c; linarith
  have hlo : l2 c - r2 ≤ l2 (zs - zt) := by
    have := h1 (zs - (zt - c)) (zs - zt)
    rw [← hc] at this; linarith
  refine ⟨hlo, hup, fun hlt => ?_⟩
  have hdenom_pos : 0 < l2 c - r2 := by linarith
  have hnorm_pos : 0 < l2 (zs - zt) := lt_of_lt_of_le hdenom_pos hlo
  have hnum_nn : 0 ≤ l2 c + r2 := by
    have := l2_nonneg c
    have : 0 ≤ r2 := le_trans (l2_nonneg _) hstep
    linarith
  exact ⟨hnorm_pos, div_le_div_of_nonneg_left hnum_nn hdenom_pos hlo⟩

end l2


section stepii

variable (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (y : Fin n → Fin K) (lam : Fin m → ℝ)
  (i : Fin n) (φh : Fin m → ℝ)

/-- `M = A_i N⁻¹ A_i'`. -/
noncomputable def Mmat : Matrix (Fin K) (Fin K) ℝ := A i * (Nmat A lam i φh)⁻¹ * (A i)ᵀ

/-- `c = A_i N⁻¹ ĝ`. -/
noncomputable def cvec : Fin K → ℝ := A i *ᵥ ((Nmat A lam i φh)⁻¹ *ᵥ ghat A y lam i φh)

/-- `r₂ = sqrt(λ_max(M)) (e^κ - 1) γ`. -/
noncomputable def rTwo : ℝ :=
  Real.sqrt (lmax (Mmat A lam i φh)) * (Real.exp (kappa A y lam i φh) - 1) * gam A y lam i φh

variable {A y lam i φh}

lemma hess_upper (hlam : ∀ a, 0 ≤ lam a) (φ w : Fin m → ℝ) :
    hessQ A lam i φ w ≤ Real.exp (maxRng A i (φ - φh)) * qf (Nmat A lam i φh) w := by
  have h := (lemma2_hessian_sandwich A lam hlam i φh (φ - φh) w 1 ⟨zero_le_one, le_refl 1⟩).2
  have e : φh + (1 : ℝ) • (φ - φh) = φ := by simp
  rw [e, qf_Nmat] at *
  simpa using h

lemma kappa_nonneg (ha : acert A y lam i φh < 1) : 0 ≤ kappa A y lam i φh :=
  add_nonneg (maxRng_nonneg _ _ _) (mul_nonneg qbar_nonneg (tau_nonneg ha))

/-- **Theorem 1(ii) (second Newton step).** For every minimiser `φ*` of `G`,
`‖z*_i - (z~_i - c)‖₂ ≤ r₂` with `c = A_i N⁻¹ ĝ`, `r₂ = √λ_max(M)(e^κ - 1)γ`; consequently
`‖c‖ - r₂ ≤ ‖z*_i - z~_i‖ ≤ ‖c‖ + r₂`. -/
theorem thm1_ii (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (ha : acert A y lam i φh < 1) (φs : Fin m → ℝ)
    (hmin : ∀ φ, Gobj A y lam i φs ≤ Gobj A y lam i φ) :
    l2 (A i *ᵥ φs - (A i *ᵥ phiT A y lam i φh - cvec A y lam i φh)) ≤ rTwo A y lam i φh ∧
    l2 (cvec A y lam i φh) - rTwo A y lam i φh ≤ l2 (A i *ᵥ φs - A i *ᵥ phiT A y lam i φh) ∧
    l2 (A i *ᵥ φs - A i *ᵥ phiT A y lam i φh) ≤ l2 (cvec A y lam i φh) + rTwo A y lam i φh := by
  have hN := Nmat_posDef hlam hH hη
  have hτ := tau_nonneg (y := y) (lam := lam) (i := i) (φh := φh) ha
  obtain ⟨_, _, hloc⟩ := thm1_i (y := y) hlam hH hη ha
  have hnu0 := hloc φs hmin
  set u := φs - phiT A y lam i φh with hu
  have hnu : qf (Nmat A lam i φh) u ≤ tau A y lam i φh ^ 2 := (Real.sqrt_le_iff.mp hnu0).2
  have hg0 : gradS A y lam (Finset.univ.erase i) φs = 0 := gradS_zero_of_min A y lam _ hmin
  obtain ⟨P, hPs, hPu, hPb⟩ :=
    mean_value_hessian A y lam (Finset.univ.erase i) (phiT A y lam i φh) u
  have hphi : phiT A y lam i φh + u = φs := by simp [hu]
  rw [hphi, hg0] at hPu
  have hPu' : P *ᵥ (-u) = ghat A y lam i φh := by
    rw [Matrix.mulVec_neg, hPu]; simp [ghat]
  set κ := kappa A y lam i φh with hκ
  have hκ0 : 0 ≤ κ := kappa_nonneg ha
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      maxRng A i (phiT A y lam i φh + t • u - φh) ≤ κ := by
    intro t ht
    have hsub : phiT A y lam i φh + t • u - φh = dstep A y lam i φh + t • u := by
      unfold phiT; abel
    rw [hsub]
    refine maxRng_le A i _ _ hκ0 fun j hj => ?_
    have e1 : A j *ᵥ (dstep A y lam i φh + t • u) =
        fun c => (A j *ᵥ dstep A y lam i φh) c + t * (A j *ᵥ u) c := by
      funext c; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [e1]
    refine (rng_add_smul_le _ _ t ht.1).trans ?_
    have e2 := rng_le_maxRng A i j hj (dstep A y lam i φh)
    have e3 := range_le_qbar hlam hH hη j hj u
    have hn : nnorm (Nmat A lam i φh) u ≤ tau A y lam i φh := hnu0
    have e4 : rng (A j *ᵥ u) ≤ qbar A lam i φh * tau A y lam i φh :=
      e3.trans (mul_le_mul_of_nonneg_left hn qbar_nonneg)
    have e5 : t * rng (A j *ᵥ u) ≤ qbar A lam i φh * tau A y lam i φh := by
      have h0 : 0 ≤ qbar A lam i φh * tau A y lam i φh := mul_nonneg qbar_nonneg hτ
      calc t * rng (A j *ᵥ u) ≤ 1 * rng (A j *ᵥ u) :=
            mul_le_mul_of_nonneg_right ht.2 (rng_nonneg _)
        _ ≤ _ := by linarith
    have : κ = rho A y lam i φh + qbar A lam i φh * tau A y lam i φh := rfl
    unfold rho at this
    linarith
  have hsand : ∀ w, Real.exp (-κ) * qf (Nmat A lam i φh) w ≤ qf P w ∧
      qf P w ≤ Real.exp κ * qf (Nmat A lam i φh) w := by
    intro w
    refine hPb w _ _ fun t ht => ⟨?_, ?_⟩
    · have h1 := hess_lower (A := A) (lam := lam) (i := i) (φh := φh) hlam
        (phiT A y lam i φh + t • u) w
      have h2 := hseg t ht
      have : Real.exp (-κ) * qf (Nmat A lam i φh) w ≤
          Real.exp (-maxRng A i (phiT A y lam i φh + t • u - φh)) * qf (Nmat A lam i φh) w :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (posDef_psd hN w)
      exact this.trans h1
    · have h1 := hess_upper (A := A) (lam := lam) (i := i) (φh := φh) hlam
        (phiT A y lam i φh + t • u) w
      have h2 := hseg t ht
      have : Real.exp (maxRng A i (phiT A y lam i φh + t • u - φh)) * qf (Nmat A lam i φh) w ≤
          Real.exp κ * qf (Nmat A lam i φh) w :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) (posDef_psd hN w)
      exact h1.trans this
  have hL : 1 ≤ Real.exp κ := Real.one_le_exp hκ0
  have hss := second_step_norm_bound hN hPs hL
    (fun v => by rw [one_div, ← Real.exp_neg]; exact (hsand v).1) (fun v => (hsand v).2) hPu'
  rw [sub_neg_eq_add, ← gam_sq hlam hH hη] at hss
  set yv := (Nmat A lam i φh)⁻¹ *ᵥ ghat A y lam i φh + u with hyv
  set b := A i *ᵥ yv with hb
  have hbeq : A i *ᵥ φs - (A i *ᵥ phiT A y lam i φh - cvec A y lam i φh) = b := by
    simp only [hb, hyv, cvec, Matrix.mulVec_add, hu, Matrix.mulVec_sub]; abel
  -- bound on b
  have hx : (A i)ᵀ *ᵥ b ⬝ᵥ yv = b ⬝ᵥ b := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have hcs := cs_dual hN ((A i)ᵀ *ᵥ b) yv
  have hqM : qf (Nmat A lam i φh)⁻¹ ((A i)ᵀ *ᵥ b) = qf (Mmat A lam i φh) b := by
    rw [qf_inv_AT]; rfl
  rw [hx, hqM] at hcs
  have hray := rayleigh_le (Mmat A lam i φh) b
  have hX : 0 ≤ (Real.exp κ - 1) ^ 2 * gam A y lam i φh ^ 2 := by positivity
  have hBB : (b ⬝ᵥ b) ^ 2 ≤ lmax (Mmat A lam i φh) * (b ⬝ᵥ b) *
      ((Real.exp κ - 1) ^ 2 * gam A y lam i φh ^ 2) := by
    calc (b ⬝ᵥ b) ^ 2 ≤ qf (Mmat A lam i φh) b * qf (Nmat A lam i φh) yv := hcs
      _ ≤ (lmax (Mmat A lam i φh) * (b ⬝ᵥ b)) *
          ((Real.exp κ - 1) ^ 2 * gam A y lam i φh ^ 2) := by
          apply mul_le_mul hray hss (posDef_psd hN yv)
          exact le_trans (by have := posDef_psd hN.inv ((A i)ᵀ *ᵥ b); rw [hqM] at this; exact this) hray
  have hr2nn : 0 ≤ rTwo A y lam i φh := by
    unfold rTwo
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) gam_nonneg
  have hmain : l2 b ≤ rTwo A y lam i φh := by
    by_cases h0 : b ⬝ᵥ b = 0
    · rw [l2_eq_sqrt, h0]; simpa using hr2nn
    · have hBp : 0 < b ⬝ᵥ b := lt_of_le_of_ne (dot_self_nonneg' b) (Ne.symm h0)
      have h1 : b ⬝ᵥ b ≤ lmax (Mmat A lam i φh) * ((Real.exp κ - 1) ^ 2 * gam A y lam i φh ^ 2) := by
        have := hBB
        nlinarith
      have hlm : 0 ≤ lmax (Mmat A lam i φh) := by
        by_contra hneg
        have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le hX
        linarith
      rw [l2_eq_sqrt]
      calc Real.sqrt (b ⬝ᵥ b) ≤ Real.sqrt (lmax (Mmat A lam i φh) *
            ((Real.exp κ - 1) * gam A y lam i φh) ^ 2) := by
              apply Real.sqrt_le_sqrt; nlinarith
        _ = rTwo A y lam i φh := by
              rw [Real.sqrt_mul hlm, Real.sqrt_sq (mul_nonneg (by linarith) gam_nonneg)]
              unfold rTwo; ring
  rw [hbeq]
  refine ⟨hmain, ?_⟩
  have := triangle_sharpness (A i *ᵥ φs) (A i *ᵥ phiT A y lam i φh) (cvec A y lam i φh)
    (rTwo A y lam i φh) (by rw [hbeq]; exact hmain)
  exact ⟨this.1, this.2.1⟩

end stepii

end Formal.Stats.CertifiedALO
