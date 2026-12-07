import Mathlib
import Formal.Stats.NoiseConfounding.LOORiskFull
import Formal.Stats.NoiseConfounding.LOORiskL2Cs
import Formal.Stats.NoiseConfounding.LOORiskL2EB

/-!
# Result L2: progressive validation, the transfer to the deployed fit, and a two-point lemma

Companion to `LOORiskL2Cs` (Cauchy-Schwarz stability) and `LOORiskL2EB` (empirical Bernstein for
adapted sequences).

* `cond_exp_new_point`: if `U` is `G`-measurable and `Z` is independent of `G` with law `P`, then
  `E[L(U, Z) | G] = ∫ L(U, z) dP(z)` (the new observation is fresh).
* `pv_interval`: progressive validation. For an adapted learner state `U s`, fresh observations
  `Z (s+1)` independent of the past, and a `[0,1]`-valued loss `L`, with probability `≥ 1 - δ`
  simultaneously over a grid, `|∑ L(U_s, Z_{s+1}) - ∑ R(U_s)| ≤ (log(2K/δ) + ψ V)/l`.
* `avg_predictor_risk_le`: convexity, the risk of the averaged predictor is at most the mean risk.
* `risk_transfer`, `risk_transfer_avg`: `|R(w) - R(w')| ≤ 2(M+b) √κ ‖w - w'‖` for the ridge
  predictors, and the deterministic transfer from the prefix ensemble to the deployed fit.
* `two_point_length`: Le Cam's two-point lemma for confidence intervals.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Formal.Stats.NoiseConfounding

namespace LOORisk

namespace EB

section PV

variable {Ω : Type*} {G : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ]
variable {𝒰 𝒵 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒵]

/-- Risk of the state `u` against the law `P` of a fresh observation. -/
noncomputable def risk (P : Measure 𝒵) (L : 𝒰 × 𝒵 → ℝ) (u : 𝒰) : ℝ := ∫ z, L (u, z) ∂P

lemma risk_mem {P : Measure 𝒵} [IsProbabilityMeasure P] {L : 𝒰 × 𝒵 → ℝ}
    (hL01 : ∀ p, 0 ≤ L p ∧ L p ≤ 1) (u : 𝒰) : 0 ≤ risk P L u ∧ risk P L u ≤ 1 := by
  unfold risk
  refine ⟨integral_nonneg fun z => (hL01 _).1, ?_⟩
  calc ∫ z, L (u, z) ∂P ≤ ∫ _z, (1 : ℝ) ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => (hL01 _).1)
          (integrable_const _) (Filter.Eventually.of_forall fun z => (hL01 _).2)
    _ = 1 := by simp

lemma risk_measurable {P : Measure 𝒵} [IsProbabilityMeasure P] {L : 𝒰 × 𝒵 → ℝ}
    (hL : Measurable L) : Measurable (risk P L) :=
  (hL.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

/-- **A fresh observation is conditionally distributed as its law.** `U` is `G`-measurable,
`Z` is independent of `G` with law `P`, `L ∈ [0,1]` jointly measurable:
`E[L(U, Z) | G] = risk P L (U)` almost surely. -/
theorem cond_exp_new_point (hle : G ≤ m0) {U : Ω → 𝒰} (hU : Measurable[G] U) {Z : Ω → 𝒵}
    (hZ : Measurable Z) (hind : Indep (MeasurableSpace.comap Z inferInstance) G μ)
    {P : Measure 𝒵} [IsProbabilityMeasure P] (hlaw : μ.map Z = P) {L : 𝒰 × 𝒵 → ℝ}
    (hL : Measurable L) (hL01 : ∀ p, 0 ≤ L p ∧ L p ≤ 1) :
    (fun ω => risk P L (U ω)) =ᵐ[μ] μ[fun ω => L (U ω, Z ω) | G] := by
  have hUm : Measurable U := hU.mono hle le_rfl
  have hLZ : Measurable fun ω => L (U ω, Z ω) := hL.comp (hUm.prodMk hZ)
  have hLZi : Integrable (fun ω => L (U ω, Z ω)) μ :=
    Integrable.of_bound hLZ.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hL01 _).1]; exact (hL01 _).2)
  have hRm : Measurable (risk P L) := risk_measurable hL
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hLZi ?_ ?_ ?_
  · intro A hA _
    refine Integrable.integrableOn (Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω => ?_))
    · exact (hRm.comp hUm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (risk_mem hL01 _).1]; exact (risk_mem hL01 _).2
  · intro A hA _
    -- the pair `V = (U, 1_A)` is `G`-measurable, hence independent of `Z`
    set V : Ω → 𝒰 × ℝ := fun ω => (U ω, A.indicator (fun _ => (1 : ℝ)) ω) with hV
    have hVG : Measurable[G] V := hU.prodMk (measurable_const.indicator hA)
    have hVm : Measurable V := hVG.mono hle le_rfl
    have hindV : IndepFun V Z μ := by
      have h1 : Indep (MeasurableSpace.comap V inferInstance) (MeasurableSpace.comap Z inferInstance) μ :=
        indep_of_indep_of_le_left hind.symm hVG.comap_le
      exact h1
    have hmap : μ.map (fun ω => (V ω, Z ω)) = (μ.map V).prod P := by
      rw [← hlaw]
      exact (indepFun_iff_map_prod_eq_prod_map_map' hVm.aemeasurable hZ.aemeasurable
        inferInstance inferInstance).1 hindV
    set f : (𝒰 × ℝ) × 𝒵 → ℝ := fun p => p.1.2 * L (p.1.1, p.2) with hf
    have hfm : Measurable f :=
      (measurable_snd.comp measurable_fst).mul (hL.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hfb : ∀ p, |f p| ≤ |p.1.2| := fun p => by
      rw [hf]; simp only [abs_mul]
      have := (hL01 (p.1.1, p.2)); rw [abs_of_nonneg this.1]
      nlinarith [abs_nonneg p.1.2]
    have hi : Integrable (fun ω => f (V ω, Z ω)) μ := by
      refine Integrable.of_bound (hfm.comp (hVm.prodMk hZ)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      refine (hfb _).trans ?_
      simp only [hV, Set.indicator]; split_ifs <;> simp
    have e1 : ∫ ω in A, L (U ω, Z ω) ∂μ = ∫ ω, f (V ω, Z ω) ∂μ := by
      rw [← integral_indicator (hle A hA)]
      congr 1; funext ω
      simp only [hf, hV, Set.indicator]; split_ifs <;> simp
    have e2 : ∫ ω in A, risk P L (U ω) ∂μ = ∫ ω, (V ω).2 * risk P L (V ω).1 ∂μ := by
      rw [← integral_indicator (hle A hA)]
      congr 1; funext ω
      simp only [hV, Set.indicator]; split_ifs <;> simp
    have e3 : ∫ ω, f (V ω, Z ω) ∂μ = ∫ v, v.2 * risk P L v.1 ∂(μ.map V) := by
      have := integral_map (μ := μ) (φ := fun ω => (V ω, Z ω)) (hVm.prodMk hZ).aemeasurable
        hfm.aestronglyMeasurable (f := f)
      rw [← this, hmap]
      have hint : Integrable f ((μ.map V).prod P) := by
        rw [← hmap]
        exact (integrable_map_measure hfm.aestronglyMeasurable (hVm.prodMk hZ).aemeasurable).2 hi
      rw [integral_prod f hint]
      congr 1; funext v
      simp only [hf, risk]
      rw [integral_const_mul]
    rw [e2, e1, e3, integral_map hVm.aemeasurable]
    exact (measurable_snd.mul (hRm.comp measurable_fst)).aestronglyMeasurable
  · exact ((hRm.comp hU).stronglyMeasurable).aestronglyMeasurable

/-- The adapted sequence of sequential losses: `X 0 = 0`, `X (s+1) = L (U s, Z (s+1))`
(the loss of the model fitted on the first `s+1` points, evaluated at the next point). -/
def pvX (U : ℕ → Ω → 𝒰) (Z : ℕ → Ω → 𝒵) (L : 𝒰 × 𝒵 → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | s + 1, ω => L (U s ω, Z (s + 1) ω)

/-- **Progressive validation (Result L2 (iii)).** `ℱ` a filtration, `U s` an `ℱ s`-measurable
state (e.g. the ridge weights fitted on the first `s + 1` points), `Z s` the `s`-th observation
(`ℱ s`-measurable), `Z (s+1)` independent of `ℱ s` with law `P`, `L ∈ [0,1]` a jointly measurable
loss, `c s` any `ℱ s`-measurable `[0,1]`-valued centres (predictable). Then, with probability at
least `1 - δ`, simultaneously for all `k` of a finite grid of `l_k ∈ (0, 1)`,
`|∑_{s<T} L(U_{a+s}, Z_{a+s+1}) - ∑_{s<T} R(U_{a+s})| ≤ (log(2K/δ) + ψ(l_k) V)/l_k`,
`V = ∑_{s<T} (L(U_{a+s}, Z_{a+s+1}) - c_{a+s})²`, `R = risk P L`. -/
theorem pv_interval {ℱ : Filtration ℕ m0} {U : ℕ → Ω → 𝒰} {Z : ℕ → Ω → 𝒵}
    (hU : ∀ s, Measurable[ℱ s] (U s)) (hZ : ∀ s, Measurable[ℱ s] (Z s))
    (hind : ∀ s, Indep (MeasurableSpace.comap (Z (s + 1)) inferInstance) (ℱ s) μ)
    {P : Measure 𝒵} [IsProbabilityMeasure P] (hlaw : ∀ s, μ.map (Z (s + 1)) = P)
    {L : 𝒰 × 𝒵 → ℝ} (hL : Measurable L) (hL01 : ∀ p, 0 ≤ L p ∧ L p ≤ 1)
    {c : ℕ → Ω → ℝ} (hc : ∀ s, StronglyMeasurable[ℱ s] (c s)) (hc01 : ∀ s ω, 0 ≤ c s ω ∧ c s ω ≤ 1)
    {K : ℕ} (hK : 0 < K) (lams : Fin K → ℝ) (h0 : ∀ k, 0 < lams k) (h1 : ∀ k, lams k < 1)
    (a T : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ k, (Real.log (2 * K / δ) + psi (lams k) *
        ∑ s ∈ Finset.range T, (L (U (a + s) ω, Z (a + s + 1) ω) - c (a + s) ω) ^ 2) / lams k <
        |∑ s ∈ Finset.range T, L (U (a + s) ω, Z (a + s + 1) ω) -
          ∑ s ∈ Finset.range T, risk P L (U (a + s) ω)|} ≤ ENNReal.ofReal δ := by
  have hmU : ∀ s, Measurable (U s) := fun s => (hU s).mono (ℱ.le s) le_rfl
  let D : Data μ ℱ :=
    { X := pvX U Z L
      c := c
      cm := fun s ω => risk P L (U s ω)
      hX := by
        intro s
        cases s with
        | zero => exact stronglyMeasurable_const
        | succ s =>
          show StronglyMeasurable[ℱ (s + 1)] fun ω => L (U s ω, Z (s + 1) ω)
          exact (hL.comp (((hU s).mono (ℱ.mono (Nat.le_succ s)) le_rfl).prodMk (hZ (s + 1)))).stronglyMeasurable
      hX01 := by
        intro s ω
        cases s with
        | zero => exact ⟨le_rfl, zero_le_one⟩
        | succ s => exact hL01 _
      hc := hc
      hc01 := hc01
      hcm := fun s =>
        ((risk_measurable hL).comp (hU s)).stronglyMeasurable
      hcm01 := fun s ω => risk_mem hL01 _
      hcmE := by
        intro s
        exact (cond_exp_new_point (ℱ.le s) (hU s) ((hZ (s + 1)).mono (ℱ.le _) le_rfl)
          (hind s) (hlaw s) hL hL01).symm }
  have := D.eb_interval hK lams h0 h1 a T hδ
  convert this using 3 with ω
  simp only [Data.dev, Data.var, D, pvX, Finset.sum_sub_distrib]

/-- **Convexity.** The squared loss of an average of predictions is at most the average loss. -/
lemma sq_avg_le (T : ℕ) (hT : 0 < T) (y : ℝ) (g : Fin T → ℝ) :
    (y - (∑ t, g t) / T) ^ 2 ≤ (∑ t, (y - g t) ^ 2) / T := by
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  have h : (∑ t, (y - g t)) ^ 2 ≤ (T : ℝ) * ∑ t, (y - g t) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin T))) (f := fun t => y - g t)
    simpa using this
  have e : y - (∑ t, g t) / T = (∑ t, (y - g t)) / T := by
    rw [Finset.sum_sub_distrib]; simp; field_simp
  rw [e, div_pow, div_le_div_iff₀ (by positivity) hTp]
  nlinarith

/-- **The averaged predictor.** For integrable losses, the risk of the averaged predictor
`x ↦ (1/T) ∑_t g_t x` is at most the mean of the risks. -/
theorem avg_predictor_risk_le {𝒳 : Type*} [MeasurableSpace 𝒳] (Pxy : Measure (𝒳 × ℝ))
    [IsProbabilityMeasure Pxy] (T : ℕ) (hT : 0 < T) (g : Fin T → 𝒳 → ℝ)
    (hg : ∀ t, Integrable (fun z : 𝒳 × ℝ => (z.2 - g t z.1) ^ 2) Pxy)
    (havg : Integrable (fun z : 𝒳 × ℝ => (z.2 - (∑ t, g t z.1) / T) ^ 2) Pxy) :
    ∫ z, (z.2 - (∑ t, g t z.1) / T) ^ 2 ∂Pxy ≤ (∑ t, ∫ z, (z.2 - g t z.1) ^ 2 ∂Pxy) / T := by
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  calc ∫ z, (z.2 - (∑ t, g t z.1) / T) ^ 2 ∂Pxy
      ≤ ∫ z, (∑ t, (z.2 - g t z.1) ^ 2) / T ∂Pxy :=
        integral_mono havg ((integrable_finset_sum _ fun t _ => hg t).div_const _)
          (fun z => sq_avg_le T hT z.2 (fun t => g t z.1))
    _ = (∑ t, ∫ z, (z.2 - g t z.1) ^ 2 ∂Pxy) / T := by
        rw [integral_div, integral_finset_sum _ fun t _ => hg t]

end PV

end EB

/-! ### Transfer from one ridge fit to another (data-dependent, deterministic) -/

section Transfer

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}

lemma ridge_loss_integrable {φ : 𝒳 → Fin m → ℝ} (hφm : Measurable φ) {τ : ℝ → ℝ}
    (hτm : Measurable τ) {c₀ b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) (P : Measure (𝒳 × ℝ))
    [IsProbabilityMeasure P] (hy : ∀ᵐ z ∂P, |z.2 - c₀| ≤ b) {w : Fin m → ℝ}
    (hw : ∀ x, |τ (φ x ⬝ᵥ w)| ≤ M) :
    Integrable (fun z : 𝒳 × ℝ => (z.2 - ridgePred φ c₀ τ w z.1) ^ 2) P := by
  have hm : Measurable fun z : 𝒳 × ℝ => (z.2 - ridgePred φ c₀ τ w z.1) ^ 2 := by
    have h1 : Measurable fun z : 𝒳 × ℝ => φ z.1 ⬝ᵥ w :=
      measurable_dot (hφm.comp measurable_fst) measurable_const
    unfold ridgePred
    exact (measurable_snd.sub (measurable_const.add (hτm.comp h1))).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((M + b) ^ 2) ?_
  filter_upwards [hy] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact loss_bound hb hM (hw _) hz

/-- **Risk transfer.** For two ridge weight vectors, the risks of the predictors
`c₀ + τ(φ ⬝ w)` differ by at most `2(M+b) √κ ‖w - w'‖` (for every law with labels within `b` of
`c₀`). The right-hand side is computable from the two fits. -/
theorem risk_transfer {φ : 𝒳 → Fin m → ℝ} (hφm : Measurable φ) {τ : ℝ → ℝ}
    (hτm : Measurable τ) (hτl : ∀ a a', |τ a - τ a'| ≤ |a - a'|) {c₀ b κ M : ℝ} (hb : 0 ≤ b)
    (hM : 0 ≤ M) (hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ) (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P]
    (hy : ∀ᵐ z ∂P, |z.2 - c₀| ≤ b) {w w' : Fin m → ℝ} (hw : ∀ x, |τ (φ x ⬝ᵥ w)| ≤ M)
    (hw' : ∀ x, |τ (φ x ⬝ᵥ w')| ≤ M) :
    |∫ z, (z.2 - ridgePred φ c₀ τ w z.1) ^ 2 ∂P - ∫ z, (z.2 - ridgePred φ c₀ τ w' z.1) ^ 2 ∂P| ≤
      2 * (M + b) * Real.sqrt κ * nrm (w - w') := by
  have hi := ridge_loss_integrable hφm hτm hb hM P hy hw
  have hi' := ridge_loss_integrable hφm hτm hb hM P hy hw'
  rw [← integral_sub hi hi']
  refine (abs_integral_le_integral_abs).trans ?_
  have hC : ∫ z : 𝒳 × ℝ, (2 * (M + b) * Real.sqrt κ * nrm (w - w')) ∂P =
      2 * (M + b) * Real.sqrt κ * nrm (w - w') := by simp
  rw [← hC]
  refine integral_mono_ae (hi.sub hi').abs (integrable_const _) ?_
  filter_upwards [hy] with z hz
  have hl := loss_lip (τ := τ) (c₀ := c₀) (b := b) (M := M) (y := z.2)
    (a := φ z.1 ⬝ᵥ w) (a' := φ z.1 ⬝ᵥ w') hb hM hτl (hw _) (hw' _) hz
  have hd : |φ z.1 ⬝ᵥ w - φ z.1 ⬝ᵥ w'| ≤ Real.sqrt κ * nrm (w - w') := by
    rw [← dotProduct_sub]
    exact (abs_dot_le_nrm _ _).trans
      (mul_le_mul_of_nonneg_right (nrm_le_sqrt (hφ z.1)) (nrm_nonneg _))
  simp only [ridgePred, Pi.sub_apply]
  refine hl.trans ?_
  have : 0 ≤ 2 * (M + b) := by positivity
  calc 2 * (M + b) * |φ z.1 ⬝ᵥ w - φ z.1 ⬝ᵥ w'| ≤ 2 * (M + b) * (Real.sqrt κ * nrm (w - w')) :=
        mul_le_mul_of_nonneg_left hd this
    _ = _ := by ring

/-- **Deployed-fit transfer.** The risk of the deployed fit `w_n` differs from the mean risk of
the prefix fits `w_t` by at most `(1/T) ∑_t 2(M+b) √κ ‖w_n - w_t‖`: deterministic, computable. -/
theorem risk_transfer_avg {φ : 𝒳 → Fin m → ℝ} (hφm : Measurable φ) {τ : ℝ → ℝ}
    (hτm : Measurable τ) (hτl : ∀ a a', |τ a - τ a'| ≤ |a - a'|) {c₀ b κ M : ℝ} (hb : 0 ≤ b)
    (hM : 0 ≤ M) (hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ) (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P]
    (hy : ∀ᵐ z ∂P, |z.2 - c₀| ≤ b) (T : ℕ) (hT : 0 < T) (wn : Fin m → ℝ) (ws : Fin T → Fin m → ℝ)
    (hwn : ∀ x, |τ (φ x ⬝ᵥ wn)| ≤ M) (hws : ∀ t x, |τ (φ x ⬝ᵥ ws t)| ≤ M) :
    |∫ z, (z.2 - ridgePred φ c₀ τ wn z.1) ^ 2 ∂P -
        (∑ t, ∫ z, (z.2 - ridgePred φ c₀ τ (ws t) z.1) ^ 2 ∂P) / T| ≤
      (∑ t, 2 * (M + b) * Real.sqrt κ * nrm (wn - ws t)) / T := by
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  have e : ∫ z, (z.2 - ridgePred φ c₀ τ wn z.1) ^ 2 ∂P -
      (∑ t, ∫ z, (z.2 - ridgePred φ c₀ τ (ws t) z.1) ^ 2 ∂P) / T =
      (∑ t, (∫ z, (z.2 - ridgePred φ c₀ τ wn z.1) ^ 2 ∂P -
        ∫ z, (z.2 - ridgePred φ c₀ τ (ws t) z.1) ^ 2 ∂P)) / T := by
    rw [Finset.sum_sub_distrib]; simp; field_simp
  rw [e, abs_div, abs_of_pos hTp]
  refine div_le_div_of_nonneg_right ?_ hTp.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  exact risk_transfer hφm hτm hτl hb hM hφ P hy hwn (hws t)

end Transfer

/-! ### Le Cam's two-point lemma for confidence intervals -/

section TwoPoint

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Two-point lower bound on interval length.** If an interval `[lo, hi]` covers `θ₀` with
probability `≥ 1 - δ` under `P₀` and `θ₁` with probability `≥ 1 - δ` under `P₁`, and `P₀`, `P₁`
are within `ε` in total variation (for every measurable `A`, `P₁ A ≤ P₀ A + ε`), then under `P₀`
the length `hi - lo` is at least `|θ₀ - θ₁|` with probability at least `1 - 2δ - ε`. -/
theorem two_point_length (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (lo hi : Ω → ℝ) (hlo : Measurable lo) (hhi : Measurable hi) {θ₀ θ₁ δ ε : ℝ}
    (hTV : ∀ A, MeasurableSet A → P₁.real A ≤ P₀.real A + ε)
    (h₀ : 1 - δ ≤ P₀.real {ω | lo ω ≤ θ₀ ∧ θ₀ ≤ hi ω})
    (h₁ : 1 - δ ≤ P₁.real {ω | lo ω ≤ θ₁ ∧ θ₁ ≤ hi ω}) :
    1 - 2 * δ - ε ≤ P₀.real {ω | |θ₀ - θ₁| ≤ hi ω - lo ω} := by
  set G₀ : Set Ω := {ω | lo ω ≤ θ₀ ∧ θ₀ ≤ hi ω} with hG₀
  set G₁ : Set Ω := {ω | lo ω ≤ θ₁ ∧ θ₁ ≤ hi ω} with hG₁
  have m₀ : MeasurableSet G₀ :=
    (measurableSet_le hlo measurable_const).inter (measurableSet_le measurable_const hhi)
  have m₁ : MeasurableSet G₁ :=
    (measurableSet_le hlo measurable_const).inter (measurableSet_le measurable_const hhi)
  have hsub : G₀ ∩ G₁ ⊆ {ω | |θ₀ - θ₁| ≤ hi ω - lo ω} := by
    intro ω ⟨⟨a, b⟩, ⟨c, d⟩⟩
    show |θ₀ - θ₁| ≤ hi ω - lo ω
    rw [abs_le]; constructor <;> linarith
  -- `P₀ G₁ ≥ P₁ G₁ - ε`, via the complement
  have hc : P₀.real G₁ ≥ P₁.real G₁ - ε := by
    have h := hTV G₁ m₁
    have h' := hTV G₁ᶜ m₁.compl
    have e₀ := probReal_compl_eq_one_sub (μ := P₀) m₁
    have e₁ := probReal_compl_eq_one_sub (μ := P₁) m₁
    linarith
  have hu : P₀.real (G₀ ∪ G₁) ≤ 1 := measureReal_le_one
  have hI := measureReal_union_add_inter (μ := P₀) (s := G₀) m₁
  calc 1 - 2 * δ - ε ≤ P₀.real (G₀ ∩ G₁) := by linarith
    _ ≤ _ := measureReal_mono hsub

end TwoPoint

end LOORisk

end Formal.Stats.NoiseConfounding
