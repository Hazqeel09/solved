import Mathlib

/-!
# Empirical-Bernstein inequality for adapted sequences (Result L2 (ii), formalized)

Self-contained (imports only Mathlib).

* `scalar_ineq`: for `0 ≤ l < 1` and `x ≥ -1`, `exp(l x - ψ(l) x²) ≤ 1 + l x`,
  `ψ(l) = -log(1 - l) - l`.
-/

open MeasureTheory ProbabilityTheory

namespace Formal.Stats.NoiseConfounding

namespace LOORisk

namespace EB

/-- `ψ(l) = -log(1 - l) - l`. -/
noncomputable def psi (l : ℝ) : ℝ := -Real.log (1 - l) - l

/-- The auxiliary function `H(u) = log(1 + u) - u + c u²`. -/
noncomputable def Hf (c u : ℝ) : ℝ := Real.log (1 + u) - u + c * u ^ 2

lemma hasDerivAt_Hf (c : ℝ) {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt (Hf c) (1 / (1 + u) - 1 + 2 * c * u) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 u := by simpa using (hasDerivAt_id u).const_add 1
  have h2 := h1.log hu.ne'
  have h3 : HasDerivAt (fun u : ℝ => c * u ^ 2) (c * (2 * u)) u := by
    simpa using ((hasDerivAt_pow 2 u).const_mul c)
  have := (h2.sub (hasDerivAt_id u)).add h3
  convert this using 1
  · ext v; simp [Hf, id]
  · simp; ring

lemma deriv_Hf (c : ℝ) {u : ℝ} (hu : 0 < 1 + u) :
    deriv (Hf c) u = u * (2 * c - 1 / (1 + u)) := by
  rw [(hasDerivAt_Hf c hu).deriv]
  have : (1 + u) ≠ 0 := hu.ne'
  field_simp
  ring

lemma continuousOn_Hf (c : ℝ) {D : Set ℝ} (hD : ∀ u ∈ D, 0 < 1 + u) : ContinuousOn (Hf c) D :=
  fun u hu => (hasDerivAt_Hf c (hD u hu)).continuousAt.continuousWithinAt

lemma differentiableOn_Hf (c : ℝ) {D : Set ℝ} (hD : ∀ u ∈ D, 0 < 1 + u) :
    DifferentiableOn ℝ (Hf c) D :=
  fun u hu => (hasDerivAt_Hf c (hD u hu)).differentiableAt.differentiableWithinAt

lemma Hf_zero (c : ℝ) : Hf c 0 = 0 := by simp [Hf]

/-- Core inequality: if `c ≥ 1/2` and `H(-l) = 0`, `0 < l < 1`, then `H(u) ≥ 0` for `u ≥ -l`. -/
lemma Hf_nonneg {c l : ℝ} (hc : 1 / 2 ≤ c) (hl0 : 0 < l) (hl1 : l < 1) (hH : Hf c (-l) = 0)
    {u : ℝ} (hu : -l ≤ u) : 0 ≤ Hf c u := by
  have hpos : ∀ v ∈ Set.Ici (-l), 0 < 1 + v := fun v hv => by
    have : -l ≤ v := hv
    linarith
  have hcpos : 0 < c := by linarith
  set us : ℝ := 1 / (2 * c) - 1 with hus
  have hus0 : us ≤ 0 := by
    have : 1 / (2 * c) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hus1 : 0 < 1 + us := by
    have : 0 < 1 / (2 * c) := by positivity
    linarith
  -- sign of the bracket: `2c - 1/(1+v) ≥ 0 ↔ v ≥ us`
  have hbr : ∀ v, 0 < 1 + v → (0 ≤ 2 * c - 1 / (1 + v) ↔ us ≤ v) := by
    intro v hv
    have h2c : 0 < 2 * c := by positivity
    have e1 : us ≤ v ↔ 1 / (2 * c) ≤ 1 + v := by
      rw [hus]; constructor <;> intro h <;> linarith
    have e2 : 1 / (1 + v) ≤ 2 * c ↔ 1 ≤ 2 * c * (1 + v) := by
      rw [div_le_iff₀ hv]
    have e3 : 1 / (2 * c) ≤ 1 + v ↔ 1 ≤ 2 * c * (1 + v) := by
      rw [div_le_iff₀ h2c]; constructor <;> intro h <;> linarith
    rw [sub_nonneg, e1, e2, e3]
  by_cases h0 : 0 ≤ u
  · -- monotone on [0, ∞)
    have hmono : MonotoneOn (Hf c) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact continuousOn_Hf c (fun v hv => by have : (0:ℝ) ≤ v := hv; linarith)
      · exact (differentiableOn_Hf c (fun v hv => by
          have : (0:ℝ) ≤ v := interior_subset hv; linarith))
      · intro v hv
        rw [interior_Ici] at hv
        have hv' : 0 < v := hv
        rw [deriv_Hf c (by linarith)]
        refine mul_nonneg hv'.le ((hbr v (by linarith)).2 (by linarith))
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h0) h0
    rwa [Hf_zero] at this
  · push_neg at h0
    by_cases hu1 : us ≤ u
    · -- antitone on [us, 0]
      have hanti : AntitoneOn (Hf c) (Set.Icc us 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc us 0) ?_ ?_ ?_
        · exact continuousOn_Hf c (fun v hv => by have := hv.1; linarith)
        · exact differentiableOn_Hf c (fun v hv => by have := (interior_subset hv).1; linarith)
        · intro v hv
          rw [interior_Icc] at hv
          rw [deriv_Hf c (by linarith [hv.1])]
          exact mul_nonpos_of_nonpos_of_nonneg hv.2.le ((hbr v (by linarith [hv.1])).2 hv.1.le)
      have := hanti (Set.mem_Icc.2 ⟨hu1, h0.le⟩) (Set.mem_Icc.2 ⟨hus0, le_rfl⟩) h0.le
      rwa [Hf_zero] at this
    · push_neg at hu1
      -- monotone on [-l, us]
      have hmono : MonotoneOn (Hf c) (Set.Icc (-l) us) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (-l) us) ?_ ?_ ?_
        · exact continuousOn_Hf c (fun v hv => by have := hv.1; linarith)
        · exact differentiableOn_Hf c (fun v hv => by have := (interior_subset hv).1; linarith)
        · intro v hv
          rw [interior_Icc] at hv
          rw [deriv_Hf c (by linarith [hv.1])]
          have hn : 2 * c - 1 / (1 + v) ≤ 0 := by
            by_contra hcon
            push_neg at hcon
            have := (hbr v (by linarith [hv.1])).1 hcon.le
            linarith [hv.2]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hv.2]) hn
      have hle : -l ≤ u := hu
      have := hmono (Set.mem_Icc.2 ⟨le_rfl, by linarith⟩) (Set.mem_Icc.2 ⟨hle, hu1.le⟩) hle
      rwa [hH] at this

lemma psi_ge (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l < 1) : l ^ 2 / 2 ≤ psi l := by
  unfold psi
  let g : ℝ → ℝ := fun v => -Real.log (1 - v) - v - v ^ 2 / 2
  have hd : ∀ v, v < 1 → HasDerivAt g (v ^ 2 / (1 - v)) v := by
    intro v hv
    have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub 1
    have h2 := h1.log (by linarith : (1 - v) ≠ 0)
    have h3 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) (v) v := by
      simpa using ((hasDerivAt_pow 2 v).div_const 2)
    have := ((h2.neg).sub (hasDerivAt_id v)).sub h3
    have hv1 : (1 - v) ≠ 0 := by linarith
    refine this.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn g (Set.Icc 0 l) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 l) ?_ ?_ ?_
    · exact fun v hv => (hd v (by linarith [hv.2])).continuousAt.continuousWithinAt
    · exact fun v hv => (hd v (by linarith [(interior_subset hv).2])).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [(hd v (by linarith [hv.2])).deriv]
      have : 0 < 1 - v := by linarith [hv.2]
      positivity
  have key := hmono (Set.mem_Icc.2 ⟨le_rfl, hl0⟩) (Set.mem_Icc.2 ⟨hl0, le_rfl⟩) hl0
  have e0 : g 0 = 0 := by simp [g]
  have el : g l = -Real.log (1 - l) - l - l ^ 2 / 2 := rfl
  linarith

/-- **Scalar lemma.** For `0 ≤ l < 1` and `x ≥ -1`: `exp(l x - ψ(l) x²) ≤ 1 + l x`. -/
theorem scalar_ineq {l x : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (hx : -1 ≤ x) :
    Real.exp (l * x - psi l * x ^ 2) ≤ 1 + l * x := by
  have hpos : 0 < 1 + l * x := by nlinarith
  rcases hl0.eq_or_lt with h | h
  · subst h; simp [psi]
  · set c : ℝ := psi l / l ^ 2 with hc
    have hc2 : 1 / 2 ≤ c := by
      rw [hc, le_div_iff₀ (by positivity)]
      have := psi_ge l h.le hl1
      linarith
    have hH : Hf c (-l) = 0 := by
      have : c * l ^ 2 = psi l := by rw [hc]; field_simp
      have e : c * (-l) ^ 2 = c * l ^ 2 := by ring
      have e2 : (1 : ℝ) + -l = 1 - l := by ring
      unfold Hf
      rw [e, this, e2]; unfold psi; ring
    have hnn := Hf_nonneg hc2 h hl1 hH (u := l * x) (by nlinarith)
    have hψ : psi l * x ^ 2 = c * (l * x) ^ 2 := by
      have : c * l ^ 2 = psi l := by rw [hc]; field_simp
      rw [mul_pow, ← mul_assoc, this]
    rw [hψ]
    rw [← Real.le_log_iff_exp_le hpos]
    simp only [Hf] at hnn
    linarith

lemma psi_nonneg {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) : 0 ≤ psi l :=
  le_trans (by positivity) (psi_ge l hl0 hl1)

section Step

variable {Ω : Type*} {G : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- **One-step bound.** `G` a sub-σ-algebra, `X ∈ [0,1]` a random variable, `c ∈ [0,1]` a
`G`-measurable centre, `cm` a `G`-measurable version of `E[X | G]` with values in `[0,1]`, and `A ≥ 0`
a bounded `G`-measurable factor. Then
`E[A · exp(l (X - E[X|G]) - ψ(l) (X - c)²)] ≤ E[A]`. -/
lemma step_integral_le (hG : G ≤ m0) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1)
    {X c cm A : Ω → ℝ} {K : ℝ} (hX : Measurable X) (hX01 : ∀ ω, 0 ≤ X ω ∧ X ω ≤ 1)
    (hc : StronglyMeasurable[G] c) (hc01 : ∀ ω, 0 ≤ c ω ∧ c ω ≤ 1)
    (hcm : StronglyMeasurable[G] cm) (hcm01 : ∀ ω, 0 ≤ cm ω ∧ cm ω ≤ 1)
    (hcmE : μ[X | G] =ᵐ[μ] cm)
    (hA : StronglyMeasurable[G] A) (hA0 : ∀ ω, 0 ≤ A ω) (hAK : ∀ ω, A ω ≤ K) :
    ∫ ω, A ω * Real.exp (l * (X ω - cm ω) - psi l * (X ω - c ω) ^ 2) ∂μ ≤ ∫ ω, A ω ∂μ := by
  have hψ := psi_nonneg hl0 hl1
  have hXm : StronglyMeasurable X := hX.stronglyMeasurable
  have hcm0 : StronglyMeasurable cm := hcm.mono hG
  have hc0 : StronglyMeasurable c := hc.mono hG
  have hA0m : StronglyMeasurable A := hA.mono hG
  -- the exponential factor
  set E : Ω → ℝ := fun ω => Real.exp (l * (X ω - cm ω) - psi l * (X ω - c ω) ^ 2) with hE
  have hEm : StronglyMeasurable E := by
    refine Real.continuous_exp.comp_stronglyMeasurable ?_
    exact ((hXm.sub hcm0).const_mul l).sub (((hXm.sub hc0).pow 2).const_mul _)
  have hEb : ∀ ω, ‖E ω‖ ≤ Real.exp l := by
    intro ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have := hX01 ω; have := hcm01 ω
    have : 0 ≤ psi l * (X ω - c ω) ^ 2 := by positivity
    nlinarith
  have hEi : Integrable E μ := Integrable.of_bound hEm.aestronglyMeasurable _ (Filter.Eventually.of_forall hEb)
  have hAEi : Integrable (fun ω => A ω * E ω) μ :=
    Integrable.of_bound (hA0m.mul hEm).aestronglyMeasurable (K * Real.exp l)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA0 ω)]
        have := hEb ω; rw [Real.norm_eq_abs] at this
        exact mul_le_mul (hAK ω) this (abs_nonneg _) (le_trans (hA0 ω) (hAK ω)))
  have hAi : Integrable A μ :=
    Integrable.of_bound hA0m.aestronglyMeasurable K (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hA0 ω)]; exact hAK ω)
  -- the comparison function `F1 = exp(-l (cm - c)) (1 + l (X - c))`
  set g : Ω → ℝ := fun ω => Real.exp (-(l * (cm ω - c ω))) with hg
  set h : Ω → ℝ := fun ω => 1 + l * (X ω - c ω) with hh
  have hgm : StronglyMeasurable[G] g :=
    Real.continuous_exp.comp_stronglyMeasurable ((hcm.sub hc).const_mul l).neg
  have hgb : ∀ ω, ‖g ω‖ ≤ Real.exp l := by
    intro ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have := hc01 ω; have := hcm01 ω
    nlinarith
  have hgi : Integrable g μ :=
    Integrable.of_bound (hgm.mono hG).aestronglyMeasurable _ (Filter.Eventually.of_forall hgb)
  have hhm : StronglyMeasurable h := (hXm.sub hc0).const_mul l |>.const_add 1
  have hhb : ∀ ω, ‖h ω‖ ≤ 1 + l := by
    intro ω
    rw [Real.norm_eq_abs]
    have := hX01 ω; have := hc01 ω
    rw [abs_le]; constructor <;> nlinarith
  have hhi : Integrable h μ :=
    Integrable.of_bound hhm.aestronglyMeasurable _ (Filter.Eventually.of_forall hhb)
  have hgh : Integrable (g * h) μ :=
    Integrable.of_bound ((hgm.mono hG).mul hhm).aestronglyMeasurable (Real.exp l * (1 + l))
      (Filter.Eventually.of_forall fun ω => by
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul (hgb ω) (hhb ω) (norm_nonneg _) (Real.exp_pos _).le)
  -- pointwise comparison
  have hle : ∀ ω, E ω ≤ (g * h) ω := by
    intro ω
    have hx : -1 ≤ X ω - c ω := by have := hX01 ω; have := hc01 ω; linarith
    have hs := scalar_ineq hl0 hl1 hx
    have e : E ω = g ω * Real.exp (l * (X ω - c ω) - psi l * (X ω - c ω) ^ 2) := by
      simp only [hE, hg, ← Real.exp_add]; congr 1; ring
    rw [e, Pi.mul_apply]
    exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
  -- conditional expectation of `h`
  have hcondh : μ[h | G] =ᵐ[μ] fun ω => 1 + l * (cm ω - c ω) := by
    have e1 : h = (fun _ => (1 : ℝ)) + l • (X - c) := by
      funext ω; simp [hh]
    have hXi : Integrable X μ :=
      Integrable.of_bound hXm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hX01 ω).1]; exact (hX01 ω).2)
    have hci : Integrable c μ :=
      Integrable.of_bound hc0.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hc01 ω).1]; exact (hc01 ω).2)
    have h1 := condExp_add (m := G) (integrable_const (1 : ℝ)) ((hXi.sub hci).smul l)
    have h2 := condExp_smul (μ := μ) l (X - c) G
    have h3 := condExp_sub (m := G) hXi hci
    have h4 : μ[c | G] = c := condExp_of_stronglyMeasurable hG hc hci
    rw [e1]
    filter_upwards [h1, h2, h3, hcmE] with ω a1 a2 a3 a4
    rw [a1]
    simp only [Pi.add_apply, condExp_const hG, Pi.smul_apply, smul_eq_mul] at *
    rw [a2, a3, h4] at *
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at *
    rw [a4]
  have hcondE : μ[E | G] ≤ᵐ[μ] 1 := by
    have h1 : μ[E | G] ≤ᵐ[μ] μ[g * h | G] :=
      condExp_mono hEi hgh (Filter.Eventually.of_forall hle)
    have h2 : μ[g * h | G] =ᵐ[μ] g * μ[h | G] :=
      condExp_mul_of_stronglyMeasurable_left hgm hgh hhi
    filter_upwards [h1, h2, hcondh] with ω a1 a2 a3
    refine a1.trans (a2.symm ▸ ?_)
    rw [Pi.mul_apply, a3]
    set a := l * (cm ω - c ω)
    have : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    calc g ω * (1 + a) = Real.exp (-a) * (1 + a) := rfl
      _ ≤ Real.exp (-a) * Real.exp a := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  -- conclude
  have hpull : μ[fun ω => A ω * E ω | G] =ᵐ[μ] A * μ[E | G] :=
    condExp_mul_of_stronglyMeasurable_left hA hAEi hEi
  calc ∫ ω, A ω * E ω ∂μ = ∫ ω, (μ[fun ω => A ω * E ω | G]) ω ∂μ := (integral_condExp hG).symm
    _ ≤ ∫ ω, A ω ∂μ := by
      refine integral_mono_ae integrable_condExp hAi ?_
      filter_upwards [hpull, hcondE] with ω a1 a2
      rw [a1, Pi.mul_apply]
      calc A ω * (μ[E | G]) ω ≤ A ω * 1 := mul_le_mul_of_nonneg_left a2 (hA0 ω)
        _ = A ω := mul_one _

end Step

/-! ### Adapted sequences: the exponential supermartingale bound and the interval -/

section Process

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Data of an empirical-Bernstein statement: `X s` is `ℱ s`-measurable with values in `[0,1]`
(the adapted sequence), `c s` is an `ℱ s`-measurable centre in `[0,1]` for `X (s+1)` (the predictable
centre), and `cm s` is an `ℱ s`-measurable version, with values in `[0,1]`, of the conditional
mean `E[X (s+1) | ℱ s]`. -/
structure Data (μ : Measure Ω) (ℱ : Filtration ℕ m0) where
  X : ℕ → Ω → ℝ
  c : ℕ → Ω → ℝ
  cm : ℕ → Ω → ℝ
  hX : ∀ s, StronglyMeasurable[ℱ s] (X s)
  hX01 : ∀ s ω, 0 ≤ X s ω ∧ X s ω ≤ 1
  hc : ∀ s, StronglyMeasurable[ℱ s] (c s)
  hc01 : ∀ s ω, 0 ≤ c s ω ∧ c s ω ≤ 1
  hcm : ∀ s, StronglyMeasurable[ℱ s] (cm s)
  hcm01 : ∀ s ω, 0 ≤ cm s ω ∧ cm s ω ≤ 1
  hcmE : ∀ s, μ[X (s + 1) | ℱ s] =ᵐ[μ] cm s

variable {ℱ : Filtration ℕ m0}

namespace Data

variable (D : Data μ ℱ)

/-- Deviation `∑_{s<T} (X (a+s+1) - E[X (a+s+1) | ℱ (a+s)])`. -/
noncomputable def dev (a T : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ Finset.range T, (D.X (a + s + 1) ω - D.cm (a + s) ω)

/-- Empirical variance sum `V = ∑_{s<T} (X (a+s+1) - c (a+s))²` against the predictable centres. -/
noncomputable def var (a T : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ Finset.range T, (D.X (a + s + 1) ω - D.c (a + s) ω) ^ 2

/-- Exponent `S = l · dev - ψ(l) · V`. -/
noncomputable def expo (l : ℝ) (a T : ℕ) (ω : Ω) : ℝ := l * D.dev a T ω - psi l * D.var a T ω

lemma expo_succ (l : ℝ) (a T : ℕ) (ω : Ω) :
    D.expo l a (T + 1) ω = D.expo l a T ω +
      (l * (D.X (a + T + 1) ω - D.cm (a + T) ω) - psi l * (D.X (a + T + 1) ω - D.c (a + T) ω) ^ 2) := by
  simp only [expo, dev, var, Finset.sum_range_succ]; ring

lemma expo_zero (l : ℝ) (a : ℕ) (ω : Ω) : D.expo l a 0 ω = 0 := by simp [expo, dev, var]

lemma expo_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (a T : ℕ) (ω : Ω) : D.expo l a T ω ≤ l * T := by
  induction T with
  | zero => simp [D.expo_zero]
  | succ T ih =>
    rw [D.expo_succ]
    have := D.hX01 (a + T + 1) ω; have := D.hcm01 (a + T) ω
    have : 0 ≤ psi l * (D.X (a + T + 1) ω - D.c (a + T) ω) ^ 2 := by
      have := psi_nonneg hl0 hl1; positivity
    push_cast
    nlinarith

lemma expo_ge {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (a T : ℕ) (ω : Ω) :
    -(l + psi l) * T ≤ D.expo l a T ω := by
  induction T with
  | zero => simp [D.expo_zero]
  | succ T ih =>
    rw [D.expo_succ]
    have h1 := D.hX01 (a + T + 1) ω; have h2 := D.hcm01 (a + T) ω; have h3 := D.hc01 (a + T) ω
    have : psi l * (D.X (a + T + 1) ω - D.c (a + T) ω) ^ 2 ≤ psi l := by
      have := psi_nonneg hl0 hl1
      have hsq : (D.X (a + T + 1) ω - D.c (a + T) ω) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    push_cast
    nlinarith

lemma expo_measurable (l : ℝ) (a T : ℕ) : StronglyMeasurable[ℱ (a + T)] (D.expo l a T) := by
  unfold expo dev var
  have hX : ∀ s, s < T → StronglyMeasurable[ℱ (a + T)] (D.X (a + s + 1)) := fun s hs =>
    (D.hX (a + s + 1)).mono (ℱ.mono (by omega))
  have hcm : ∀ s, s < T → StronglyMeasurable[ℱ (a + T)] (D.cm (a + s)) := fun s hs =>
    (D.hcm (a + s)).mono (ℱ.mono (by omega))
  have hc : ∀ s, s < T → StronglyMeasurable[ℱ (a + T)] (D.c (a + s)) := fun s hs =>
    (D.hc (a + s)).mono (ℱ.mono (by omega))
  refine StronglyMeasurable.sub ?_ ?_
  · refine StronglyMeasurable.const_mul ?_ _
    exact Finset.stronglyMeasurable_fun_sum (Finset.range T) (fun s hs =>
      (hX s (Finset.mem_range.1 hs)).sub (hcm s (Finset.mem_range.1 hs)))
  · refine StronglyMeasurable.const_mul ?_ _
    exact Finset.stronglyMeasurable_fun_sum (Finset.range T) (fun s hs =>
      ((hX s (Finset.mem_range.1 hs)).sub (hc s (Finset.mem_range.1 hs))).pow 2)

/-- **The exponential supermartingale bound.** `E[exp(l · dev - ψ(l) · V)] ≤ 1` for every window. -/
theorem integral_exp_expo_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (a T : ℕ) :
    ∫ ω, Real.exp (D.expo l a T ω) ∂μ ≤ 1 := by
  induction T with
  | zero => simp [D.expo_zero]
  | succ T ih =>
    have hstep := step_integral_le (μ := μ) (G := ℱ (a + T)) (m0 := m0) (ℱ.le (a + T)) hl0 hl1
      (X := D.X (a + T + 1)) (c := D.c (a + T)) (cm := D.cm (a + T))
      (A := fun ω => Real.exp (D.expo l a T ω)) (K := Real.exp (l * T))
      ((D.hX (a + T + 1)).mono (ℱ.le _)).measurable (D.hX01 _) (D.hc _) (D.hc01 _) (D.hcm _)
      (D.hcm01 _) (D.hcmE _)
      (Real.continuous_exp.comp_stronglyMeasurable (D.expo_measurable l a T))
      (fun ω => (Real.exp_pos _).le)
      (fun ω => Real.exp_le_exp.2 (D.expo_le hl0 hl1 a T ω))
    have e : (fun ω => Real.exp (D.expo l a (T + 1) ω)) = fun ω => Real.exp (D.expo l a T ω) *
        Real.exp (l * (D.X (a + T + 1) ω - D.cm (a + T) ω) -
          psi l * (D.X (a + T + 1) ω - D.c (a + T) ω) ^ 2) := by
      funext ω; rw [D.expo_succ, Real.exp_add]
    rw [e]
    exact hstep.trans ih

/-- One-sided tail (Markov): `P(l · dev - ψ(l) V ≥ log(1/δ')) ≤ δ'`. -/
theorem expo_tail {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (a T : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | Real.log (1 / δ) ≤ D.expo l a T ω} ≤ ENNReal.ofReal δ := by
  have hint : Integrable (fun ω => Real.exp (D.expo l a T ω)) μ :=
    Integrable.of_bound
      ((Real.continuous_exp.comp_stronglyMeasurable
        ((D.expo_measurable l a T).mono (ℱ.le _))).aestronglyMeasurable)
      (Real.exp (l * T)) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (D.expo_le hl0 hl1 a T ω))
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos (D.expo l a T ω)).le) hint (1 / δ)
  have hsub : {ω | Real.log (1 / δ) ≤ D.expo l a T ω} ⊆
      {ω | 1 / δ ≤ Real.exp (D.expo l a T ω)} := by
    intro ω hω
    have : Real.exp (Real.log (1 / δ)) ≤ Real.exp (D.expo l a T ω) := Real.exp_le_exp.2 hω
    rwa [Real.exp_log (by positivity)] at this
  have h1 : μ.real {ω | Real.log (1 / δ) ≤ D.expo l a T ω} ≤ δ := by
    have h2 : μ.real {ω | Real.log (1 / δ) ≤ D.expo l a T ω} ≤ μ.real {ω | 1 / δ ≤ Real.exp (D.expo l a T ω)} :=
      measureReal_mono hsub
    have h3 : 1 / δ * μ.real {ω | 1 / δ ≤ Real.exp (D.expo l a T ω)} ≤ 1 :=
      hmk.trans (D.integral_exp_expo_le hl0 hl1 a T)
    have h4 : μ.real {ω | 1 / δ ≤ Real.exp (D.expo l a T ω)} ≤ δ := by
      set q := μ.real {ω | 1 / δ ≤ Real.exp (D.expo l a T ω)}
      have h5 := mul_le_mul_of_nonneg_left h3 hδ.le
      calc q = δ * (1 / δ * q) := by field_simp
        _ ≤ δ * 1 := h5
        _ = δ := mul_one _
    linarith
  calc μ {ω | Real.log (1 / δ) ≤ D.expo l a T ω}
      = ENNReal.ofReal (μ.real {ω | Real.log (1 / δ) ≤ D.expo l a T ω}) := by
        rw [ofReal_measureReal]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal h1

/-- The reflected data `1 - X`, `1 - c`, `1 - cm` (the other side of the interval). -/
noncomputable def flip : Data μ ℱ where
  X s ω := 1 - D.X s ω
  c s ω := 1 - D.c s ω
  cm s ω := 1 - D.cm s ω
  hX s := stronglyMeasurable_const.sub (D.hX s)
  hX01 s ω := by have := D.hX01 s ω; constructor <;> linarith
  hc s := stronglyMeasurable_const.sub (D.hc s)
  hc01 s ω := by have := D.hc01 s ω; constructor <;> linarith
  hcm s := stronglyMeasurable_const.sub (D.hcm s)
  hcm01 s ω := by have := D.hcm01 s ω; constructor <;> linarith
  hcmE s := by
    have hXi : Integrable (D.X (s + 1)) μ :=
      Integrable.of_bound ((D.hX (s + 1)).mono (ℱ.le _)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (D.hX01 _ ω).1]; exact (D.hX01 _ ω).2)
    have h1 := condExp_sub (m := ℱ s) (μ := μ) (integrable_const (1 : ℝ)) hXi
    have h2 : (fun ω => 1 - D.X (s + 1) ω) = (fun _ : Ω => (1 : ℝ)) - D.X (s + 1) := rfl
    rw [h2]
    filter_upwards [h1, D.hcmE s] with ω a1 a2
    rw [a1]
    simp only [Pi.sub_apply, condExp_const (ℱ.le s)]
    rw [a2]

lemma flip_dev (a T : ℕ) (ω : Ω) : D.flip.dev a T ω = -D.dev a T ω := by
  simp only [dev, flip, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma flip_var (a T : ℕ) (ω : Ω) : D.flip.var a T ω = D.var a T ω := by
  simp only [var, flip]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Empirical-Bernstein interval for adapted sequences (Result L2 (ii)).** For any finite family
of parameters `l_k ∈ (0,1)` fixed in advance (`K ≥ 1` of them) and `δ ∈ (0,1]`, with probability at
least `1 - δ`, simultaneously for all `k`,
`|∑_s (X_{s+1} - E[X_{s+1} | ℱ_s])| ≤ (log(2K/δ) + ψ(l_k) V)/l_k`, `V = ∑ (X_{s+1} - c_s)²`. -/
theorem eb_interval {K : ℕ} (hK : 0 < K) (lams : Fin K → ℝ) (h0 : ∀ k, 0 < lams k)
    (h1 : ∀ k, lams k < 1) (a T : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ k, (Real.log (2 * K / δ) + psi (lams k) * D.var a T ω) / lams k < |D.dev a T ω|} ≤
      ENNReal.ofReal δ := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  set δ' : ℝ := δ / (2 * K) with hδ'
  have hδ'pos : 0 < δ' := by positivity
  have hlog : Real.log (1 / δ') = Real.log (2 * K / δ) := by
    rw [hδ']; congr 1; field_simp
  -- the two events for each `k`
  set Ep : Fin K → Set Ω := fun k => {ω | Real.log (1 / δ') ≤ D.expo (lams k) a T ω} with hEp
  set Em : Fin K → Set Ω := fun k => {ω | Real.log (1 / δ') ≤ D.flip.expo (lams k) a T ω} with hEm
  have hsub : {ω | ∃ k, (Real.log (2 * K / δ) + psi (lams k) * D.var a T ω) / lams k <
      |D.dev a T ω|} ⊆ ⋃ k, (Ep k ∪ Em k) := by
    intro ω ⟨k, hk⟩
    simp only [Set.mem_iUnion]
    refine ⟨k, ?_⟩
    have hl := h0 k
    rw [div_lt_iff₀ hl] at hk
    rcases le_total 0 (D.dev a T ω) with hd | hd
    · left
      show Real.log (1 / δ') ≤ D.expo (lams k) a T ω
      rw [hlog]; unfold expo
      rw [abs_of_nonneg hd] at hk
      nlinarith
    · right
      show Real.log (1 / δ') ≤ D.flip.expo (lams k) a T ω
      rw [hlog]; unfold expo
      rw [D.flip_dev, D.flip_var]
      rw [abs_of_nonpos hd] at hk
      nlinarith
  calc μ {ω | ∃ k, (Real.log (2 * K / δ) + psi (lams k) * D.var a T ω) / lams k <
        |D.dev a T ω|}
      ≤ μ (⋃ k, (Ep k ∪ Em k)) := measure_mono hsub
    _ ≤ ∑ k, μ (Ep k ∪ Em k) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ k : Fin K, (ENNReal.ofReal δ' + ENNReal.ofReal δ') := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
        · exact D.expo_tail (h0 k).le (h1 k) a T hδ'pos
        · exact D.flip.expo_tail (h0 k).le (h1 k) a T hδ'pos
    _ = ENNReal.ofReal δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_add hδ'pos.le hδ'pos.le, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hδ']; field_simp; ring


/-! ### Ville's inequality for the exponential process (time-uniform version) -/

/-- One increment `ξ_{a+T}` of the exponent. -/
noncomputable def xi (l : ℝ) (a T : ℕ) (ω : Ω) : ℝ :=
  l * (D.X (a + T + 1) ω - D.cm (a + T) ω) - psi l * (D.X (a + T + 1) ω - D.c (a + T) ω) ^ 2

lemma expo_succ' (l : ℝ) (a T : ℕ) (ω : Ω) : D.expo l a (T + 1) ω = D.expo l a T ω + D.xi l a T ω :=
  D.expo_succ l a T ω

lemma xi_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (a T : ℕ) (ω : Ω) : D.xi l a T ω ≤ l := by
  have := D.hX01 (a + T + 1) ω; have := D.hcm01 (a + T) ω
  have : 0 ≤ psi l * (D.X (a + T + 1) ω - D.c (a + T) ω) ^ 2 := by
    have := psi_nonneg hl0 hl1; positivity
  unfold xi; nlinarith

lemma xi_measurable (l : ℝ) (a T : ℕ) : StronglyMeasurable[ℱ (a + T + 1)] (D.xi l a T) := by
  have h1 : StronglyMeasurable[ℱ (a + T + 1)] (D.X (a + T + 1)) := D.hX _
  have h2 : StronglyMeasurable[ℱ (a + T + 1)] (D.cm (a + T)) :=
    (D.hcm _).mono (ℱ.mono (Nat.le_succ _))
  have h3 : StronglyMeasurable[ℱ (a + T + 1)] (D.c (a + T)) :=
    (D.hc _).mono (ℱ.mono (Nat.le_succ _))
  unfold xi
  exact ((h1.sub h2).const_mul l).sub (((h1.sub h3).pow 2).const_mul _)

/-- The exponential process stopped (frozen) once it reaches `c`. -/
noncomputable def stopp (l c : ℝ) (a : ℕ) : ℕ → Ω → ℝ
  | 0, _ => 1
  | T + 1, ω => stopp l c a T ω * (if stopp l c a T ω < c then Real.exp (D.xi l a T ω) else 1)

lemma stopp_nonneg (l c : ℝ) (a : ℕ) : ∀ T ω, 0 ≤ D.stopp l c a T ω := by
  intro T
  induction T with
  | zero => intro ω; simp [stopp]
  | succ T ih =>
    intro ω
    simp only [stopp]
    refine mul_nonneg (ih ω) ?_
    split_ifs
    · exact (Real.exp_pos _).le
    · exact zero_le_one

lemma stopp_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (c : ℝ) (a : ℕ) :
    ∀ T ω, D.stopp l c a T ω ≤ Real.exp (l * T) := by
  intro T
  induction T with
  | zero => intro ω; simp [stopp]
  | succ T ih =>
    intro ω
    simp only [stopp]
    have h0 := D.stopp_nonneg l c a T ω
    have hf : (if D.stopp l c a T ω < c then Real.exp (D.xi l a T ω) else 1) ≤ Real.exp l := by
      split_ifs
      · exact Real.exp_le_exp.2 (D.xi_le hl0 hl1 a T ω)
      · simpa using Real.exp_le_exp.2 hl0
    have hf0 : 0 ≤ (if D.stopp l c a T ω < c then Real.exp (D.xi l a T ω) else 1) := by
      split_ifs
      · exact (Real.exp_pos _).le
      · exact zero_le_one
    calc _ ≤ Real.exp (l * T) * Real.exp l := mul_le_mul (ih ω) hf hf0 (Real.exp_pos _).le
      _ = Real.exp (l * ((T + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; push_cast; ring_nf

lemma stopp_measurable (l c : ℝ) (a : ℕ) :
    ∀ T, StronglyMeasurable[ℱ (a + T)] (D.stopp l c a T) := by
  intro T
  induction T with
  | zero => exact stronglyMeasurable_const
  | succ T ih =>
    have h1 : StronglyMeasurable[ℱ (a + (T + 1))] (D.stopp l c a T) :=
      ih.mono (ℱ.mono (by omega))
    have h2 : StronglyMeasurable[ℱ (a + (T + 1))] (D.xi l a T) := by
      have := D.xi_measurable l a T
      rwa [show a + T + 1 = a + (T + 1) by ring] at this
    show StronglyMeasurable[ℱ (a + (T + 1))] fun ω =>
      D.stopp l c a T ω * (if D.stopp l c a T ω < c then Real.exp (D.xi l a T ω) else 1)
    refine h1.mul (StronglyMeasurable.ite ?_ ?_ stronglyMeasurable_const)
    · exact measurableSet_lt h1.measurable measurable_const
    · exact Real.continuous_exp.comp_stronglyMeasurable h2

lemma integral_stopp_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (c : ℝ) (a : ℕ) :
    ∀ T, ∫ ω, D.stopp l c a T ω ∂μ ≤ 1 := by
  intro T
  induction T with
  | zero => simp [stopp]
  | succ T ih =>
    set S := D.stopp l c a T with hS
    have hSm : StronglyMeasurable[ℱ (a + T)] S := D.stopp_measurable l c a T
    set Aa : Ω → ℝ := fun ω => if S ω < c then S ω else 0 with hAa
    have hAm : StronglyMeasurable[ℱ (a + T)] Aa :=
      StronglyMeasurable.ite (measurableSet_lt hSm.measurable measurable_const) hSm
        stronglyMeasurable_const
    have hA0 : ∀ ω, 0 ≤ Aa ω := fun ω => by
      simp only [hAa]; split_ifs
      · exact D.stopp_nonneg l c a T ω
      · exact le_rfl
    have hAK : ∀ ω, Aa ω ≤ Real.exp (l * T) := fun ω => by
      simp only [hAa]; split_ifs
      · exact D.stopp_le hl0 hl1 c a T ω
      · exact (Real.exp_pos _).le
    have hstep := step_integral_le (μ := μ) (G := ℱ (a + T)) (m0 := m0) (ℱ.le (a + T)) hl0 hl1
      (X := D.X (a + T + 1)) (c := D.c (a + T)) (cm := D.cm (a + T)) (A := Aa)
      (K := Real.exp (l * T))
      ((D.hX (a + T + 1)).mono (ℱ.le _)).measurable (D.hX01 _) (D.hc _) (D.hc01 _) (D.hcm _)
      (D.hcm01 _) (D.hcmE _) hAm hA0 hAK
    -- integrability
    have hmeas : ∀ f : Ω → ℝ, StronglyMeasurable[ℱ (a + T)] f → StronglyMeasurable f :=
      fun f hf => hf.mono (ℱ.le _)
    have hSi : Integrable S μ :=
      Integrable.of_bound (hmeas _ hSm).aestronglyMeasurable (Real.exp (l * T))
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (D.stopp_nonneg l c a T ω)]
          exact D.stopp_le hl0 hl1 c a T ω)
    have hAi : Integrable Aa μ :=
      Integrable.of_bound (hmeas _ hAm).aestronglyMeasurable (Real.exp (l * T))
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hA0 ω)]; exact hAK ω)
    set Ex : Ω → ℝ := fun ω => Real.exp (l * (D.X (a + T + 1) ω - D.cm (a + T) ω) -
      psi l * (D.X (a + T + 1) ω - D.c (a + T) ω) ^ 2) with hEx
    have hExm : StronglyMeasurable Ex := by
      have := D.xi_measurable l a T
      exact Real.continuous_exp.comp_stronglyMeasurable (this.mono (ℱ.le _))
    have hEb : ∀ ω, |Ex ω| ≤ Real.exp l := fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (D.xi_le hl0 hl1 a T ω)
    have hAEi : Integrable (fun ω => Aa ω * Ex ω) μ :=
      Integrable.of_bound ((hmeas _ hAm).mul hExm).aestronglyMeasurable
        (Real.exp (l * T) * Real.exp l) (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA0 ω)]
          exact mul_le_mul (hAK ω) (hEb ω) (abs_nonneg _) (Real.exp_pos _).le)
    have hid : ∀ ω, D.stopp l c a (T + 1) ω = S ω + (Aa ω * Ex ω - Aa ω) := by
      intro ω
      simp only [stopp, hAa, hEx, hS, xi]
      split_ifs <;> ring
    have : ∫ ω, D.stopp l c a (T + 1) ω ∂μ = ∫ ω, S ω ∂μ + (∫ ω, Aa ω * Ex ω ∂μ - ∫ ω, Aa ω ∂μ) := by
      have hdiff : Integrable (fun ω => Aa ω * Ex ω - Aa ω) μ := hAEi.sub hAi
      simp_rw [hid]
      rw [integral_add hSi hdiff, integral_sub hAEi hAi]
    rw [this]
    have hstep' : ∫ ω, Aa ω * Ex ω ∂μ ≤ ∫ ω, Aa ω ∂μ := by
      simpa only [hEx, xi] using hstep
    linarith

lemma stopp_succ (l c : ℝ) (a T : ℕ) (ω : Ω) : D.stopp l c a (T + 1) ω =
    D.stopp l c a T ω * (if D.stopp l c a T ω < c then Real.exp (D.xi l a T ω) else 1) := rfl

/-- Before crossing, the stopped process equals the exponential process. -/
lemma stopp_eq (l c : ℝ) (a : ℕ) :
    ∀ T ω, (∀ t ≤ T, Real.exp (D.expo l a t ω) < c) →
      D.stopp l c a T ω = Real.exp (D.expo l a T ω) := by
  intro T
  induction T with
  | zero => intro ω _; simp [stopp, D.expo_zero]
  | succ T ih =>
    intro ω h
    have h1 : D.stopp l c a T ω = Real.exp (D.expo l a T ω) := ih ω fun t ht => h t (by omega)
    have h2 : Real.exp (D.expo l a T ω) < c := h T (by omega)
    rw [D.stopp_succ, h1, if_pos h2, ← Real.exp_add, ← D.expo_succ']

/-- If the exponential process reached `c` by time `T`, the stopped process is at least `c`. -/
lemma stopp_ge (l c : ℝ) (a : ℕ) :
    ∀ T ω, (∃ t ≤ T, c ≤ Real.exp (D.expo l a t ω)) → c ≤ D.stopp l c a T ω := by
  intro T
  induction T with
  | zero =>
    intro ω ⟨t, ht, h⟩
    obtain rfl : t = 0 := by omega
    simpa [stopp, D.expo_zero] using h
  | succ T ih =>
    intro ω ⟨t, ht, h⟩
    by_cases hex : ∃ t' ≤ T, c ≤ Real.exp (D.expo l a t' ω)
    · have hc := ih ω hex
      rw [D.stopp_succ, if_neg (not_lt.2 hc), mul_one]; exact hc
    · push_neg at hex
      have htt : t = T + 1 := by
        by_contra hne
        exact absurd h (not_le.2 (hex t (by omega)))
      subst htt
      have h1 := D.stopp_eq l c a T ω (fun t' ht' => hex t' ht')
      rw [D.stopp_succ, h1, if_pos (hex T le_rfl), ← Real.exp_add,
        ← D.expo_succ']
      exact h

/-- **Ville's inequality (time-uniform exponential bound).** For fixed `l ∈ [0,1)` and any horizon
`T₀`, `P(∃ t ≤ T₀, l · dev_t - ψ(l) V_t ≥ log(1/δ)) ≤ δ`. -/
theorem ville {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (a T₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ t ≤ T₀, Real.log (1 / δ) ≤ D.expo l a t ω} ≤ ENNReal.ofReal δ := by
  set c : ℝ := 1 / δ with hc
  have hcp : 0 < c := by positivity
  have hint : Integrable (fun ω => D.stopp l c a T₀ ω) μ :=
    Integrable.of_bound ((D.stopp_measurable l c a T₀).mono (ℱ.le _)).aestronglyMeasurable
      (Real.exp (l * T₀)) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (D.stopp_nonneg l c a T₀ ω)]
        exact D.stopp_le hl0 hl1 c a T₀ ω)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun ω => D.stopp_nonneg l c a T₀ ω) hint c
  have hsub : {ω | ∃ t ≤ T₀, Real.log (1 / δ) ≤ D.expo l a t ω} ⊆ {ω | c ≤ D.stopp l c a T₀ ω} := by
    intro ω ⟨t, ht, h⟩
    refine D.stopp_ge l c a T₀ ω ⟨t, ht, ?_⟩
    have : Real.exp (Real.log (1 / δ)) ≤ Real.exp (D.expo l a t ω) := Real.exp_le_exp.2 h
    rwa [Real.exp_log (by positivity)] at this
  have h1 : μ.real {ω | ∃ t ≤ T₀, Real.log (1 / δ) ≤ D.expo l a t ω} ≤ δ := by
    have h2 := measureReal_mono (μ := μ) hsub
    have h3 : c * μ.real {ω | c ≤ D.stopp l c a T₀ ω} ≤ 1 :=
      hmk.trans (D.integral_stopp_le hl0 hl1 c a T₀)
    set q := μ.real {ω | c ≤ D.stopp l c a T₀ ω}
    have h5 := mul_le_mul_of_nonneg_left h3 hδ.le
    have : q ≤ δ := calc q = δ * (c * q) := by rw [hc]; field_simp
      _ ≤ δ * 1 := h5
      _ = δ := mul_one _
    linarith
  calc μ {ω | ∃ t ≤ T₀, Real.log (1 / δ) ≤ D.expo l a t ω}
      = ENNReal.ofReal (μ.real {ω | ∃ t ≤ T₀, Real.log (1 / δ) ≤ D.expo l a t ω}) := by
        rw [ofReal_measureReal]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal h1

end Data

end Process


end EB

end LOORisk

end Formal.Stats.NoiseConfounding
