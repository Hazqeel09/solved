import Mathlib
import Formal.Stats.ELONDReuse.GeneralMain
import Formal.Stats.ELONDReuse.GeneralMeas

/-!
# e-LOND on reused panels over arbitrary probability spaces: the stated theorems

* `fdr_single_panel_lintegral`, `fdr_single_panel_integral`: Theorem 1 (finite measure, only the
  unconditional bound `E[e_u] ≤ 1` at each null node).
* `fdr_retire_at_first_commit_lintegral`, `fdr_retire_at_first_commit_integral`: Corollary 1.
* `fdr_panels_integral`: Theorem 2 (several panels, conditional validity given the history), the
  lower-integral version is `fdr_panels_lintegral` in `GeneralMain.lean`.
* `fdr_epoch_count_code_lintegral`, `fdr_epoch_count_code_integral`: Theorem D.
-/

open MeasureTheory Finset

namespace Formal.Stats.ELONDReuse.General

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

lemma fdp_nonneg (S : Strategy Ω) (α : ℝ) (K P : ℕ) (ω : Ω) : 0 ≤ fdp S α K P ω := by
  unfold fdp; positivity

/-- From a lower-integral bound to a bound on the Bochner integral, for a measurable
nonnegative function. -/
lemma integral_le_of_lintegral_le {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hfm : Measurable f)
    {α : ℝ} (hα : 0 ≤ α) (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal α) :
    ∫ ω, f ω ∂μ ≤ α := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
    hfm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hα h

/-- **Theorem 2, Bochner form.** As `fdr_panels_lintegral`, for measurable data: the FDR
`E[V / max(R, 1)]` of the run is at most `α`. -/
theorem fdr_panels_integral [IsProbabilityMeasure μ] (S : Strategy Ω) {α : ℝ} (hα : 0 ≤ α)
    (hS : MeasStrategy S)
    (K P : ℕ) (H : ℕ → MeasurableSpace Ω) (hH : ∀ j, H j ≤ m0)
    (G : ℕ → Ω → ℝ) (hGm : ∀ j < P, StronglyMeasurable[H j] (G j))
    (hG0 : ∀ j < P, ∀ ω, 0 ≤ G j ω) (hGsum : ∀ ω, ∑ j ∈ range P, G j ω ≤ 1)
    (h : List Bool → ℝ) (hh0 : ∀ u, 0 ≤ h u) (hhsum : ∑ t ∈ range K, ∑ u ∈ strs t, h u ≤ 1)
    (hφ : ∀ j < P, ∀ u, u.length < K → ∀ T ω, S.φ j u T ω ≤ G j ω * h u)
    (hnm : ∀ j < P, ∀ u, u.length < K →
      StronglyMeasurable[H j] (fun ω => if S.nl j u ω = true then (1 : ℝ) else 0))
    (he0 : ∀ j < P, ∀ u, u.length < K → ∀ ω, 0 ≤ S.ev j u ω)
    (he : ∀ j < P, ∀ u, u.length < K → Integrable (S.ev j u) μ)
    (hce : ∀ j < P, ∀ u, u.length < K →
      ∀ᵐ ω ∂μ, S.nl j u ω = true → (μ[S.ev j u | H j]) ω ≤ 1) :
    ∫ ω, fdp S α K P ω ∂μ ≤ α :=
  integral_le_of_lintegral_le (fdp_nonneg S α K P) (hS.measurable_fdp K P) hα
    (fdr_panels_lintegral S hα K P H hH G hGm hG0 hGsum h hh0 hhsum hφ hnm he0 he hce)

/-- **Theorem 1 (one panel, arbitrary finite measure space), lower-integral form.** The nodes
`u` of length `< K` have nullness `nl u` (a function of the transcript only), weights `g ≥ 0` with
`∑_{|u|<K} g(u) ≤ 1`, level factors `φ(u) ≤ g(u)`, e-variables `e_u ≥ 0` with `E[e_u] ≤ 1` at
the null nodes (the unconditional bound only), and any activity rule (an arbitrary function of the
transcript and of the whole sample). Then `E[V / max(R,1)] ≤ α ∑ g ≤ α`, with `R`, `V`
computed by the run. -/
theorem fdr_single_panel_lintegral [IsFiniteMeasure μ] (S : Strategy Ω) {α : ℝ} (hα : 0 ≤ α)
    (K : ℕ) (g : List Bool → ℝ) (hg0 : ∀ u, 0 ≤ g u)
    (hgsum : ∑ t ∈ range K, ∑ u ∈ strs t, g u ≤ 1)
    (nl : List Bool → Bool) (hnl : ∀ u ω, S.nl 0 u ω = nl u)
    (hφ : ∀ u, u.length < K → ∀ T ω, S.φ 0 u T ω ≤ g u)
    (he0 : ∀ u, u.length < K → ∀ ω, 0 ≤ S.ev 0 u ω)
    (hmean : ∀ u, u.length < K → nl u = true →
      Integrable (S.ev 0 u) μ ∧ ∫ ω, S.ev 0 u ω ∂μ ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (fdp S α K 1 ω) ∂μ ≤
        ENNReal.ofReal (α * ∑ t ∈ range K, ∑ u ∈ strs t, g u) ∧
      α * ∑ t ∈ range K, ∑ u ∈ strs t, g u ≤ α := by
  have hg : 0 ≤ ∑ t ∈ range K, ∑ u ∈ strs t, g u :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun u _ => hg0 u
  have hle2 : α * ∑ t ∈ range K, ∑ u ∈ strs t, g u ≤ α := by nlinarith
  refine ⟨?_, hle2⟩
  set B : Ω → ℝ := fun ω => α * ∑ t ∈ range K, ∑ u ∈ strs t,
    (if nl u = true then g u * S.ev 0 u ω else 0) with hBdef
  have hterm : ∀ t ∈ range K, ∀ u ∈ strs t,
      Integrable (fun ω => if nl u = true then g u * S.ev 0 u ω else 0) μ ∧
        ∫ ω, (if nl u = true then g u * S.ev 0 u ω else 0) ∂μ ≤ g u := by
    intro t ht u hu
    have hul : u.length < K := by rw [mem_strs.mp hu]; exact Finset.mem_range.mp ht
    by_cases hn : nl u = true
    · simp only [hn, ↓reduceIte]
      obtain ⟨hi, hm⟩ := hmean u hul hn
      refine ⟨hi.const_mul _, ?_⟩
      rw [integral_const_mul]
      nlinarith [hg0 u]
    · simp [hn, hg0 u]
  have hBint : Integrable B μ :=
    (integrable_finsetSum _ fun t ht => integrable_finsetSum _ fun u hu =>
      (hterm t ht u hu).1).const_mul α
  have hB0 : ∀ ω, 0 ≤ B ω := fun ω =>
    mul_nonneg hα (Finset.sum_nonneg fun t ht => Finset.sum_nonneg fun u hu => by
      have hul : u.length < K := by rw [mem_strs.mp hu]; exact Finset.mem_range.mp ht
      split_ifs
      · exact mul_nonneg (hg0 u) (he0 u hul ω)
      · exact le_rfl)
  have hpt : ∀ ω, fdp S α K 1 ω ≤ B ω := by
    intro ω
    have := fdp_le S ω hα K 1 (fun _ => 1) (fun _ _ => zero_le_one) g hg0
      (fun j hj u hu => by
        obtain rfl : j = 0 := by omega
        exact he0 u hu ω)
      (fun j hj u hu T => by
        obtain rfl : j = 0 := by omega
        simpa using hφ u hu T ω)
    simpa [hBdef, hnl] using this
  have hIB : ∫ ω, B ω ∂μ ≤ α * ∑ t ∈ range K, ∑ u ∈ strs t, g u := by
    simp only [hBdef]
    rw [integral_const_mul, integral_finsetSum _ fun t ht =>
      integrable_finsetSum _ fun u hu => (hterm t ht u hu).1]
    refine mul_le_mul_of_nonneg_left ?_ hα
    refine Finset.sum_le_sum fun t ht => ?_
    rw [integral_finsetSum _ fun u hu => (hterm t ht u hu).1]
    exact Finset.sum_le_sum fun u hu => (hterm t ht u hu).2
  calc ∫⁻ ω, ENNReal.ofReal (fdp S α K 1 ω) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (B ω) ∂μ :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (∫ ω, B ω ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hBint (Filter.Eventually.of_forall hB0)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hIB

/-- **Theorem 1, Bochner form** (measurable data). -/
theorem fdr_single_panel_integral [IsFiniteMeasure μ] (S : Strategy Ω) {α : ℝ} (hα : 0 ≤ α)
    (hS : MeasStrategy S) (K : ℕ) (g : List Bool → ℝ) (hg0 : ∀ u, 0 ≤ g u)
    (hgsum : ∑ t ∈ range K, ∑ u ∈ strs t, g u ≤ 1)
    (nl : List Bool → Bool) (hnl : ∀ u ω, S.nl 0 u ω = nl u)
    (hφ : ∀ u, u.length < K → ∀ T ω, S.φ 0 u T ω ≤ g u)
    (he0 : ∀ u, u.length < K → ∀ ω, 0 ≤ S.ev 0 u ω)
    (hmean : ∀ u, u.length < K → nl u = true →
      Integrable (S.ev 0 u) μ ∧ ∫ ω, S.ev 0 u ω ∂μ ≤ 1) :
    ∫ ω, fdp S α K 1 ω ∂μ ≤ α * ∑ t ∈ range K, ∑ u ∈ strs t, g u ∧
      α * ∑ t ∈ range K, ∑ u ∈ strs t, g u ≤ α := by
  obtain ⟨h1, h2⟩ := fdr_single_panel_lintegral S hα K g hg0 hgsum nl hnl hφ he0 hmean
  have hg : 0 ≤ ∑ t ∈ range K, ∑ u ∈ strs t, g u :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun u _ => hg0 u
  exact ⟨integral_le_of_lintegral_le (fdp_nonneg S α K 1) (hS.measurable_fdp K 1)
    (mul_nonneg hα hg) h1, h2⟩

/-- **Corollary 1, lower-integral form.** `g(u) = γ_{|u|+1}` on commit-free transcripts and `0`
elsewhere, so a node after a commit has level `0` and never commits: the analyst is retired at its
first commit whatever its activity rule says, and the levels reached are the plain e-LOND levels
(`retire_level`). Then `FDR ≤ α ∑_{t<K} γ_{t+1} ≤ α`. -/
theorem fdr_retire_at_first_commit_lintegral [IsFiniteMeasure μ] (S : Strategy Ω) {α : ℝ}
    (hα : 0 ≤ α) (K : ℕ) (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t)
    (hγsum : ∑ t ∈ range K, γ (t + 1) ≤ 1)
    (nl : List Bool → Bool) (hnl : ∀ u ω, S.nl 0 u ω = nl u)
    (hφ : ∀ u, u.length < K → ∀ T ω,
      S.φ 0 u T ω ≤ if commits u = 0 then γ (u.length + 1) else 0)
    (he0 : ∀ u, u.length < K → ∀ ω, 0 ≤ S.ev 0 u ω)
    (hmean : ∀ u, u.length < K → nl u = true →
      Integrable (S.ev 0 u) μ ∧ ∫ ω, S.ev 0 u ω ∂μ ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (fdp S α K 1 ω) ∂μ ≤
        ENNReal.ofReal (α * ∑ t ∈ range K, γ (t + 1)) ∧
      α * ∑ t ∈ range K, γ (t + 1) ≤ α := by
  have hsum : ∑ t ∈ range K, ∑ u ∈ strs t,
      (if commits u = 0 then γ (u.length + 1) else 0) = ∑ t ∈ range K, γ (t + 1) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have : ∀ u ∈ strs t, (if commits u = 0 then γ (u.length + 1) else 0) =
        if u = List.replicate t false then γ (t + 1) else 0 := by
      intro u hu
      have hl := mem_strs.mp hu
      subst hl
      have : commits u = 0 ↔ u = List.replicate u.length false := by
        unfold commits
        rw [List.count_eq_zero]
        constructor
        · intro h; apply List.eq_replicate_iff.mpr
          refine ⟨rfl, fun b hb => ?_⟩
          cases b
          · rfl
          · exact absurd hb (by simpa using h)
        · intro h; rw [h]; simp
      simp only [this]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (strs t) (List.replicate t false)
      (fun _ => γ (t + 1))]
    simp [mem_strs]
  have h := fdr_single_panel_lintegral S hα K (fun u => if commits u = 0 then γ (u.length + 1) else 0)
    (fun u => by split_ifs; exacts [hγ _, le_rfl]) (by rw [hsum]; exact hγsum) nl hnl hφ he0 hmean
  rw [hsum] at h
  exact h

/-- **Corollary 1, Bochner form** (measurable data). -/
theorem fdr_retire_at_first_commit_integral [IsFiniteMeasure μ] (S : Strategy Ω) {α : ℝ}
    (hα : 0 ≤ α) (hS : MeasStrategy S) (K : ℕ) (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t)
    (hγsum : ∑ t ∈ range K, γ (t + 1) ≤ 1)
    (nl : List Bool → Bool) (hnl : ∀ u ω, S.nl 0 u ω = nl u)
    (hφ : ∀ u, u.length < K → ∀ T ω,
      S.φ 0 u T ω ≤ if commits u = 0 then γ (u.length + 1) else 0)
    (he0 : ∀ u, u.length < K → ∀ ω, 0 ≤ S.ev 0 u ω)
    (hmean : ∀ u, u.length < K → nl u = true →
      Integrable (S.ev 0 u) μ ∧ ∫ ω, S.ev 0 u ω ∂μ ≤ 1) :
    ∫ ω, fdp S α K 1 ω ∂μ ≤ α * ∑ t ∈ range K, γ (t + 1) ∧
      α * ∑ t ∈ range K, γ (t + 1) ≤ α := by
  obtain ⟨h1, h2⟩ := fdr_retire_at_first_commit_lintegral S hα K γ hγ hγsum nl hnl hφ he0 hmean
  have hg : 0 ≤ ∑ t ∈ range K, γ (t + 1) := Finset.sum_nonneg fun t _ => hγ _
  exact ⟨integral_le_of_lintegral_le (fdp_nonneg S α K 1) (hS.measurable_fdp K 1)
    (mul_nonneg hα hg) h1, h2⟩

/-- **Theorem D, lower-integral form** (epoch-budgeted count code). Panel `j` (0-based) has the
budget `G_j = 1/((j+1)(j+2))`, the level factor at node `u` is at most
`G_j γ_{|u|+1} w(r(u)) / C(|u|, r(u))` (`countH γ u`), where `w(r) = 1/((r+1)(r+2))`; the
history σ-algebras, e-variable validity and the activity rule are as in `fdr_panels_lintegral`.
For every number of panels `P` and every horizon `K`: `FDR ≤ α`. -/
theorem fdr_epoch_count_code_lintegral [IsProbabilityMeasure μ] (S : Strategy Ω) {α : ℝ}
    (hα : 0 ≤ α) (K P : ℕ) (H : ℕ → MeasurableSpace Ω) (hH : ∀ j, H j ≤ m0)
    (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (hγsum : ∑ t ∈ range K, γ (t + 1) ≤ 1)
    (hφ : ∀ j < P, ∀ u, u.length < K → ∀ T ω, S.φ j u T ω ≤ epochBudget j * countH γ u)
    (hnm : ∀ j < P, ∀ u, u.length < K →
      StronglyMeasurable[H j] (fun ω => if S.nl j u ω = true then (1 : ℝ) else 0))
    (he0 : ∀ j < P, ∀ u, u.length < K → ∀ ω, 0 ≤ S.ev j u ω)
    (he : ∀ j < P, ∀ u, u.length < K → Integrable (S.ev j u) μ)
    (hce : ∀ j < P, ∀ u, u.length < K →
      ∀ᵐ ω ∂μ, S.nl j u ω = true → (μ[S.ev j u | H j]) ω ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (fdp S α K P ω) ∂μ ≤ ENNReal.ofReal α := by
  refine fdr_panels_lintegral S hα K P H hH (fun j _ => epochBudget j)
    (fun j _ => stronglyMeasurable_const) (fun j _ _ => ?_) (fun _ => ?_)
    (countH γ) (fun u => ?_) ((count_code_tree_sum_le γ hγ K).trans hγsum) hφ hnm he0 he hce
  · unfold epochBudget; positivity
  · rw [epoch_budget_sum P]
    have : 0 ≤ 1 / ((P : ℝ) + 1) := by positivity
    linarith
  · unfold countH; exact mul_nonneg (hγ _) (countCode_nonneg _ _)

/-- **Theorem D, Bochner form** (measurable data). -/
theorem fdr_epoch_count_code_integral [IsProbabilityMeasure μ] (S : Strategy Ω) {α : ℝ}
    (hα : 0 ≤ α) (hS : MeasStrategy S) (K P : ℕ) (H : ℕ → MeasurableSpace Ω)
    (hH : ∀ j, H j ≤ m0)
    (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (hγsum : ∑ t ∈ range K, γ (t + 1) ≤ 1)
    (hφ : ∀ j < P, ∀ u, u.length < K → ∀ T ω, S.φ j u T ω ≤ epochBudget j * countH γ u)
    (hnm : ∀ j < P, ∀ u, u.length < K →
      StronglyMeasurable[H j] (fun ω => if S.nl j u ω = true then (1 : ℝ) else 0))
    (he0 : ∀ j < P, ∀ u, u.length < K → ∀ ω, 0 ≤ S.ev j u ω)
    (he : ∀ j < P, ∀ u, u.length < K → Integrable (S.ev j u) μ)
    (hce : ∀ j < P, ∀ u, u.length < K →
      ∀ᵐ ω ∂μ, S.nl j u ω = true → (μ[S.ev j u | H j]) ω ≤ 1) :
    ∫ ω, fdp S α K P ω ∂μ ≤ α :=
  integral_le_of_lintegral_le (fdp_nonneg S α K P) (hS.measurable_fdp K P) hα
    (fdr_epoch_count_code_lintegral S hα K P H hH γ hγ hγsum hφ hnm he0 he hce)

end Formal.Stats.ELONDReuse.General
