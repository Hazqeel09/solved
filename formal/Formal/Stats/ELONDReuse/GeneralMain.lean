import Mathlib
import Formal.Stats.ELONDReuse.GeneralRun

/-!
# e-LOND on reused panels over arbitrary probability spaces: Theorems 1, 2, D, Corollary 1

Statements on an arbitrary probability space `(Ω, m0, μ)` with sub-σ-algebras `H j` (the history
before panel `j`; the theorems do not need them to be nested), the run defined in
`Formal.Stats.ELONDReuse.GeneralRun` (no assumed commit-count inequality), conditional validity
`μ[e | H j] ≤ 1` a.e. on the null nodes as the only e-value hypothesis, and activity rules `act`
that are arbitrary functions of the whole sample (see the remark after `fdr_panels_lintegral`
and `GeneralCounter.lean` for what this does and does not allow).

Credit: the tower-property step (`integral_pred_mul_le`, `node_bound`) and the reduction
`E[a e] ≤ E[a]` for an `H j`-measurable weight `a ∈ [0,1]` follow `Arah.CondFdr` /
`Arah.GateReuse.multi_panel_fdr_bound`; the statements here drop the assumptions `hR`
(commit-count inequality) and integrability of the FDP.
-/

open MeasureTheory Finset

namespace Formal.Stats.ELONDReuse.General

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Tower step: for an `m`-measurable weight `a ∈ [0,1]` and a nonnegative integrable `e` with
`μ[e | m] ≤ 1` a.e., `∫ a e ≤ ∫ a`. -/
lemma integral_pred_mul_le [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    (a e : Ω → ℝ) (ha : StronglyMeasurable[m] a) (ha0 : ∀ ω, 0 ≤ a ω) (hab : ∀ ω, a ω ≤ 1)
    (he : Integrable e μ) (hce : μ[e | m] ≤ᵐ[μ] fun _ => 1) :
    ∫ ω, a ω * e ω ∂μ ≤ ∫ ω, a ω ∂μ := by
  have : SigmaFinite (μ.trim hm) := inferInstance
  have hbd : ∀ᵐ ω ∂μ, ‖a ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (ha0 ω)]; exact hab ω
  have hae : Integrable (fun ω => a ω * e ω) μ :=
    he.bdd_mul (c := 1) (ha.mono hm).aestronglyMeasurable hbd
  have h1 : ∫ ω, a ω * e ω ∂μ = ∫ ω, (μ[fun ω => a ω * e ω | m]) ω ∂μ :=
    (integral_condExp hm).symm
  have h2 : μ[fun ω => a ω * e ω | m] =ᵐ[μ] fun ω => a ω * (μ[e | m]) ω :=
    condExp_mul_of_stronglyMeasurable_left ha hae he
  have hai : Integrable a μ :=
    Integrable.of_bound ((ha.mono hm).aestronglyMeasurable) 1 hbd
  rw [h1, integral_congr_ae h2]
  have h3 : ∀ᵐ ω ∂μ, a ω * (μ[e | m]) ω ≤ a ω := by
    filter_upwards [hce] with ω hω
    nlinarith [ha0 ω]
  refine integral_mono_ae ?_ hai h3
  exact (integrable_condExp (m := m) (f := e)).bdd_mul (c := 1)
    (ha.mono hm).aestronglyMeasurable hbd

/-- One node: weight `G · 1_null` (`m`-measurable), e-variable `1_null · e`. -/
lemma node_bound [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    (G : Ω → ℝ) (hGm : StronglyMeasurable[m] G) (hG0 : ∀ ω, 0 ≤ G ω) (hG1 : ∀ ω, G ω ≤ 1)
    (nl : Ω → Bool) (hnm : StronglyMeasurable[m] (fun ω => if nl ω = true then (1 : ℝ) else 0))
    (e : Ω → ℝ) (he0 : ∀ ω, 0 ≤ e ω) (he : Integrable e μ)
    (hce : ∀ᵐ ω ∂μ, nl ω = true → (μ[e | m]) ω ≤ 1) :
    Integrable (fun ω => (G ω * (if nl ω = true then (1 : ℝ) else 0)) *
        ((if nl ω = true then (1 : ℝ) else 0) * e ω)) μ ∧
      ∫ ω, (G ω * (if nl ω = true then (1 : ℝ) else 0)) *
        ((if nl ω = true then (1 : ℝ) else 0) * e ω) ∂μ ≤ ∫ ω, G ω ∂μ := by
  set ind : Ω → ℝ := fun ω => if nl ω = true then (1 : ℝ) else 0 with hind
  have hind0 : ∀ ω, 0 ≤ ind ω := fun ω => by simp only [hind]; split_ifs <;> norm_num
  have hind1 : ∀ ω, ind ω ≤ 1 := fun ω => by simp only [hind]; split_ifs <;> norm_num
  have ha_m : StronglyMeasurable[m] (fun ω => G ω * ind ω) := hGm.mul hnm
  have ha0 : ∀ ω, 0 ≤ G ω * ind ω := fun ω => mul_nonneg (hG0 ω) (hind0 ω)
  have ha1 : ∀ ω, G ω * ind ω ≤ 1 := fun ω =>
    (mul_le_mul (hG1 ω) (hind1 ω) (hind0 ω) zero_le_one).trans (by norm_num)
  have hbd1 : ∀ᵐ ω ∂μ, ‖ind ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hind0 ω)]; exact hind1 ω
  have he'_int : Integrable (fun ω => ind ω * e ω) μ :=
    he.bdd_mul (c := 1) ((hnm.mono hm)).aestronglyMeasurable hbd1
  have hce' : μ[fun ω => ind ω * e ω | m] ≤ᵐ[μ] fun _ => 1 := by
    have : SigmaFinite (μ.trim hm) := inferInstance
    have hmul : μ[fun ω => ind ω * e ω | m] =ᵐ[μ] fun ω => ind ω * (μ[e | m]) ω :=
      condExp_mul_of_stronglyMeasurable_left hnm he'_int he
    filter_upwards [hmul, hce] with ω hω1 hω2
    rw [hω1]
    by_cases hnull : nl ω = true
    · simp only [hind, hnull, ↓reduceIte, one_mul]; exact hω2 hnull
    · simp [hind, hnull]
  refine ⟨?_, ?_⟩
  · exact he'_int.bdd_mul (c := 1) (ha_m.mono hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ha0 ω)]; exact ha1 ω)
  · have hstep := integral_pred_mul_le hm (fun ω => G ω * ind ω) (fun ω => ind ω * e ω)
      ha_m ha0 ha1 he'_int hce'
    have hG_int : Integrable G μ :=
      Integrable.of_bound ((hGm.mono hm).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hG0 ω)]; exact hG1 ω)
    have ha_int : Integrable (fun ω => G ω * ind ω) μ :=
      Integrable.of_bound ((ha_m.mono hm).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (ha0 ω)]; exact ha1 ω)
    exact hstep.trans (integral_mono ha_int hG_int fun ω => by
      calc G ω * ind ω ≤ G ω * 1 := mul_le_mul_of_nonneg_left (hind1 ω) (hG0 ω)
        _ = G ω := mul_one _)

/-- **Theorem 2 and Theorem D, general form (lower-integral form, no measurability of the run
needed).** Let `(Ω, μ)` be a probability space, `H j ≤ m0` the history σ-algebras. Let `G j ≥ 0` be
`H j`-measurable with `∑_{j<P} G_j(ω) ≤ 1` for every `ω`, `h ≥ 0` with
`∑_{|u|<K} h(u) ≤ 1`, and let the level factors satisfy `φ_j(u, T)(ω) ≤ G_j(ω) h(u)` for all
`j < P`, `|u| < K`, all `T`, `ω`. Let the nullness flags be `H j`-measurable, the e-variables
nonnegative and integrable with `μ[e_{j,u} | H j] ≤ 1` a.e. on the nodes flagged null. The
activity rule `act` is arbitrary: any function of `(j, u, ω)`, in particular it may use the whole
sample `ω`, including the current panel. Then
`E[V / max(R, 1)] ≤ α`, where `R` and `V` are computed by the run `tot`. -/
theorem fdr_panels_lintegral [IsProbabilityMeasure μ] (S : Strategy Ω) {α : ℝ} (hα : 0 ≤ α)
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
    ∫⁻ ω, ENNReal.ofReal (fdp S α K P ω) ∂μ ≤ ENNReal.ofReal α := by
  have hG1 : ∀ j < P, ∀ ω, G j ω ≤ 1 := fun j hj ω =>
    (Finset.single_le_sum (f := fun j => G j ω)
      (fun i hi => hG0 i (Finset.mem_range.mp hi) ω) (Finset.mem_range.mpr hj)).trans (hGsum ω)
  let ind : ℕ → List Bool → Ω → ℝ := fun j u ω => if S.nl j u ω = true then 1 else 0
  let a : ℕ → List Bool → Ω → ℝ := fun j u ω => G j ω * ind j u ω
  let e' : ℕ → List Bool → Ω → ℝ := fun j u ω => ind j u ω * S.ev j u ω
  have hind0 : ∀ j u ω, 0 ≤ ind j u ω := fun j u ω => by
    simp only [ind]; split_ifs <;> norm_num
  have hnode : ∀ j < P, ∀ u, u.length < K →
      Integrable (fun ω => h u * (a j u ω * e' j u ω)) μ ∧
        ∫ ω, h u * (a j u ω * e' j u ω) ∂μ ≤ h u * ∫ ω, G j ω ∂μ := by
    intro j hj u hu
    obtain ⟨hi, hb⟩ := node_bound (hH j) (G j) (hGm j hj) (hG0 j hj) (hG1 j hj) (S.nl j u)
      (hnm j hj u hu) (S.ev j u) (he0 j hj u hu) (he j hj u hu) (hce j hj u hu)
    refine ⟨hi.const_mul (h u), ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (hh0 u)
  set B : Ω → ℝ := fun ω => α * ∑ j ∈ range P, ∑ t ∈ range K, ∑ u ∈ strs t,
    h u * (a j u ω * e' j u ω) with hBdef
  have hBint : Integrable B μ := by
    refine Integrable.const_mul ?_ α
    refine integrable_finsetSum _ fun j hj => integrable_finsetSum _ fun t ht =>
      integrable_finsetSum _ fun u hu => ?_
    exact (hnode j (Finset.mem_range.mp hj) u
      (by rw [mem_strs.mp hu]; exact Finset.mem_range.mp ht)).1
  have hB0 : ∀ ω, 0 ≤ B ω := fun ω => by
    refine mul_nonneg hα (Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun t ht =>
      Finset.sum_nonneg fun u hu => ?_)
    have hjP := Finset.mem_range.mp hj
    have hul : u.length < K := by rw [mem_strs.mp hu]; exact Finset.mem_range.mp ht
    exact mul_nonneg (hh0 u) (mul_nonneg (mul_nonneg (hG0 j hjP ω) (hind0 j u ω))
      (mul_nonneg (hind0 j u ω) (he0 j hjP u hul ω)))
  have hpt : ∀ ω, fdp S α K P ω ≤ B ω := by
    intro ω
    refine (fdp_le S ω hα K P (fun j => G j ω) (fun j hj => hG0 j hj ω) h hh0
      (fun j hj u hu => he0 j hj u hu ω) (fun j hj u hu T => hφ j hj u hu T ω)).trans ?_
    simp only [hBdef]
    refine le_of_eq (congrArg (α * ·) ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [a, e', ind]
    split_ifs <;> ring
  have hGint : ∀ j < P, Integrable (G j) μ := fun j hj =>
    Integrable.of_bound ((hGm j hj).mono (hH j)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 j hj ω)]; exact hG1 j hj ω)
  have hIB : ∫ ω, B ω ∂μ ≤ α := by
    have hint : ∫ ω, B ω ∂μ = α * ∑ j ∈ range P, ∑ t ∈ range K, ∑ u ∈ strs t,
        ∫ ω, h u * (a j u ω * e' j u ω) ∂μ := by
      have hI : ∀ j ∈ range P, ∀ t ∈ range K, ∀ u ∈ strs t,
          Integrable (fun ω => h u * (a j u ω * e' j u ω)) μ := fun j hj t ht u hu =>
        (hnode j (Finset.mem_range.mp hj) u
          (by rw [mem_strs.mp hu]; exact Finset.mem_range.mp ht)).1
      simp only [hBdef]
      rw [integral_const_mul, integral_finsetSum _ fun j hj => integrable_finsetSum _ fun t ht => integrable_finsetSum _ fun u hu => hI j hj t ht u hu]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_finsetSum _ fun t ht => integrable_finsetSum _ fun u hu => hI j hj t ht u hu]
      refine Finset.sum_congr rfl fun t ht => ?_
      exact integral_finsetSum _ fun u hu => hI j hj t ht u hu
    have hle : ∑ j ∈ range P, ∑ t ∈ range K, ∑ u ∈ strs t, ∫ ω, h u * (a j u ω * e' j u ω) ∂μ ≤
        ∑ j ∈ range P, ∑ t ∈ range K, ∑ u ∈ strs t, h u * ∫ ω, G j ω ∂μ := by
      refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t ht =>
        Finset.sum_le_sum fun u hu => ?_
      exact (hnode j (Finset.mem_range.mp hj) u
        (by rw [mem_strs.mp hu]; exact Finset.mem_range.mp ht)).2
    have hfac : ∑ j ∈ range P, ∑ t ∈ range K, ∑ u ∈ strs t, h u * ∫ ω, G j ω ∂μ =
        (∑ t ∈ range K, ∑ u ∈ strs t, h u) * ∑ j ∈ range P, ∫ ω, G j ω ∂μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]
    have hGs : ∑ j ∈ range P, ∫ ω, G j ω ∂μ ≤ 1 := by
      rw [← integral_finsetSum _ fun j hj => hGint j (Finset.mem_range.mp hj)]
      calc ∫ ω, ∑ j ∈ range P, G j ω ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
            integral_mono (integrable_finsetSum _ fun j hj => hGint j (Finset.mem_range.mp hj))
              (integrable_const _) hGsum
        _ = 1 := by simp
    have hGs0 : 0 ≤ ∑ j ∈ range P, ∫ ω, G j ω ∂μ :=
      Finset.sum_nonneg fun j hj => integral_nonneg fun ω => hG0 j (Finset.mem_range.mp hj) ω
    have hH0 : 0 ≤ ∑ t ∈ range K, ∑ u ∈ strs t, h u :=
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun u _ => hh0 u
    rw [hint]
    calc α * ∑ j ∈ range P, ∑ t ∈ range K, ∑ u ∈ strs t, ∫ ω, h u * (a j u ω * e' j u ω) ∂μ
        ≤ α * ((∑ t ∈ range K, ∑ u ∈ strs t, h u) * ∑ j ∈ range P, ∫ ω, G j ω ∂μ) := by
          rw [← hfac]; exact mul_le_mul_of_nonneg_left hle hα
      _ ≤ α * (1 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hhsum hGs hGs0 zero_le_one) hα
      _ = α := by ring
  calc ∫⁻ ω, ENNReal.ofReal (fdp S α K P ω) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (B ω) ∂μ :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (∫ ω, B ω ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hBint (Filter.Eventually.of_forall hB0)).symm
    _ ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal hIB

end Formal.Stats.ELONDReuse.General
