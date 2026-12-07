import Formal.Stats.ELONDReuse.ContinuumBellman

/-!
# The mass-flow problem bounds the FDR of every analyst on every probability space

`fdr_le_contValue`: on an arbitrary probability space `(Ω, μ)` (atomless or not), for every
adaptive analyst with measurable nonnegative e-variables `e_u` that satisfy `∫ e_u ≤ 1` at the null
nodes, the FDR of plain e-LOND with `K` queries is at most `contValue (lvR α γ) K`. On a space that
carries a measurable partition into `N` sets of mass `1/N` (every atomless space does, by
Sierpiński's theorem, which is not formalized here) the grid values of `ELONDReuse.plain_worst_case`
are attained, so the grid values with floor caps are lower bounds of the supremum of the FDR.
-/

namespace Formal.Stats.ELONDReuse.Continuum

open MeasureTheory

/-- Levels of plain e-LOND: the query with `t` earlier queries and `r` commits. -/
noncomputable def lvR (α : ℝ) (γ : ℕ → ℝ) (t r : ℕ) : ℝ := lev α r (γ (t + 1))

lemma measurableSet_commit {Ω : Type*} [MeasurableSpace Ω] {e : Ω → ℝ} (he : Measurable e)
    (a : ℝ) : MeasurableSet {ω | commitB a (e ω) = true} := by
  by_cases ha : 0 < a
  · have : {ω | commitB a (e ω) = true} = {ω | 1 / a ≤ e ω} := by
      ext ω; simp [commitB, ha]
    rw [this]
    exact measurableSet_le measurable_const he
  · have : {ω | commitB a (e ω) = true} = ∅ := by
      ext ω; simp [commitB, ha]
    rw [this]; exact MeasurableSet.empty

/-- Markov: a null node commits on a set of mass at most its level. -/
lemma commit_meas_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) {e : Ω → ℝ} (hm : Measurable e)
    (h1 : ∫⁻ ω, ENNReal.ofReal (e ω) ∂μ ≤ 1) :
    μ.real {ω | commitB a (e ω) = true} ≤ a := by
  set A : Set Ω := {ω | commitB a (e ω) = true} with hA
  have hsub : A ⊆ {ω | ENNReal.ofReal (1 / a) ≤ ENNReal.ofReal (e ω)} := by
    intro ω hω
    have := (commitB_spec hω)
    simp only [Set.mem_ofPred_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ ha]; linarith [this.2]
  have hk := mul_meas_ge_le_lintegral₀ (μ := μ) (hm.ennreal_ofReal.aemeasurable)
    (ENNReal.ofReal (1 / a))
  have h2 : ENNReal.ofReal (1 / a) * μ A ≤ 1 :=
    (by gcongr : ENNReal.ofReal (1 / a) * μ A ≤ ENNReal.ofReal (1 / a) * μ {ω | ENNReal.ofReal (1 / a) ≤ ENNReal.ofReal (e ω)}).trans (hk.trans h1)
  have h3 := ENNReal.toReal_mono (by simp) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
  simp only [ENNReal.toReal_one] at h3
  have : μ.real A = (μ A).toReal := rfl
  rw [this]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ ha] at h3
  linarith

/-- Every analyst on a probability space is dominated by an achievable payoff of the mass-flow
problem, cell by cell. -/
theorem meas_le_ach {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (α : ℝ) (γ : ℕ → ℝ) (hα : 0 ≤ α) (hγ : ∀ s, 0 ≤ γ s) :
    ∀ (m t r v : ℕ), v ≤ r → ∀ (e : List Bool → Ω → ℝ) (nl : List Bool → Bool),
      (∀ u, Measurable (e u)) → (∀ u ω, 0 ≤ e u ω) →
      (∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) →
      ∀ S : Set Ω, MeasurableSet S → ∃ y, Ach (lvR α γ) m t r v (μ.real S) y ∧
        ∫⁻ ω in S, ENNReal.ofReal (pay (r + commits (runFrom (fun _ => true)
            (cmt α γ t r e ω) nl m [] v).1)
          (runFrom (fun _ => true) (cmt α γ t r e ω) nl m [] v).2) ∂μ ≤ ENNReal.ofReal y := by
  intro m
  induction m with
  | zero =>
    intro t r v _ e nl _ _ _ S hS
    refine ⟨μ.real S * pay r v, ?_, ?_⟩
    · simp [Ach]
    · simp only [runFrom, commits_nil, add_zero]
      rw [setLIntegral_const]
      have hfin : μ S ≠ ⊤ := measure_ne_top μ S
      have : μ S = ENNReal.ofReal (μ.real S) := (ENNReal.ofReal_toReal hfin).symm
      rw [this, ← ENNReal.ofReal_mul (pay_nonneg _ _), mul_comm]
  | succ m ih =>
    intro t r v hvr e nl hmeas he hnl S hS
    let Rr : Bool → Ω → List Bool × ℕ := fun bb ω =>
      runFrom (fun _ => true) (cmt α γ (t + 1) (r + if bb then 1 else 0)
        (fun x => e (x ++ [bb])) ω) (fun x => nl (x ++ [bb])) m []
        (v + if (bb && nl []) = true then 1 else 0)
    let Tb : Bool → Ω → ℝ := fun bb ω =>
      pay ((r + if bb then 1 else 0) + commits (Rr bb ω).1) (Rr bb ω).2
    let c0 : Ω → Bool := fun ω => cmt α γ t r e ω []
    have hc0 : ∀ ω, c0 ω = commitB (lev α r (γ (t + 1))) (e [] ω) := by
      intro ω
      simp only [c0, cmt, commits_nil, add_zero, List.length_nil]
    have hterm : ∀ ω, pay (r + commits (runFrom (fun _ => true) (cmt α γ t r e ω) nl
          (m + 1) [] v).1) (runFrom (fun _ => true) (cmt α γ t r e ω) nl (m + 1) [] v).2 =
        Tb (c0 ω) ω := fun ω => pay_run_succ α γ t r e nl ω m v
    have hC : MeasurableSet {ω | c0 ω = true} := by
      have : {ω | c0 ω = true} = {ω | commitB (lev α r (γ (t + 1))) (e [] ω) = true} := by
        ext ω; simp only [Set.mem_ofPred_eq, hc0]
      rw [this]; exact measurableSet_commit (hmeas []) _
    set A := S ∩ {ω | c0 ω = true} with hA
    set B := S ∩ {ω | ¬ c0 ω = true} with hB
    have hAm : MeasurableSet A := hS.inter hC
    have hBm : MeasurableSet B := hS.inter hC.compl
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact h2.2 h1.2
    have hSAB : S = A ∪ B := by
      ext ω
      by_cases h : c0 ω = true <;> simp [hA, hB, h]
    have hv1 : v + (if (true && nl []) = true then 1 else 0) ≤ r + if true then 1 else 0 := by
      by_cases h : nl [] = true <;> simp [h] <;> omega
    have hv0 : v + (if (false && nl []) = true then 1 else 0) ≤ r + if false then 1 else 0 := by
      by_cases h : nl [] = true <;> simp [h] <;> omega
    obtain ⟨y1, hy1, hi1⟩ := ih (t + 1) (r + if true then 1 else 0)
      (v + if (true && nl []) = true then 1 else 0) hv1
      (fun x => e (x ++ [true]))
      (fun x => nl (x ++ [true])) (fun u => hmeas _) (fun u ω => he _ _) (fun u hu => hnl _ hu) A hAm
    obtain ⟨y0, hy0, hi0⟩ := ih (t + 1) (r + if false then 1 else 0)
      (v + if (false && nl []) = true then 1 else 0) hv0
      (fun x => e (x ++ [false]))
      (fun x => nl (x ++ [false])) (fun u => hmeas _) (fun u ω => he _ _) (fun u hu => hnl _ hu) B hBm
    have hmA : μ.real S = μ.real A + μ.real B := by
      conv_lhs => rw [hSAB]
      exact measureReal_union hdisj hBm
    have hAle : μ.real A ≤ μ.real S := measureReal_mono (by rw [hSAB]; exact Set.subset_union_left)
    have hBS : μ.real S - μ.real A = μ.real B := by linarith
    have hA0 : 0 ≤ μ.real A := measureReal_nonneg
    have hint : ∫⁻ ω in S, ENNReal.ofReal (pay (r + commits (runFrom (fun _ => true)
            (cmt α γ t r e ω) nl (m + 1) [] v).1)
          (runFrom (fun _ => true) (cmt α γ t r e ω) nl (m + 1) [] v).2) ∂μ =
        ∫⁻ ω in A, ENNReal.ofReal (Tb true ω) ∂μ + ∫⁻ ω in B, ENNReal.ofReal (Tb false ω) ∂μ := by
      simp_rw [hterm]
      conv_lhs => rw [hSAB]
      rw [lintegral_union hBm hdisj]
      congr 1
      · refine setLIntegral_congr_fun hAm (fun ω hω => ?_)
        have h : c0 ω = true := hω.2
        simp only [h]
      · refine setLIntegral_congr_fun hBm (fun ω hω => ?_)
        have h : c0 ω = false := by simpa using hω.2
        simp only [h]
    have hnn1 := (ach_bounds _ _ _ _ _ _ _ hv1 hA0 hy1).1
    have hnn0 := (ach_bounds _ _ _ _ _ _ _ hv0 measureReal_nonneg hy0).1
    have hint2 : ∫⁻ ω in S, ENNReal.ofReal (pay (r + commits (runFrom (fun _ => true)
            (cmt α γ t r e ω) nl (m + 1) [] v).1)
          (runFrom (fun _ => true) (cmt α γ t r e ω) nl (m + 1) [] v).2) ∂μ ≤
        ENNReal.ofReal (y1 + y0) := by
      rw [hint, ENNReal.ofReal_add hnn1 hnn0]
      exact add_le_add hi1 hi0
    have hlev : 0 ≤ lev α r (γ (t + 1)) := le_min zero_le_one (by have := hγ (t + 1); positivity)
    refine ⟨y1 + y0, ?_, hint2⟩
    by_cases hn : nl [] = true
    · have hcap : μ.real A ≤ lvR α γ t r := by
        by_cases hp : 0 < lev α r (γ (t + 1))
        · refine (measureReal_mono ?_).trans (commit_meas_le μ hp (hmeas []) (hnl [] hn))
          intro ω hω
          have := hω.2
          simpa [hc0] using this
        · have hE : A = ∅ := by
            refine Set.eq_empty_of_forall_notMem fun ω hω => hp ?_
            have h2 : c0 ω = true := hω.2
            rw [hc0] at h2
            exact (commitB_spec h2).1
          rw [hE]
          simpa [lvR] using hlev
      refine ⟨μ.real A, y1, y0, hA0, hAle, Or.inl ⟨hcap, ?_⟩, ?_, rfl⟩
      · simpa [hn] using hy1
      · rw [hBS]; simpa using hy0
    · refine ⟨μ.real A, y1, y0, hA0, hAle, Or.inr ?_, ?_, rfl⟩
      · simpa [hn] using hy1
      · rw [hBS]; simpa using hy0

/-- **The continuum value bounds the FDR of every analyst on every probability space.** -/
theorem fdr_le_contValue {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (α : ℝ) (γ : ℕ → ℝ) (hα : 0 ≤ α) (hγ : ∀ s, 0 ≤ γ s) (K : ℕ)
    (e : List Bool → Ω → ℝ) (nl : List Bool → Bool) (hmeas : ∀ u, Measurable (e u))
    (he : ∀ u ω, 0 ≤ e u ω) (hnl : ∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (panelFdp α (fun u => γ (u.length + 1)) K (fun _ => true) nl e ω) ∂μ ≤
      ENNReal.ofReal (contValue (lvR α γ) K) := by
  obtain ⟨y, hy, hi⟩ := meas_le_ach μ α γ hα hγ K 0 0 0 le_rfl e nl hmeas he hnl Set.univ
    MeasurableSet.univ
  have hy1 : Ach (lvR α γ) K 0 0 0 1 y := by simpa using hy
  have h1 : ∀ ω, panelFdp α (fun u => γ (u.length + 1)) K (fun _ => true) nl e ω =
      pay (0 + commits (runFrom (fun _ => true) (cmt α γ 0 0 e ω) nl K [] 0).1)
        (runFrom (fun _ => true) (cmt α γ 0 0 e ω) nl K [] 0).2 :=
    fun ω => panelFdp_eq_pay α γ K nl e ω
  simp_rw [h1]
  rw [Measure.restrict_univ] at hi
  exact hi.trans (ENNReal.ofReal_le_ofReal (le_contValue _ hy1))

end Formal.Stats.ELONDReuse.Continuum
