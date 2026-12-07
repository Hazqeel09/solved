import Mathlib
import Formal.Stats.ELONDReuse.GeneralThms

/-!
# Which dependence on the current panel's sample is valid, and a counterexample

Result of the analysis, proved in `GeneralMain.lean` / `GeneralThms.lean` and in this file.

* **Valid.** The *activity* rule `act j u ω` and the *level factor* `φ j u T ω` of the query at
  node `u` may be arbitrary functions of the whole sample point `ω`, including the sample of the
  current panel and the e-value `e_{j,u}(ω)` itself (so the analyst may, after looking at the
  sample, decline to commit or to query at a node). The theorems are stated for every
  `Strategy` and the hypotheses on `act` are empty; the reason is that the pointwise bound
  `fdp_le` sums over all nodes of the tree and a commit is at most the event `e ≥ 1/level`.
  Only `φ ≤ G h` is used, with `G_j` measurable with respect to the history before panel `j`.
* **Not valid.** The *e-variable* of the node (the candidate that is tested) may depend on the
  transcript and on the history, but not on the current sample beyond the bits. If the analyst
  looks at the sample and then selects one of two individually valid candidates, the e-variable
  of the node is the selected one and it is no longer valid, and the FDR guarantee fails.
  `peeking_selection_fails` is such an example on four equally likely outcomes: two candidates
  with `E[c_i] = 1`, the analyst picks `c₁` at the outcome `0` and `c₂` otherwise, one query,
  `α = 1/4`, level factor `1`: the FDR is `1/2 = 2α > α`. The hypothesis of the theorems that
  fails is `E[e] ≤ 1` for the selected e-variable (`E = 2`). The same holds for the null flag: it
  must be a function of the history (otherwise one may flag as null exactly the nodes where the
  data are unlucky).

This is relevant for `Arah.GateReuse`: its `active j u ω` may be sample dependent (valid by the
above), its `e j u` and `isNull j u` must not be chosen by looking at the current panel's sample.
-/

open MeasureTheory Finset

namespace Formal.Stats.ELONDReuse.General

namespace Counter

/-- The uniform probability measure on four outcomes. -/
noncomputable def μ4 : Measure (Fin 4) := (PMF.uniformOfFintype (Fin 4)).toMeasure

instance : IsProbabilityMeasure μ4 := by unfold μ4; infer_instance

lemma integral_μ4 (f : Fin 4 → ℝ) : ∫ x, f x ∂μ4 = (1 / 4) * ∑ x, f x := by
  rw [integral_fintype Integrable.of_finite]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [μ4, Measure.real, PMF.toMeasure_apply_singleton, PMF.uniformOfFintype_apply]

/-- Candidate `i`: an e-variable that is `4` exactly at the outcome `i`. -/
def cand (i : Fin 4) (x : Fin 4) : ℝ := if x = i then 4 else 0

/-- Index of the candidate the analyst selects after looking at the sample. -/
def pick (x : Fin 4) : Fin 4 := if x = 0 then 0 else 1

/-- The e-variable of the node when the candidate is selected by looking at the sample. -/
def selected (x : Fin 4) : ℝ := cand (pick x) x

/-- One panel, one query, selected candidate, level factor `1`, all nodes null. -/
def S1 : Strategy (Fin 4) where
  ev := fun _ _ x => selected x
  nl := fun _ _ _ => true
  act := fun _ _ _ => true
  φ := fun _ _ _ _ => 1

theorem cand_valid (i : Fin 4) : (∀ x, 0 ≤ cand i x) ∧ ∫ x, cand i x ∂μ4 = 1 := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold cand; split_ifs <;> norm_num
  · rw [integral_μ4]
    fin_cases i <;> simp [cand, Fin.sum_univ_four] <;> norm_num

theorem selected_not_valid : ∫ x, selected x ∂μ4 = 2 := by
  rw [integral_μ4]
  simp [selected, pick, cand, Fin.sum_univ_four]
  norm_num

theorem fdp_S1 (x : Fin 4) :
    fdp S1 (1 / 4 : ℝ) 1 1 x = if x = 0 ∨ x = 1 then 1 else 0 := by
  have hc : commitB (lev (4⁻¹ : ℝ) 0 1) (selected x) = decide (x = 0 ∨ x = 1) := by
    unfold commitB lev
    norm_num
    fin_cases x <;> simp [selected, pick, cand]
  have hstate : panelState S1 (1 / 4 : ℝ) 0 0 0 x 1 =
      ⟨[decide (x = 0 ∨ x = 1)], 1, if (x = 0 ∨ x = 1) then 1 else 0⟩ := by
    rw [panelState_succ, panelState_zero]
    simp only [stepP, bitAt, S1, commits, one_div]
    by_cases h : x = 0 ∨ x = 1 <;> simp [hc, h]
  unfold fdp
  show (((tot S1 (1 / 4 : ℝ) 1 x 1).V : ℝ)) / max (((tot S1 (1 / 4 : ℝ) 1 x 1).R : ℝ)) 1 = _
  simp only [tot, hstate]
  by_cases h : x = 0 ∨ x = 1 <;> simp [h, commits]

/-- **Counterexample.** Selecting the candidate by looking at the current sample (beyond the
transcript bits) breaks the FDR guarantee of Theorem 1: with `α = 1/4`, `K = 1`, `g = 1` at the
root, two valid candidates (`E[c_i] = 1`), the run with the selected candidate has
`FDR = 1/2 > α ∑ g = 1/4`. -/
theorem peeking_selection_fails :
    (∀ i, (∀ x, 0 ≤ cand i x) ∧ ∫ x, cand i x ∂μ4 = 1) ∧
      ∫ x, selected x ∂μ4 = 2 ∧
      ∫ x, fdp S1 (1 / 4 : ℝ) 1 1 x ∂μ4 = 1 / 2 ∧
      (1 / 4 : ℝ) * (∑ t ∈ range 1, ∑ u ∈ strs t, (1 : ℝ)) = 1 / 4 ∧
      (1 / 4 : ℝ) < 1 / 2 := by
  refine ⟨cand_valid, selected_not_valid, ?_, ?_, by norm_num⟩
  · rw [integral_μ4]
    simp only [fdp_S1, Fin.sum_univ_four]
    simp
    norm_num
  · simp [strs]

end Counter

end Formal.Stats.ELONDReuse.General
