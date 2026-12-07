import Formal.Stats.TransformerPebbling.CensusDers

/-!
# Result 5, realizability of the census

The converse of `census_complete`: every listed graph is a realization of a series-parallel term whose number
of leaves equals the number of edges of the graph (so at most nine). The terms are given by one derivation
per graph (`CensusGlueData.dr…`, checked piece by piece in `CensusDers`): the graph is the series or parallel glueing of two earlier, smaller
graphs of the list, checked in the kernel with the same `GlueChk` as the completeness table.
-/

set_option Elab.async false

namespace Formal.Stats.TransformerPebbling.Complete

open Census CensusData CensusGlueData

/-- **Realizability of the census.** Every listed graph is a realization of a term with exactly as many
leaves as the graph has edges (at most nine). -/
theorem census_realizable : ∀ C ∈ census, ∃ t : Term, t.leaves = ecount C ∧ Realizes t (tgOf C) := by
  have key : ∀ k, ∀ C ∈ census, ecount C = k → ∃ t : Term, t.leaves = ecount C ∧ Realizes t (tgOf C) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro C hC hk
      obtain ⟨d, hd⟩ := ders_cover C hC
      rcases derOK_sound hd with ⟨hn, he⟩ | ⟨A, hA, B, hB, hsum, hchk⟩
      · refine ⟨Term.e, by simp [Term.leaves, ecount, he], ?_⟩
        refine Realizes.edge _ ?_ ?_ ?_ ?_ ?_
        · exact hn
        · show 0 < 2; omega
        · show C.n - 1 < 2; omega
        · show 0 ≠ C.n - 1; omega
        · show C.edges = [(0, C.n - 1)]
          rw [he, hn]
      · have pa := ecount_pos hA
        have pb := ecount_pos hB
        obtain ⟨tA, hlA, rA⟩ := ih (ecount A) (by omega) A hA rfl
        obtain ⟨tB, hlB, rB⟩ := ih (ecount B) (by omega) B hB rfl
        exact ⟨Term.c d.sr tA tB, by simp only [Term.leaves]; omega, Realizes.comp rA rB hchk.toGlue⟩
  exact fun C hC => key _ C hC rfl

end Formal.Stats.TransformerPebbling.Complete
