import Formal.Stats.TransformerPebbling.CensusRows

/-!
# Result 5, completeness of the census (see `CensusGlue` for the definitions)

`census_complete`: every realization of a term with at most nine leaves is isomorphic (terminal preserving)
to a census graph that has at most as many edges as the term has leaves. The proof is an induction on terms
using `glue_unique`, `glue_congr` and the finite closure table `rows_cover` (kernel evaluated, `CensusRows`).
-/

set_option Elab.async false

namespace Formal.Stats.TransformerPebbling.Complete

open Census CensusData CensusGlueData

theorem closure {A B : Rec} (hA : A ∈ census) (hB : B ∈ census)
    (hle : ecount A + ecount B ≤ 9) (sr : Bool) :
    ∃ C ∈ census, ecount C ≤ ecount A + ecount B ∧ ∃ fl gl, GlueChk sr (tgOf A) (tgOf B) (tgOf C) fl gl := by
  obtain ⟨a, ha, hAa⟩ := mem_census hA
  obtain ⟨b, hb, hBb⟩ := mem_census hB
  have eA := bkt_ecount a ha A hAa
  have eB := bkt_ecount b hb B hBb
  have ha8 : 1 ≤ a + 1 ∧ a + 1 ≤ 8 := by omega
  have hBm : B ∈ bsFor (a + 1) :=
    List.mem_flatMap.2 ⟨b, List.mem_range.2 (by omega), hBb⟩
  obtain ⟨w1, w2, h1, h2⟩ := rows_cover (a + 1) ha8.1 ha8.2 A hAa B hBm
  cases sr
  · obtain ⟨C, hC, hc, hg⟩ := witOK_sound h2
    exact ⟨C, hC, hc, _, _, hg⟩
  · obtain ⟨C, hC, hc, hg⟩ := witOK_sound h1
    exact ⟨C, hC, hc, _, _, hg⟩

/-! ## Completeness -/

/-- **Completeness of the census.** Every labelled two-terminal series-parallel graph given by a term with
at most nine edges is isomorphic, with terminals preserved, to a census graph with at most as many edges. -/
theorem census_complete : ∀ t : Term, t.leaves ≤ 9 → ∀ G, Realizes t G →
    ∃ r ∈ census, Iso (tgOf r) G ∧ ecount r ≤ t.leaves := by
  intro t
  induction t with
  | e =>
    intro _ G hG
    cases hG with
    | edge _ h1 h2 h3 h4 h5 =>
      obtain ⟨r, hr, hn, he⟩ := base_rep
      refine ⟨r, hr, ?_, by simp [ecount, he, Term.leaves]⟩
      refine ⟨fun x => if x = 0 then G.s else G.t, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x _; dsimp only; split_ifs <;> omega
      · intro x hx y hy e
        simp only [tgOf, hn] at hx hy
        dsimp only at e
        split_ifs at e <;> first | omega | exact absurd e h3 | exact absurd e.symm h3
      · intro z hz
        by_cases hzs : z = G.s
        · exact ⟨0, by simp [tgOf, hn], by simp [hzs]⟩
        · exact ⟨1, by simp [tgOf, hn], by simp; omega⟩
      · simp [tgOf]
      · simp [tgOf, hn]
      · intro u hu v hv
        simp only [tgOf, he, hn] at hu hv ⊢
        rw [h5]
        interval_cases u <;> interval_cases v <;> simp [h4, Ne.symm h4]
  | c sr a b iha ihb =>
    intro hl G hG
    cases hG with
    | comp hA hB hg =>
      rename_i A B f g
      simp only [Term.leaves] at hl
      have la := a.leaves_pos
      have lb := b.leaves_pos
      obtain ⟨rA, hrA, isoA, eA⟩ := iha (by omega) A hA
      obtain ⟨rB, hrB, isoB, eB⟩ := ihb (by omega) B hB
      obtain ⟨C, hC, hce, fl, gl, hchk⟩ := closure hrA hrB (by omega) sr
      obtain ⟨f0, g0, hg0⟩ := glue_congr (tgOf_wf hrA) (tgOf_wf hrB) hA.wf hB.wf isoA isoB hg
      refine ⟨C, hC, glue_unique (tgOf_wf hrA) (tgOf_wf hrB) hchk.toGlue hg0, ?_⟩
      simp only [Term.leaves]; omega

end Formal.Stats.TransformerPebbling.Complete
