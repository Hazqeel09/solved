import Formal.Stats.TransformerPebbling.OneShot

/-!
# Result 2: one-shot decomposition at a cut vertex (facts about live and freed sets)
-/

namespace Formal.Stats.TransformerPebbling

open Dag

variable {V : Type*} [DecidableEq V]

namespace Dag

open scoped Classical

section cut

variable {G : Dag V} {m : V}

theorem cut_V1V2 (hW : Wf G) {x : V} (h1 : x ∈ (G1 G m).verts) (h2 : x ∈ (G2 G m).verts) :
    x = m := by
  obtain ⟨hx, h1 | h1⟩ := h1
  · exact h1
  · obtain ⟨_, h2 | h2⟩ := h2
    · exact h2
    · exact (hW.no_cycle hx (h1.trans h2)).elim

theorem cut_succ1 (hc : IsCut G m) {u z : V} (hu : u ∈ (G1 G m).verts) (hum : u ≠ m)
    (hz : z ∈ G.verts) (huz : u ∈ G.pred z) : z ∈ (G1 G m).verts := by
  obtain ⟨hu', h | h⟩ := hu
  · exact absurd h hum
  · rcases hc.cover z hz with h' | h' | h'
    · exact ⟨hz, Or.inl h'⟩
    · exact ⟨hz, Or.inr h'⟩
    · exact (hc.nocross u z h h' huz).elim

theorem cut_succ2 (hW : Wf G) {u z : V} (hu : u ∈ (G2 G m).verts)
    (hz : z ∈ G.verts) (huz : u ∈ G.pred z) :
    z ∈ (G2 G m).verts ∧ z ≠ m ∧ z ∉ (G1 G m).verts := by
  have hmz : Relation.TransGen G.R m z := by
    obtain ⟨hu', h | h⟩ := hu
    · subst h; exact Relation.TransGen.single huz
    · exact Relation.TransGen.tail h huz
  have hzm : z ≠ m := by
    rintro rfl; exact hW.no_cycle hz hmz
  refine ⟨⟨hz, Or.inr hmz⟩, hzm, fun h1 => hzm (cut_V1V2 hW h1 ⟨hz, Or.inr hmz⟩)⟩

theorem cut_sink_V1 (hW : Wf G) (hc : IsCut G m) (hs : G.sink ∈ G.verts)
    (hms : Relation.TransGen G.R m G.sink) : G.sink ∉ (G1 G m).verts := fun h =>
  hc.m_ne.symm (cut_V1V2 hW h ⟨hs, Or.inr hms⟩)

theorem pred_ne_m (hW : Wf G) (hc : IsCut G m) {v u : V} (hv : v ∈ (G1 G m).verts)
    (hu : u ∈ G.pred v) : u ≠ m := by
  intro h
  rw [h] at hu
  obtain ⟨hv', h' | h'⟩ := hv
  · rw [h'] at hu; exact hW.no_cycle hc.m_mem (Relation.TransGen.single hu)
  · exact hW.no_cycle hc.m_mem (Relation.TransGen.head hu h')
theorem pred_G1 (hW : Wf G) {v u : V} (hv : v ∈ (G1 G m).verts) (hu : u ∈ G.pred v) :
    u ∈ (G1 G m).verts := (restr1 (m := m) hW).pred_mem v hv u hu

theorem pred_G2 (hW : Wf G) (hc : IsCut G m) {v u : V} (hv : v ∈ (G2 G m).verts) (hvm : v ≠ m)
    (hu : u ∈ G.pred v) : u ∈ (G2 G m).verts := by
  have : u ∈ (G2 G m).pred v := by
    show u ∈ (if v = m then ∅ else G.pred v)
    rw [if_neg hvm]; exact hu
  exact (restr2 hW hc).pred_mem v hv u this

theorem G2_pred_ne (v : V) (hvm : v ≠ m) : (G2 G m).pred v = G.pred v := if_neg hvm

theorem G2_pred_m : (G2 G m).pred m = ∅ := if_pos rfl

/-- Live sets agree below the cut. -/
theorem live_below (hW : Wf G) (hc : IsCut G m) (hs : G.sink ∈ G.verts)
    (hms : Relation.TransGen G.R m G.sink) {D : Finset V}
    (hD : ∀ x ∈ D, x ∈ (G1 G m).verts ∧ x ≠ m) : liveSet G D = liveSet (G1 G m) D := by
  ext x
  simp only [liveSet, Finset.mem_filter]
  constructor
  · rintro ⟨hxD, h | ⟨z, hz, hxz, hzD⟩⟩
    · exact absurd (h ▸ (hD x hxD).1) (cut_sink_V1 hW hc hs hms)
    · exact ⟨hxD, Or.inr ⟨z, cut_succ1 hc (hD x hxD).1 (hD x hxD).2 hz hxz, hxz, hzD⟩⟩
  · rintro ⟨hxD, h | ⟨z, hz, hxz, hzD⟩⟩
    · exact absurd h (hD x hxD).2
    · exact ⟨hxD, Or.inr ⟨z, hz.1, hxz, hzD⟩⟩

theorem freed_below (hW : Wf G) (hc : IsCut G m) (hs : G.sink ∈ G.verts)
    (hms : Relation.TransGen G.R m G.sink) {D : Finset V}
    {v : V} (hv : v ∈ (G1 G m).verts) : freedSet G D v = freedSet (G1 G m) D v := by
  ext u
  simp only [freedSet, Finset.mem_filter]
  constructor
  · rintro ⟨hu, hne, hall⟩
    have hu1 := pred_G1 hW hv hu
    refine ⟨hu, pred_ne_m hW hc hv hu, fun z hz hxz => hall z hz.1 hxz⟩
  · rintro ⟨hu, hne, hall⟩
    have hu1 := pred_G1 hW hv hu
    exact ⟨hu, fun h => cut_sink_V1 hW hc hs hms (h ▸ hu1), fun z hz hxz =>
      hall z (cut_succ1 hc hu1 hne hz hxz) hxz⟩

theorem live_above (hW : Wf G) (hc : IsCut G m) (hs : G.sink ∈ G.verts)
    (hms : Relation.TransGen G.R m G.sink) {D D2 : Finset V}
    (hD : ∀ x, x ∈ D ↔ (x ∈ (G1 G m).verts ∨ x ∈ D2))
    (hD2 : ∀ x ∈ D2, x ∈ (G2 G m).verts ∧ x ≠ m) :
    liveSet G D = liveSet (G2 G m) (insert m D2) := by
  have hmV1 : m ∈ (G1 G m).verts := ⟨hc.m_mem, Or.inl rfl⟩
  have hmV2 : m ∈ (G2 G m).verts := ⟨hc.m_mem, Or.inl rfl⟩
  have hsinkne : (G2 G m).sink = G.sink := rfl
  ext x
  simp only [liveSet, Finset.mem_filter, Finset.mem_insert]
  by_cases hx1 : x ∈ (G1 G m).verts
  · by_cases hxm : x = m
    · rw [hxm]
      simp only [(hD m).mpr (Or.inl hmV1), true_or, true_and]
      constructor
      · rintro (h | ⟨z, hz, hxz, hzD⟩)
        · exact absurd h hc.m_ne
        · obtain ⟨hz2, hzm, hz1⟩ := cut_succ2 hW hmV2 hz hxz
          refine Or.inr ⟨z, hz2, by rw [G2_pred_ne z hzm]; exact hxz, ?_⟩
          rintro (h | h)
          · exact hzm h
          · exact hzD ((hD z).mpr (Or.inr h))
      · rintro (h | ⟨z, hz, hxz, hzD⟩)
        · exact absurd h hc.m_ne
        · have hzm : z ≠ m := by
            rintro rfl; rw [G2_pred_m] at hxz; simp at hxz
          rw [G2_pred_ne z hzm] at hxz
          refine Or.inr ⟨z, hz.1, hxz, fun h => ?_⟩
          rcases (hD z).mp h with h1 | h1
          · exact hzm (cut_V1V2 hW h1 hz)
          · exact hzD (Or.inr h1)
    · have hxD : x ∈ D := (hD x).mpr (Or.inl hx1)
      have hxD2 : x ∉ D2 := fun h => hxm (cut_V1V2 hW hx1 (hD2 x h).1)
      simp only [hxD, hxm, hxD2, false_or, true_and, false_and, iff_false]
      rintro (h | ⟨z, hz, hxz, hzD⟩)
      · exact cut_sink_V1 hW hc hs hms (h ▸ hx1)
      · exact hzD ((hD z).mpr (Or.inl (cut_succ1 hc hx1 hxm hz hxz)))
  · by_cases hxD2 : x ∈ D2
    · obtain ⟨hx2, hxm⟩ := hD2 x hxD2
      have hxD : x ∈ D := (hD x).mpr (Or.inr hxD2)
      simp only [hxD, hxD2, or_true, true_and]
      constructor
      · rintro (h | ⟨z, hz, hxz, hzD⟩)
        · exact Or.inl h
        · obtain ⟨hz2, hzm, hz1⟩ := cut_succ2 hW hx2 hz hxz
          refine Or.inr ⟨z, hz2, by rw [G2_pred_ne z hzm]; exact hxz, ?_⟩
          rintro (h | h)
          · exact hzm h
          · exact hzD ((hD z).mpr (Or.inr h))
      · rintro (h | ⟨z, hz, hxz, hzD⟩)
        · exact Or.inl h
        · have hzm : z ≠ m := by
            rintro rfl; rw [G2_pred_m] at hxz; simp at hxz
          rw [G2_pred_ne z hzm] at hxz
          refine Or.inr ⟨z, hz.1, hxz, fun h => ?_⟩
          rcases (hD z).mp h with h1 | h1
          · exact hzm (cut_V1V2 hW h1 hz)
          · exact hzD (Or.inr h1)
    · have : x ∉ D := fun h => by rcases (hD x).mp h with h1 | h1 <;> contradiction
      have hxm : x ≠ m := fun h => hx1 (h ▸ hmV1)
      simp [this, hxm, hxD2]

theorem freed_above (hW : Wf G) (hc : IsCut G m) {D D2 : Finset V}
    (hD : ∀ x, x ∈ D ↔ (x ∈ (G1 G m).verts ∨ x ∈ D2))
    {v : V} (hv : v ∈ (G2 G m).verts) (hvm : v ≠ m) :
    freedSet G D v = freedSet (G2 G m) (insert m D2) v := by
  ext u
  simp only [freedSet, Finset.mem_filter, G2_pred_ne v hvm]
  constructor
  · rintro ⟨hu, hne, hall⟩
    refine ⟨hu, hne, fun z hz hxz => ?_⟩
    have hzm : z ≠ m := by
      rintro rfl; rw [G2_pred_m] at hxz; simp at hxz
    rw [G2_pred_ne z hzm] at hxz
    have := hall z hz.1 hxz
    simp only [Finset.mem_insert] at this ⊢
    rcases this with h | h
    · exact Or.inl h
    · rcases (hD z).mp h with h1 | h1
      · exact absurd (cut_V1V2 hW h1 hz) hzm
      · exact Or.inr (Or.inr h1)
  · rintro ⟨hu, hne, hall⟩
    have hu2 := pred_G2 hW hc hv hvm hu
    refine ⟨hu, hne, fun z hz hxz => ?_⟩
    obtain ⟨hz2, hzm, hz1⟩ := cut_succ2 hW hu2 hz hxz
    have := hall z hz2 (by rw [G2_pred_ne z hzm]; exact hxz)
    simp only [Finset.mem_insert] at this ⊢
    rcases this with h | h | h
    · exact Or.inl h
    · exact absurd h hzm
    · exact Or.inr ((hD z).mpr (Or.inr h))

end cut

end Dag

end Formal.Stats.TransformerPebbling
