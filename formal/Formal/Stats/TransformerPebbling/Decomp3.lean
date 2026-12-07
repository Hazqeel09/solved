import Formal.Stats.TransformerPebbling.Decomp2

namespace Formal.Stats.TransformerPebbling

open Dag

variable {V : Type*} [DecidableEq V]

namespace Dag

open scoped Classical

section main

variable {G : Dag V} {m : V}

/-- Facts about the part of an order before `m`. -/
theorem pre_facts (hW : Wf G) {sl : Bool} {w : V → ℕ} {k : ℕ} {X : Dag V}
    (hX : X.pred = G.pred) {pre post : List V}
    (okpre : OrderOK X sl w k ∅ pre) (okrest : OrderOK X sl w k pre.toFinset (m :: post)) :
    (∀ x ∈ pre.toFinset, G.pred x ⊆ pre.toFinset) ∧ m ∉ pre.toFinset ∧
      G.pred m ⊆ pre.toFinset ∧ (∀ u, Relation.TransGen G.R u m → u ∈ pre.toFinset) := by
  have hPC : ∀ x ∈ pre.toFinset, G.pred x ⊆ pre.toFinset := by
    have := OrderOK.closed pre ∅ okpre (by simp)
    intro x hx
    have := this x (by simpa using hx)
    simpa [hX] using this
  obtain ⟨_, hmn, hmp, _, _⟩ := okrest
  rw [hX] at hmp
  refine ⟨hPC, hmn, hmp, ?_⟩
  intro u hu
  induction hu with
  | single h => exact hmp h
  | tail h1 h2 ih => exact anc_closed hPC h1 (hmp h2)

theorem oneshot_decomp_mp (hG : SingleSink G) (hc : IsCut G m) {sl : Bool} {w : V → ℕ} {k : ℕ}
    (h : OneShotFeasible G sl w k) :
    OneShotFeasible (G1 G m) sl w k ∧ OneShotFeasiblePin (G2 G m) sl w m k := by
  have hW := hG.toWf
  have hs := hG.sink_mem
  have hms : Relation.TransGen G.R m G.sink := (hG.anc m hc.m_mem).resolve_left hc.m_ne
  obtain ⟨σ, hcov, hok⟩ := h
  have hmσ : m ∈ σ := (hcov m).mpr hc.m_mem
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmσ
  rw [OrderOK_append] at hok
  obtain ⟨okpre, okrest⟩ := hok
  simp only [Finset.empty_union] at okrest
  obtain ⟨hPC, hmn, hmp, hanc⟩ := pre_facts hW (X := G) rfl okpre okrest
  obtain ⟨hmv, -, -, hmc, hrest2⟩ := okrest
  have hpre : ∀ x ∈ pre, x ∈ (G1 G m).verts ∧ x ≠ m := by
    intro x hx
    have hxD : x ∈ pre.toFinset := List.mem_toFinset.mpr hx
    have hxv := (OrderOK.notin pre ∅ okpre x hx).2
    have hxm : x ≠ m := fun e => hmn (e ▸ hxD)
    refine ⟨⟨hxv, Or.inr ?_⟩, hxm⟩
    rcases hc.cover x hxv with h1 | h1 | h1
    · exact absurd h1 hxm
    · exact h1
    · exact absurd (anc_closed hPC h1 hxD) hmn
  have hpre' : ∀ x, x ∈ (G1 G m).verts → x ≠ m → x ∈ pre := by
    intro x hx hxm
    rcases hx with ⟨_, h1 | h1⟩
    · exact absurd h1 hxm
    · exact List.mem_toFinset.mp (hanc x h1)
  have hpost : ∀ x ∈ post, x ∈ (G2 G m).verts ∧ x ≠ m := by
    intro x hx
    obtain ⟨hxn, hxv⟩ := OrderOK.notin post _ hrest2 x hx
    have hxm : x ≠ m := fun e => hxn (e ▸ Finset.mem_insert_self _ _)
    refine ⟨⟨hxv, Or.inr ?_⟩, hxm⟩
    rcases hc.cover x hxv with h1 | h1 | h1
    · exact absurd h1 hxm
    · exact absurd (Finset.mem_insert_of_mem (hanc x h1)) hxn
    · exact h1
  have hpost' : ∀ x, x ∈ (G2 G m).verts → x ≠ m → x ∈ post := by
    intro x hx hxm
    have := (hcov x).mpr hx.1
    simp only [List.mem_append, List.mem_cons] at this
    rcases this with h1 | h1 | h1
    · exact absurd (cut_V1V2 hW (hpre x h1).1 hx) hxm
    · exact absurd h1 hxm
    · exact h1
  have hD0 : ∀ x ∈ pre.toFinset, x ∈ (G1 G m).verts ∧ x ≠ m := fun x hx =>
    hpre x (List.mem_toFinset.mp hx)
  have hmV1 : m ∈ (G1 G m).verts := ⟨hc.m_mem, Or.inl rfl⟩
  have hmV2 : m ∈ (G2 G m).verts := ⟨hc.m_mem, Or.inl rfl⟩
  constructor
  · refine ⟨pre ++ [m], fun x => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (h1 | rfl)
        · exact (hpre x h1).1
        · exact hmV1
      · intro h1
        by_cases hxm : x = m
        · exact Or.inr hxm
        · exact Or.inl (hpre' x h1 hxm)
    · rw [OrderOK_append]
      refine ⟨(congr_below hW hc hs hms pre ∅ (by simp) hpre).mp okpre, ?_⟩
      simp only [Finset.empty_union, OrderOK]
      refine ⟨hmV1, hmn, hmp, ?_, trivial⟩
      rw [← stepCost_below hW hc hs hms hD0 hmV1]
      exact hmc
  · refine ⟨post, fun x => ?_, ?_⟩
    · simp only [List.mem_cons]
      constructor
      · rintro (rfl | h1)
        · exact hmV2
        · exact (hpost x h1).1
      · intro h1
        by_cases hxm : x = m
        · exact Or.inl hxm
        · exact Or.inr (hpost' x h1 hxm)
    · simp only [OrderOK]
      refine ⟨hmV2, Finset.notMem_empty _, by rw [G2_pred_m], ?_, ?_⟩
      · rw [stepCost_first]; exact le_trans (stepCost_ge _ _ _ _) hmc
      · have hD : ∀ x, x ∈ insert m pre.toFinset ↔ (x ∈ (G1 G m).verts ∨ x ∈ (∅ : Finset V)) := by
          intro x
          simp only [Finset.mem_insert, List.mem_toFinset, Finset.notMem_empty, or_false]
          constructor
          · rintro (rfl | h1)
            · exact hmV1
            · exact (hpre x h1).1
          · intro h1
            by_cases hxm : x = m
            · exact Or.inl hxm
            · exact Or.inr (hpre' x h1 hxm)
        exact (congr_above hW hc hs hms post _ ∅ hD (by simp) hpost).mp hrest2

theorem oneshot_decomp_mpr (hG : SingleSink G) (hc : IsCut G m) {sl : Bool} {w : V → ℕ} {k : ℕ}
    (h1 : OneShotFeasible (G1 G m) sl w k) (h2 : OneShotFeasiblePin (G2 G m) sl w m k) :
    OneShotFeasible G sl w k := by
  have hW := hG.toWf
  have hs := hG.sink_mem
  have hms : Relation.TransGen G.R m G.sink := (hG.anc m hc.m_mem).resolve_left hc.m_ne
  have hmV1 : m ∈ (G1 G m).verts := ⟨hc.m_mem, Or.inl rfl⟩
  have hmV2 : m ∈ (G2 G m).verts := ⟨hc.m_mem, Or.inl rfl⟩
  obtain ⟨σ1, hcov1, hok1⟩ := h1
  obtain ⟨σ2, hcov2, hok2⟩ := h2
  have hmσ : m ∈ σ1 := (hcov1 m).mpr hmV1
  obtain ⟨pre, post1, rfl⟩ := List.append_of_mem hmσ
  rw [OrderOK_append] at hok1
  obtain ⟨okpre, okrest⟩ := hok1
  simp only [Finset.empty_union] at okrest
  obtain ⟨hPC, hmn, hmp, hanc⟩ := pre_facts hW (X := G1 G m) rfl okpre okrest
  obtain ⟨-, -, -, hmc, hrest1⟩ := okrest
  have hpost1 : post1 = [] := by
    rcases post1 with _ | ⟨x, t⟩
    · rfl
    · exfalso
      obtain ⟨hxn, hxv⟩ := OrderOK.notin (x :: t) _ hrest1 x (List.mem_cons_self ..)
      have hxm : x ≠ m := fun e => hxn (e ▸ Finset.mem_insert_self _ _)
      rcases hxv with ⟨_, h | h⟩
      · exact hxm h
      · exact hxn (Finset.mem_insert_of_mem (hanc x h))
  subst hpost1
  have hpre : ∀ x ∈ pre, x ∈ (G1 G m).verts ∧ x ≠ m := by
    intro x hx
    have hxD : x ∈ pre.toFinset := List.mem_toFinset.mpr hx
    exact ⟨(OrderOK.notin pre ∅ okpre x hx).2, fun e => hmn (e ▸ hxD)⟩
  have hpre' : ∀ x, x ∈ (G1 G m).verts → x ≠ m → x ∈ pre := by
    intro x hx hxm
    have := (hcov1 x).mpr hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h
    · exact h
    · exact absurd h hxm
  have hD0 : ∀ x ∈ pre.toFinset, x ∈ (G1 G m).verts ∧ x ≠ m := fun x hx =>
    hpre x (List.mem_toFinset.mp hx)
  simp only [OrderOK] at hok2
  obtain ⟨-, -, -, -, hrest2⟩ := hok2
  have hσ2 : ∀ x ∈ σ2, x ∈ (G2 G m).verts ∧ x ≠ m := by
    intro x hx
    obtain ⟨hxn, hxv⟩ := OrderOK.notin σ2 _ hrest2 x hx
    exact ⟨hxv, fun e => hxn (e ▸ Finset.mem_insert_self _ _)⟩
  refine ⟨pre ++ m :: σ2, fun x => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons]
    constructor
    · rintro (h | rfl | h)
      · exact (hpre x h).1.1
      · exact hc.m_mem
      · exact (hσ2 x h).1.1
    · intro hx
      rcases hc.cover x hx with h | h | h
      · exact Or.inr (Or.inl h)
      · by_cases hxm : x = m
        · exact Or.inr (Or.inl hxm)
        · exact Or.inl (hpre' x ⟨hx, Or.inr h⟩ hxm)
      · have := (hcov2 x).mpr ⟨hx, Or.inr h⟩
        simp only [List.mem_cons] at this
        exact Or.inr this
  · rw [OrderOK_append]
    refine ⟨(congr_below hW hc hs hms pre ∅ (by simp) hpre).mpr okpre, ?_⟩
    simp only [Finset.empty_union, OrderOK]
    refine ⟨hc.m_mem, hmn, hmp, ?_, ?_⟩
    · rw [stepCost_below hW hc hs hms hD0 hmV1]; exact hmc
    · have hD : ∀ x, x ∈ insert m pre.toFinset ↔ (x ∈ (G1 G m).verts ∨ x ∈ (∅ : Finset V)) := by
        intro x
        simp only [Finset.mem_insert, List.mem_toFinset, Finset.notMem_empty, or_false]
        constructor
        · rintro (rfl | h1)
          · exact hmV1
          · exact (hpre x h1).1
        · intro h1
          by_cases hxm : x = m
          · exact Or.inl hxm
          · exact Or.inr (hpre' x h1 hxm)
      exact (congr_above hW hc hs hms σ2 _ ∅ hD (by simp) hσ2).mpr hrest2

/-- Result 2 (one-shot decomposition), feasibility form: for a cut vertex `m` of a single-sink DAG,
arbitrary weights and either convention, a schedule of step cost `≤ k` exists for `G` iff it exists
for `G1` and, with `m` computed first, for `G2`. -/
theorem oneshot_decomposition (hG : SingleSink G) (hc : IsCut G m) (sl : Bool) (w : V → ℕ)
    (k : ℕ) :
    OneShotFeasible G sl w k ↔
      OneShotFeasible (G1 G m) sl w k ∧ OneShotFeasiblePin (G2 G m) sl w m k :=
  ⟨oneshot_decomp_mp hG hc, fun h => oneshot_decomp_mpr hG hc h.1 h.2⟩


theorem OrderOK.mono {G : Dag V} {sl : Bool} {w : V → ℕ} {k k' : ℕ} (hk : k ≤ k') :
    ∀ (σ : List V) (D : Finset V), OrderOK G sl w k D σ → OrderOK G sl w k' D σ := by
  intro σ
  induction σ with
  | nil => intro _ _; trivial
  | cons v σ ih =>
    intro D h
    obtain ⟨a, b, c, d, e⟩ := h
    exact ⟨a, b, c, le_trans d hk, ih _ e⟩

theorem OneShotFeasible.mono {G : Dag V} {sl : Bool} {w : V → ℕ} {k k' : ℕ} (hk : k ≤ k')
    (h : OneShotFeasible G sl w k) : OneShotFeasible G sl w k' := by
  obtain ⟨σ, a, b⟩ := h
  exact ⟨σ, a, OrderOK.mono hk σ _ b⟩

theorem OneShotFeasiblePin.mono {G : Dag V} {sl : Bool} {w : V → ℕ} {m : V} {k k' : ℕ}
    (hk : k ≤ k') (h : OneShotFeasiblePin G sl w m k) : OneShotFeasiblePin G sl w m k' := by
  obtain ⟨σ, a, b⟩ := h
  exact ⟨σ, a, OrderOK.mono hk _ _ b⟩

/-- Every finite acyclic DAG has a one-shot schedule of finite cost. -/
theorem Wf.exists_oneshot {G : Dag V} (hW : Wf G) (sl : Bool) (w : V → ℕ) :
    ∃ k, OneShotFeasible G sl w k := by
  obtain ⟨r, hr⟩ := hW.rank
  set F := hW.finite.toFinset with hF
  have hFm : ∀ x, x ∈ F ↔ x ∈ G.verts := fun x => by simp [hF]
  set B := 2 * ∑ u ∈ F, w u with hB
  have hcost : ∀ (D : Finset V) (v : V), (∀ x ∈ D, x ∈ G.verts) → v ∈ G.verts →
      stepCost G sl w D v ≤ B := by
    intro D v hD hv
    have h1 : ∑ u ∈ liveSet G D, w u ≤ ∑ u ∈ F, w u :=
      Finset.sum_le_sum_of_subset (fun x hx => (hFm x).mpr (hD x (liveSet_subset D hx)))
    have h2 : w v ≤ ∑ u ∈ F, w u := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      ((hFm v).mpr hv)
    unfold stepCost
    cases sl <;> simp <;> omega
  have A : ∀ n, ∃ σ : List V, (∀ x, x ∈ σ ↔ (x ∈ F ∧ r x < n)) ∧ OrderOK G sl w B ∅ σ := by
    intro n
    induction n with
    | zero => exact ⟨[], by simp, trivial⟩
    | succ n ih =>
      obtain ⟨σ0, hσ0, hok0⟩ := ih
      have inner : ∀ W : Finset V, W ⊆ F.filter (fun v => r v = n) →
          ∃ σ : List V, (∀ x, x ∈ σ ↔ ((x ∈ F ∧ r x < n) ∨ x ∈ W)) ∧ OrderOK G sl w B ∅ σ := by
        intro W
        induction W using Finset.induction_on with
        | empty => intro _; exact ⟨σ0, by simpa using hσ0, hok0⟩
        | insert a W ha ihW =>
          intro hsub
          obtain ⟨σ, hσ, hok⟩ := ihW (fun x hx => hsub (Finset.mem_insert_of_mem hx))
          have haF := Finset.mem_filter.mp (hsub (Finset.mem_insert_self _ _))
          by_cases hin : a ∈ σ
          · refine ⟨σ, fun x => ?_, hok⟩
            rw [hσ]
            simp only [Finset.mem_insert]
            constructor
            · intro h; exact h.imp id Or.inr
            · rintro (h | rfl | h)
              · exact Or.inl h
              · exact (hσ _).mp hin
              · exact Or.inr h
          · have hav : a ∈ G.verts := (hFm a).mp haF.1
            refine ⟨σ ++ [a], fun x => ?_, ?_⟩
            · simp only [List.mem_append, List.mem_singleton, hσ, Finset.mem_insert]
              tauto
            · rw [OrderOK_append]
              refine ⟨hok, ?_⟩
              simp only [Finset.empty_union, OrderOK]
              refine ⟨hav, by simpa using hin, ?_, hcost _ _ ?_ hav, trivial⟩
              · intro u hu
                have huv := hW.pred_mem a hav u hu
                have : r u < n := haF.2 ▸ hr a hav u hu
                simpa [hσ] using Or.inl ⟨(hFm u).mpr huv, this⟩
              · intro x hx
                have := (hσ x).mp (by simpa using hx)
                rcases this with h | h
                · exact (hFm x).mp h.1
                · exact (hFm x).mp (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem h))).1
      obtain ⟨σ, hσ, hok⟩ := inner (F.filter (fun v => r v = n)) (Finset.Subset.refl _)
      refine ⟨σ, fun x => ?_, hok⟩
      rw [hσ]
      simp only [Finset.mem_filter]
      constructor
      · rintro (h | h)
        · exact ⟨h.1, by omega⟩
        · exact ⟨h.1, by omega⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, h⟩
  obtain ⟨σ, hσ, hok⟩ := A (F.sup r + 1)
  refine ⟨B, σ, fun x => ?_, hok⟩
  rw [hσ, ← hFm]
  constructor
  · exact fun h => h.1
  · intro hx; exact ⟨hx, Nat.lt_succ_of_le (Finset.le_sup (f := r) hx)⟩

/-- Result 2 (one-shot decomposition), numeric form: `π(G; w) = max (π(G1; w), π(G2; w; pin m))`
for arbitrary non-negative integer weights, in both conventions. -/
theorem oneshot_decomposition_number (hG : SingleSink G) (hc : IsCut G m) (sl : Bool)
    (w : V → ℕ) :
    oneShotNumber G sl w = max (oneShotNumber (G1 G m) sl w) (oneShotPinned (G2 G m) sl w m) := by
  obtain ⟨k0, hk0⟩ := hG.toWf.exists_oneshot sl w
  obtain ⟨hA0, hB0⟩ := oneshot_decomp_mp hG hc hk0
  have hA : OneShotFeasible (G1 G m) sl w (oneShotNumber (G1 G m) sl w) :=
    Nat.sInf_mem (s := {k | OneShotFeasible (G1 G m) sl w k}) ⟨k0, hA0⟩
  have hB : OneShotFeasiblePin (G2 G m) sl w m (oneShotPinned (G2 G m) sl w m) :=
    Nat.sInf_mem (s := {k | OneShotFeasiblePin (G2 G m) sl w m k}) ⟨k0, hB0⟩
  have hG' : OneShotFeasible G sl w (oneShotNumber G sl w) :=
    Nat.sInf_mem (s := {k | OneShotFeasible G sl w k}) ⟨k0, hk0⟩
  apply le_antisymm
  · exact Nat.sInf_le (oneshot_decomp_mpr hG hc (hA.mono (le_max_left _ _))
      (hB.mono (le_max_right _ _)))
  · obtain ⟨a, b⟩ := oneshot_decomp_mp hG hc hG'
    exact max_le (Nat.sInf_le a) (Nat.sInf_le b)

end main

end Dag

end Formal.Stats.TransformerPebbling
