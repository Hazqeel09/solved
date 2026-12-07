import Formal.Stats.TransformerPebbling.Game

/-!
# Sliding saves exactly one pebble

For every DAG `G` whose sink has a predecessor, `p(G) = p_s(G) + 1` (provided the game without
sliding can pebble the sink at all, which it can for the DAGs of the manuscript). Only
`p ≤ p_s + 1` was known in `Game.lean` (`Dag.Feasible.sl_to_nosl`); this file proves the reverse.

Proof idea. In a run without sliding of peak `k`, every configuration of size `k` is reached by a
placement of some `v` from a configuration `D0` of size `k - 1` and (unless it is the last one)
is followed by a removal of some `u`. If `u` is a predecessor of `v` the two moves are the slide
`u → v` from `D0`; otherwise remove `u` first and place `v` afterwards. Either way all
configurations have size at most `k - 1` and the run ends in the same configuration.
-/

namespace Formal.Stats.SPPebbling

open Formal.Stats.TransformerPebbling Formal.Stats.TransformerPebbling.Dag

variable {V : Type*} [DecidableEq V]

/-- Invariant for the simulation: configurations of size `< k` are reachable with sliding at
peak `k - 1`; configurations of size `k` arise by a placement from a reachable one of size `< k`. -/
def SlideInv (G : Dag V) (k : ℕ) (D : Finset V) : Prop :=
  (D.card < k ∧ Reach G true ∅ (fun C : Finset V => C.card ≤ k - 1) ∅ D) ∨
  (D.card = k ∧ ∃ D0 v, v ∈ G.verts ∧ v ∉ D0 ∧ G.pred v ⊆ D0 ∧ D = insert v D0 ∧
    Reach G true ∅ (fun C : Finset V => C.card ≤ k - 1) ∅ D0)

theorem slideInv_of_reach {G : Dag V} {k : ℕ} (hk : 1 ≤ k) {D : Finset V}
    (h : Reach G false ∅ (fun C : Finset V => C.card ≤ k) ∅ D) : SlideInv G k D := by
  induction h with
  | refl hC =>
    left
    exact ⟨by rw [Finset.card_empty]; omega, Reach.refl _ (by simp)⟩
  | @step D E hr hs hE ih =>
    cases hs with
    | place v hv hn hp =>
      have hcard : (insert v D).card = D.card + 1 := Finset.card_insert_of_notMem hn
      rcases ih with ⟨hlt, hrun⟩ | ⟨heq, _⟩
      · by_cases hlt' : (insert v D).card < k
        · left
          exact ⟨hlt', hrun.place hv hn hp (by omega)⟩
        · right
          exact ⟨by omega, D, v, hv, hn, hp, rfl, hrun⟩
      · omega
    | remove u hu hnk =>
      have hcard : (D.erase u).card = D.card - 1 := Finset.card_erase_of_mem hu
      rcases ih with ⟨hlt, hrun⟩ | ⟨heq, D0, v, hv, hn, hp, hD, hrun⟩
      · left
        exact ⟨by omega, hrun.remove hu hnk (by omega)⟩
      · left
        have hcD : D.card = D0.card + 1 := by rw [hD]; exact Finset.card_insert_of_notMem hn
        have hc0 : D0.card ≤ k - 1 := by omega
        refine ⟨by omega, ?_⟩
        subst hD
        by_cases huv : u = v
        · subst huv
          rw [Finset.erase_insert hn]
          exact hrun
        · have hu0 : u ∈ D0 := by
            rcases Finset.mem_insert.mp hu with h | h
            · exact absurd h huv
            · exact h
          have e : (insert v D0).erase u = insert v (D0.erase u) :=
            Finset.erase_insert_of_ne (Ne.symm huv)
          rw [e]
          by_cases hup : u ∈ G.pred v
          · exact hrun.slide rfl hv hn hup hp (by simp)
              (le_trans (card_slide_le v hu0) hc0)
          · have hc1 : (D0.erase u).card = D0.card - 1 := Finset.card_erase_of_mem hu0
            have hpos : 0 < D0.card := Finset.card_pos.mpr ⟨u, hu0⟩
            have h1 := hrun.remove hu0 (by simp) (by omega)
            have hn' : v ∉ D0.erase u := fun h => hn (Finset.mem_of_mem_erase h)
            have hp' : G.pred v ⊆ D0.erase u := by
              intro x hx
              exact Finset.mem_erase.mpr ⟨fun h => hup (h ▸ hx), hp hx⟩
            exact h1.place hv hn' hp'
              (by rw [Finset.card_insert_of_notMem hn']; omega)
    | slide u v hsl _ _ _ _ _ => exact absurd hsl (by simp)

/-- The last configuration: if `D` contains the sink and the sink has a predecessor, the sliding
game reaches a configuration with the sink at peak `k - 1`. -/
theorem feasible_slide_of_nosl {G : Dag V} {k : ℕ} (hk : 1 ≤ k)
    (hpred : (G.pred G.sink).Nonempty) (h : Feasible G false k) : Feasible G true (k - 1) := by
  obtain ⟨D, hD, hr⟩ := h
  rcases slideInv_of_reach hk hr with ⟨_, hrun⟩ | ⟨_, D0, v, hv, hn, hp, hDe, hrun⟩
  · exact ⟨D, hD, hrun⟩
  · subst hDe
    by_cases hs : G.sink ∈ D0
    · exact ⟨D0, hs, hrun⟩
    · have hvs : v = G.sink := by
        rcases Finset.mem_insert.mp hD with h | h
        · exact h.symm
        · exact absurd h hs
      subst hvs
      obtain ⟨u, hu⟩ := hpred
      have hu0 : u ∈ D0 := hp hu
      refine ⟨insert G.sink (D0.erase u), Finset.mem_insert_self _ _, ?_⟩
      have hc : D0.card ≤ k - 1 := hrun.start_P.2
      exact hrun.slide rfl hv hn hu hp (by simp) (le_trans (card_slide_le G.sink hu0) hc)

/-- **Sliding saves exactly one pebble.** If the sink has a predecessor and the game without
sliding can pebble it at all, then `p(G) = p_s(G) + 1`. -/
theorem pebblingNumber_nosl_eq_sl_add_one {G : Dag V} (hpred : (G.pred G.sink).Nonempty)
    (hne : ∃ k, Feasible G false k) :
    pebblingNumber G false = pebblingNumber G true + 1 := by
  unfold pebblingNumber
  have hmem : sInf {k | Feasible G false k} ∈ {k | Feasible G false k} := Nat.sInf_mem hne
  have hpos : 1 ≤ sInf {k | Feasible G false k} := by
    by_contra hlt
    have h0 : sInf {k | Feasible G false k} = 0 := by omega
    obtain ⟨D, hD, hr⟩ := (h0 ▸ hmem : Feasible G false 0)
    have := hr.start_P.2
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hD0] at hD
  have h1 := feasible_slide_of_nosl hpos hpred hmem
  have hle : sInf {k | Feasible G true k} ≤ sInf {k | Feasible G false k} - 1 := Nat.sInf_le h1
  have hne' : ∃ k, Feasible G true k := ⟨_, h1⟩
  have hm2 : sInf {k | Feasible G true k} ∈ {k | Feasible G true k} := Nat.sInf_mem hne'
  have h2 := Feasible.sl_to_nosl hm2
  have : sInf {k | Feasible G false k} ≤ sInf {k | Feasible G true k} + 1 := Nat.sInf_le h2
  omega

end Formal.Stats.SPPebbling
