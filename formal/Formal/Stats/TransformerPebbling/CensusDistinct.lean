import Formal.Stats.TransformerPebbling.CensusKeys

/-!
# Result 5, the listed graphs are pairwise non-isomorphic

`key` (`CensusInv`) is an isomorphism invariant and, by the kernel checks of `CensusKeys`, takes pairwise
distinct values on the graphs of each edge-count bucket; it also determines the edge count. Hence two different
listed graphs are never isomorphic, and "1397" and "278" are counts of isomorphism classes.
-/

namespace Formal.Stats.TransformerPebbling.Complete

open Census CensusData

/-- **The listed graphs are pairwise non-isomorphic**: a terminal-preserving isomorphism between two listed
graphs forces them to be equal. -/
theorem census_distinct : ∀ r ∈ census, ∀ s ∈ census, Iso (tgOf r) (tgOf s) → r = s := by
  intro r hr s hs ⟨φ, into, inj, surj, hst, htt, he⟩
  have hk0 : key (tgOf r) = key (tgOf s) :=
    key_inv ⟨tgOf_wf hr, tgOf_wf hs, (census_props r hr).2, (census_props s hs).2, into, inj, surj, he⟩
      hst htt
  have hk := hk0
  unfold key at hk
  obtain ⟨hk, -⟩ := Nat.pair_eq_pair.1 hk
  obtain ⟨hk, -⟩ := Nat.pair_eq_pair.1 hk
  obtain ⟨hk, -⟩ := Nat.pair_eq_pair.1 hk
  obtain ⟨-, hk⟩ := Nat.pair_eq_pair.1 hk
  rw [(census_props r hr).1, (census_props s hs).1] at hk
  obtain ⟨a, ha, hra⟩ := mem_census hr
  obtain ⟨b, hb, hsb⟩ := mem_census hs
  have ea := bkt_ecount a ha r hra
  have eb := bkt_ecount b hb s hsb
  have hab : a = b := by omega
  subst hab
  exact List.inj_on_of_nodup_map (keys_nodup a ha) hra hsb hk0

end Formal.Stats.TransformerPebbling.Complete
