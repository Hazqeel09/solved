import Mathlib
import Formal.Geometry.Kissing.Kissing
import Formal.Geometry.Kissing.KissingTwelveDelsarte
import Formal.Geometry.Kissing.KissingTwelveNumeric
import Formal.Geometry.Kissing.KissingTwelveGeom

/-!
# The kissing number in dimension 3 is 12

Assembly of the Glazyrin-style proof (arXiv:2012.15058, with the deformation step replaced by
Gram-determinant inequalities, see `KissingTwelveGeom`):

* `KissingTwelveDelsarte` : `N ≤ 12` follows from the local bound `∑_v ff⟪u,v⟫ ≤ 1.2303`;
* `KissingTwelveNumeric`  : rational certificates for `ff` (generated, Bernstein/`ring`);
* `KissingTwelveGeom`     : at most three cap points, and the two- and three-point inequalities.

Here the local bound is proved: points outside the cap contribute `≤ 0`, and the at most three cap
points contribute at most `R = 1.2303 - ff 1`.
-/

open Finset Module

namespace Formal.Geometry.Kissing
namespace KissingTwelve

open KissingDelsarte

theorem ff_one_add_RR : ff 1 + RR = 12303 / 10000 := by
  rw [ff_one_val]; unfold RR; norm_num

theorem RR_pos : 0 < RR := by unfold RR; norm_num

theorem inner_ge_neg_one {u v : V3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : -1 ≤ inner ℝ u v := by
  have := abs_real_inner_le_norm u v
  rw [hu, hv] at this
  have := neg_abs_le (inner ℝ u v)
  linarith

/-- The cap sum is at most `RR`. -/
theorem cap_sum_le (u : V3) (hu : ‖u‖ = 1) (C : Finset V3) (hC1 : ∀ v ∈ C, ‖v‖ = 1)
    (hC2 : ∀ v ∈ C, inner ℝ u v < -70711 / 100000)
    (hC3 : ∀ v ∈ C, ∀ w ∈ C, v ≠ w → inner ℝ v w ≤ 1 / 2) :
    ∑ v ∈ C, ff (inner ℝ u v) ≤ RR := by
  have hle : C.card ≤ 3 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show 4 ≤ C.card by omega)
    obtain ⟨a, T', haT, rfl, hT'c⟩ := Finset.card_eq_succ.1 hTc
    obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.1 hT'c
    have ha := hT (show a ∈ insert a {b, c, d} by simp)
    have hb := hT (show b ∈ insert a {b, c, d} by simp)
    have hc := hT (show c ∈ insert a {b, c, d} by simp)
    have hd := hT (show d ∈ insert a {b, c, d} by simp)
    have hab : a ≠ b := fun h => haT (by simp [h])
    have hac : a ≠ c := fun h => haT (by simp [h])
    have had : a ≠ d := fun h => haT (by simp [h])
    exact cap_not_four hu (hC1 a ha) (hC1 b hb) (hC1 c hc) (hC1 d hd)
      (hC3 a ha b hb hab) (hC3 a ha c hc hac) (hC3 a ha d hd had) (hC3 b hb c hc hbc)
      (hC3 b hb d hd hbd) (hC3 c hc d hd hcd) (hC2 a ha) (hC2 b hb) (hC2 c hc) (hC2 d hd)
  have hge : ∀ v ∈ C, -1 ≤ inner ℝ u v := fun v hv => inner_ge_neg_one hu (hC1 v hv)
  have hc : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 ∨ C.card = 3 := by omega
  rcases hc with h | h | h | h
  · rw [Finset.card_eq_zero.1 h]; simpa using RR_pos.le
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    have ha : a ∈ ({a} : Finset V3) := by simp
    have := ff_one (-inner ℝ u a) (by linarith [hC2 a ha]) (by linarith [hge a ha])
    simpa using this
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
    have ha : a ∈ ({a, b} : Finset V3) := by simp
    have hb : b ∈ ({a, b} : Finset V3) := by simp
    have hq := cap_two hu (hC1 a ha) (hC1 b hb) (hC3 a ha b hb hab) (hC2 a ha) (hC2 b hb)
    have := two_pt (x := -inner ℝ u a) (y := -inner ℝ u b) (by linarith [hC2 a ha])
      (by linarith [hge a ha]) (by linarith [hC2 b hb]) (by linarith [hge b hb])
      (by nlinarith)
    rw [Finset.sum_pair hab]
    simpa using this
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h
    have ha : a ∈ ({a, b, c} : Finset V3) := by simp
    have hb : b ∈ ({a, b, c} : Finset V3) := by simp
    have hc' : c ∈ ({a, b, c} : Finset V3) := by simp
    have hq := cap_three hu (hC1 a ha) (hC1 b hb) (hC1 c hc') (hC3 a ha b hb hab)
      (hC3 a ha c hc' hac) (hC3 b hb c hc' hbc) (hC2 a ha) (hC2 b hb) (hC2 c hc')
    have := three_pt (x := -inner ℝ u a) (y := -inner ℝ u b) (z := -inner ℝ u c)
      (by linarith [hC2 a ha]) (by linarith [hge a ha]) (by linarith [hC2 b hb])
      (by linarith [hge b hb]) (by linarith [hC2 c hc']) (by linarith [hge c hc'])
      (by nlinarith)
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
    simp only [neg_neg] at this
    linarith

theorem inner_le_half' {u v : V3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : 1 ≤ ‖u - v‖) :
    inner ℝ u v ≤ 1 / 2 := inner_le_half hu hv h

/-- The local bound: every point of a kissing set has `∑_v ff⟪u,v⟫ ≤ 1.2303`. -/
theorem local_bound (S : Finset V3) (h1 : ∀ u ∈ S, ‖u‖ = 1)
    (h2 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) (u : V3) (hu : u ∈ S) :
    ∑ v ∈ S, ff (inner ℝ u v) ≤ 12303 / 10000 := by
  classical
  rw [← Finset.add_sum_erase S _ hu, real_inner_self_eq_norm_sq, h1 u hu]
  set E := S.erase u with hE
  have hEmem : ∀ v ∈ E, v ∈ S ∧ v ≠ u := fun v hv => by
    obtain ⟨a, b⟩ := Finset.mem_erase.1 hv; exact ⟨b, a⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not E (fun v => inner ℝ u v < -70711 / 100000)
    (fun v => ff (inner ℝ u v))
  have hnon : ∑ v ∈ E.filter (fun v => ¬ inner ℝ u v < -70711 / 100000), ff (inner ℝ u v) ≤ 0 := by
    apply Finset.sum_nonpos
    intro v hv
    obtain ⟨hvE, hn⟩ := Finset.mem_filter.1 hv
    obtain ⟨hvS, hvu⟩ := hEmem v hvE
    have hle := inner_le_half (h1 u hu) (h1 v hvS) (h2 u hu v hvS (Ne.symm hvu))
    exact ff_nonpos _ (by linarith [not_lt.1 hn]) hle
  have hcap := cap_sum_le u (h1 u hu) (E.filter (fun v => inner ℝ u v < -70711 / 100000))
    (fun v hv => h1 v (hEmem v (Finset.mem_filter.1 hv).1).1)
    (fun v hv => (Finset.mem_filter.1 hv).2)
    (fun v hv w hw hvw => by
      have hv' := hEmem v (Finset.mem_filter.1 hv).1
      have hw' := hEmem w (Finset.mem_filter.1 hw).1
      exact inner_le_half (h1 v hv'.1) (h1 w hw'.1) (h2 v hv'.1 w hw'.1 hvw))
  have : ff (1 ^ 2 : ℝ) = ff 1 := by norm_num
  rw [this]
  linarith [ff_one_add_RR]

/-- **Kissing number bound `12` for `ℝ³` (Schütte--van der Waerden).** -/
theorem card_le_twelve (S : Finset V3) (h1 : ∀ u ∈ S, ‖u‖ = 1)
    (h2 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) : S.card ≤ 12 :=
  card_le_twelve_of_local S h1 (local_bound S h1 h2)

end KissingTwelve

section Final

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Kissing number in dimension 3 (upper bound `12`).** -/
theorem kissing_le_twelve (hd : finrank ℝ E = 3) (S : Finset E) (hS : IsKissingSet S) :
    S.card ≤ 12 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  exact kissing_le_of_isometry (isometryEuclidean hd)
    (fun S hS => KissingTwelve.card_le_twelve S hS.1 hS.2) S hS

/-- **The kissing number of a `3`-dimensional real inner product space is `12`.** -/
theorem kissing_number_three (hd : finrank ℝ E = 3) :
    IsGreatest {n | ∃ S : Finset E, IsKissingSet S ∧ S.card = n} 12 :=
  ⟨kissing_attained_twelve hd, by
    rintro n ⟨S, hS, rfl⟩; exact kissing_le_twelve hd S hS⟩

/-- Hypothesis of `indeg_le_of_kissing` with the sharp constant `γ₃ = 12`. -/
theorem kissing_hyp_3 (hd : finrank ℝ E = 3) :
    ∀ S : Finset E, (∀ u ∈ S, ‖u‖ = 1) → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) →
      S.card ≤ 12 := fun S h1 h2 => kissing_le_twelve hd S ⟨h1, h2⟩

end Final

end Formal.Geometry.Kissing
