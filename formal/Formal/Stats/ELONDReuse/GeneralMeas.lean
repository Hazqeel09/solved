import Mathlib
import Formal.Stats.ELONDReuse.GeneralRun

/-!
# Measurability of the run

If the e-variables, nullness flags, activity rules and level factors are measurable in the sample
point, then the realised false discovery proportion `fdp` of the run is a measurable function of
the sample point. The main theorems of `GeneralMain.lean` do not need this (they are stated for
the lower integral), it is used to turn them into statements about the Bochner expectation.
-/

open MeasureTheory Finset

namespace Formal.Stats.ELONDReuse.General

instance : Countable PState :=
  Function.Injective.countable (f := fun s : PState => (s.u, s.q, s.v)) (by
    rintro ⟨u, q, v⟩ ⟨u', q', v'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl)

instance : Countable Tot :=
  Function.Injective.countable (f := fun t : Tot => (t.R, t.V, t.T)) (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl)

variable {Ω : Type*} [MeasurableSpace Ω] (S : Strategy Ω) (α : ℝ)

/-- Measurability assumptions on the data of the strategy. -/
structure MeasStrategy : Prop where
  ev : ∀ j u, Measurable (S.ev j u)
  nl : ∀ j u, Measurable (S.nl j u)
  act : ∀ j u, Measurable (S.act j u)
  φ : ∀ j u T, Measurable (S.φ j u T)

variable {S α}

lemma MeasStrategy.measurableSet_bit (hS : MeasStrategy S) (j R0 T0 : ℕ) (s : PState) :
    MeasurableSet {ω | bitAt S α j R0 T0 ω s = true} := by
  have hlev : Measurable fun ω => lev α (R0 + commits s.u) (S.φ j s.u (T0 + s.q) ω) := by
    unfold lev
    exact measurable_const.min ((measurable_const.mul (hS.φ _ _ _)))
  have h1 : MeasurableSet {ω | 0 < lev α (R0 + commits s.u) (S.φ j s.u (T0 + s.q) ω)} :=
    measurableSet_lt measurable_const hlev
  have h2 : MeasurableSet {ω | 1 / lev α (R0 + commits s.u) (S.φ j s.u (T0 + s.q) ω) ≤
      S.ev j s.u ω} :=
    measurableSet_le (measurable_const.div hlev) (hS.ev _ _)
  have h3 : MeasurableSet {ω | S.act j s.u ω = true} := (hS.act j s.u) (measurableSet_singleton true)
  have : {ω | bitAt S α j R0 T0 ω s = true} =
      {ω | S.act j s.u ω = true} ∩ ({ω | 0 < lev α (R0 + commits s.u)
        (S.φ j s.u (T0 + s.q) ω)} ∩ {ω | 1 / lev α (R0 + commits s.u)
        (S.φ j s.u (T0 + s.q) ω) ≤ S.ev j s.u ω}) := by
    ext ω
    simp [bitAt, commitB, Bool.and_eq_true]
  rw [this]
  exact h3.inter (h1.inter h2)

lemma MeasStrategy.measurableSet_step (hS : MeasStrategy S) (j R0 T0 : ℕ) (s s' : PState) :
    MeasurableSet {ω | stepP S α j R0 T0 ω s = s'} := by
  have hbit : Measurable fun ω => bitAt S α j R0 T0 ω s :=
    measurable_to_bool (hS.measurableSet_bit j R0 T0 s)
  have hm : Measurable fun ω => (bitAt S α j R0 T0 ω s, S.act j s.u ω, S.nl j s.u ω) :=
    hbit.prodMk ((hS.act j s.u).prodMk (hS.nl j s.u))
  have hfin : MeasurableSet {x : Bool × Bool × Bool |
      (⟨x.1 :: s.u, s.q + (if x.2.1 = true then 1 else 0),
        s.v + (if (x.1 && x.2.2) = true then 1 else 0)⟩ : PState) = s'} :=
    (Set.toFinite _).measurableSet
  exact hm hfin

lemma MeasStrategy.measurableSet_panelState (hS : MeasStrategy S) (j R0 T0 : ℕ) (s : PState) :
    ∀ n, MeasurableSet {ω | panelState S α j R0 T0 ω n = s} := by
  intro n
  induction n generalizing s with
  | zero =>
    by_cases h : (⟨[], 0, 0⟩ : PState) = s
    · simp only [panelState_zero, h]; exact MeasurableSet.univ
    · simp only [panelState_zero, h]; exact MeasurableSet.empty
  | succ n ih =>
    have : {ω | panelState S α j R0 T0 ω (n + 1) = s} =
        ⋃ s0 : PState, {ω | panelState S α j R0 T0 ω n = s0} ∩
          {ω | stepP S α j R0 T0 ω s0 = s} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, panelState_succ]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨s0, h0, h1⟩ => by rw [h0]; exact h1⟩
    rw [this]
    exact MeasurableSet.iUnion fun s0 => (ih s0).inter (hS.measurableSet_step j R0 T0 s0 s)

lemma MeasStrategy.measurableSet_tot (hS : MeasStrategy S) (K : ℕ) (t : Tot) :
    ∀ j, MeasurableSet {ω | tot S α K ω j = t} := by
  intro j
  induction j generalizing t with
  | zero =>
    by_cases h : (⟨0, 0, 0⟩ : Tot) = t
    · simp only [tot, h]; exact MeasurableSet.univ
    · simp only [tot, h]; exact MeasurableSet.empty
  | succ j ih =>
    have : {ω | tot S α K ω (j + 1) = t} = ⋃ t0 : Tot, ⋃ s : PState,
        ({ω | tot S α K ω j = t0} ∩ {ω | panelState S α j t0.R t0.T ω K = s}) ∩
          {_ω | (⟨t0.R + commits s.u, t0.V + s.v, t0.T + s.q⟩ : Tot) = t} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨tot S α K ω j, panelState S α j (tot S α K ω j).R (tot S α K ω j).T ω K,
          ⟨rfl, rfl⟩, ?_⟩
        rw [← h]; rfl
      · rintro ⟨t0, s, ⟨h0, h1⟩, h2⟩
        rw [← h2]
        show (⟨(tot S α K ω j).R + _, (tot S α K ω j).V + _, (tot S α K ω j).T + _⟩ : Tot) = _
        rw [h0, h1]
    rw [this]
    exact MeasurableSet.iUnion fun t0 => MeasurableSet.iUnion fun s =>
      ((ih t0).inter (hS.measurableSet_panelState j t0.R t0.T s K)).inter (MeasurableSet.const _)

/-- The realised false discovery proportion of the run is measurable. -/
theorem MeasStrategy.measurable_fdp (hS : MeasStrategy S) (K P : ℕ) :
    Measurable (fdp S α K P) := by
  let _ : MeasurableSpace Tot := ⊤
  have : DiscreteMeasurableSpace Tot := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hT : Measurable fun ω => tot S α K ω P :=
    measurable_to_countable' fun t => hS.measurableSet_tot K t P
  exact (Measurable.of_discrete (f := fun t : Tot => (t.V : ℝ) / max (t.R : ℝ) 1)).comp hT

end Formal.Stats.ELONDReuse.General
