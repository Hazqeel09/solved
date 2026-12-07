import Formal.Stats.ELONDReuse.ContinuumBellman
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Equal-mass partitions of atomless probability spaces (Sierpiński)

`Atomless μ`: every measurable set of positive measure has a measurable subset of strictly
intermediate measure. For a finite atomless measure, every measurable set `S` has measurable subsets
of every measure in `[0, μ S]` (`exists_subset_real`), and a probability space can be split into `N`
measurable sets of mass `1/N` (`exists_partition`, as a map `π : Ω → Fin N`).
Mathlib's `NoAtoms` only excludes atoms that are points and is not enough.
-/

namespace Formal.Stats.ELONDReuse.Continuum

open MeasureTheory Filter Topology

/-- No atoms in the measure-theoretic sense. -/
def Atomless {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ S, MeasurableSet S → μ S ≠ 0 → ∃ T, MeasurableSet T ∧ T ⊆ S ∧ μ T ≠ 0 ∧ μ T ≠ μ S

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

lemma real_pos_of_ne {S : Set Ω} (h : μ S ≠ 0) : 0 < μ.real S :=
  ENNReal.toReal_pos h (measure_ne_top μ S)

lemma half_subset (h : Atomless μ) {S : Set Ω} (hS : MeasurableSet S) (hpos : 0 < μ.real S) :
    ∃ T, MeasurableSet T ∧ T ⊆ S ∧ 0 < μ.real T ∧ μ.real T ≤ μ.real S / 2 := by
  have hne : μ S ≠ 0 := fun h0 => by simp [measureReal_def, h0] at hpos
  obtain ⟨U, hU, hUS, h1, h2⟩ := h S hS hne
  have hUr : 0 < μ.real U := real_pos_of_ne h1
  have hle : μ.real U ≤ μ.real S := measureReal_mono hUS
  have hlt : μ.real U < μ.real S := by
    refine lt_of_le_of_ne hle fun heq => h2 ?_
    have := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ U) (measure_ne_top μ S)).mp heq
    exact this
  have hdiff : μ.real (S \ U) = μ.real S - μ.real U := measureReal_diff hUS hU
  by_cases hh : μ.real U ≤ μ.real S / 2
  · exact ⟨U, hU, hUS, hUr, hh⟩
  · refine ⟨S \ U, hS.diff hU, Set.diff_subset, ?_, ?_⟩ <;> rw [hdiff] <;> linarith

lemma small_subset (h : Atomless μ) {S : Set Ω} (hS : MeasurableSet S) (hpos : 0 < μ.real S) :
    ∀ n : ℕ, ∃ T, MeasurableSet T ∧ T ⊆ S ∧ 0 < μ.real T ∧ μ.real T ≤ μ.real S / 2 ^ n := by
  intro n
  induction n with
  | zero => exact ⟨S, hS, le_rfl, hpos, by simp⟩
  | succ n ih =>
    obtain ⟨T, hT, hTS, hTpos, hTle⟩ := ih
    obtain ⟨U, hU, hUT, hUpos, hUle⟩ := half_subset h hT hTpos
    refine ⟨U, hU, hUT.trans hTS, hUpos, ?_⟩
    calc μ.real U ≤ μ.real T / 2 := hUle
      _ ≤ μ.real S / 2 ^ n / 2 := by linarith
      _ = μ.real S / 2 ^ (n + 1) := by rw [pow_succ]; field_simp

lemma exists_small (h : Atomless μ) {S : Set Ω} (hS : MeasurableSet S) (hpos : 0 < μ.real S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T, MeasurableSet T ∧ T ⊆ S ∧ 0 < μ.real T ∧ μ.real T ≤ ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (μ.real S / ε) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨T, hT, hTS, hTpos, hTle⟩ := small_subset h hS hpos n
  refine ⟨T, hT, hTS, hTpos, hTle.trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hn
  linarith

/-- One greedy step of the exhaustion. -/
lemma good_step {S : Set Ω} {c : ℝ} (hc : 0 ≤ c) (T : Set Ω) (hT : MeasurableSet T)
    (hTc : μ.real T ≤ c) :
    ∃ U, MeasurableSet U ∧ U ⊆ S \ T ∧ μ.real T + μ.real U ≤ c ∧
      ∀ V, MeasurableSet V → V ⊆ S \ T → μ.real T + μ.real V ≤ c → μ.real V ≤ 2 * μ.real U := by
  set A : Set ℝ := {x | ∃ V, MeasurableSet V ∧ V ⊆ S \ T ∧ μ.real T + μ.real V ≤ c ∧
    x = μ.real V} with hA
  have hne : A.Nonempty := ⟨0, ∅, MeasurableSet.empty, Set.empty_subset _, by simpa using hTc,
    by simp⟩
  have hbdd : BddAbove A := ⟨c, fun x ⟨V, _, _, hV, hx⟩ => by
    have : 0 ≤ μ.real T := measureReal_nonneg
    rw [hx]; linarith⟩
  by_cases hs : sSup A ≤ 0
  · refine ⟨∅, MeasurableSet.empty, Set.empty_subset _, by simpa using hTc, ?_⟩
    intro V hV hVS hVc
    have := le_csSup hbdd ⟨V, hV, hVS, hVc, rfl⟩
    simp only [measureReal_empty, mul_zero]
    linarith
  · push_neg at hs
    obtain ⟨x, ⟨U, hU, hUS, hUc, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hne (by linarith : sSup A / 2 < sSup A)
    refine ⟨U, hU, hUS, hUc, fun V hV hVS hVc => ?_⟩
    have := le_csSup hbdd ⟨V, hV, hVS, hVc, rfl⟩
    linarith

/-- Subsets of every real measure `c ∈ [0, μ S]`. -/
theorem exists_subset_real (h : Atomless μ) {S : Set Ω} (hS : MeasurableSet S) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ μ.real S) :
    ∃ T, MeasurableSet T ∧ T ⊆ S ∧ μ.real T = c := by
  let P : Set Ω → Prop := fun T => MeasurableSet T ∧ T ⊆ S ∧ μ.real T ≤ c
  have hex : ∀ T : {T // P T}, ∃ U, MeasurableSet U ∧ U ⊆ S \ T.1 ∧ μ.real T.1 + μ.real U ≤ c ∧
      ∀ V, MeasurableSet V → V ⊆ S \ T.1 → μ.real T.1 + μ.real V ≤ c → μ.real V ≤ 2 * μ.real U :=
    fun T => good_step hc0 T.1 T.2.1 T.2.2.2
  choose U hUm hUS hUc hUmax using hex
  let next : {T // P T} → {T // P T} := fun T =>
    ⟨T.1 ∪ U T, T.2.1.union (hUm T), Set.union_subset T.2.2.1 (hUS T |>.trans Set.diff_subset), by
      have hd : Disjoint T.1 (U T) := by
        rw [Set.disjoint_left]; intro x hx hxU; exact (hUS T hxU).2 hx
      rw [measureReal_union hd (hUm T)]
      exact hUc T⟩
  let seq : ℕ → {T // P T} := fun n => Nat.rec ⟨∅, MeasurableSet.empty, Set.empty_subset _,
    by simpa using hc0⟩ (fun _ x => next x) n
  have hseq : ∀ n, seq (n + 1) = next (seq n) := fun n => rfl
  have hmono : Monotone (fun n => (seq n).1) := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [hseq]; exact Set.subset_union_left
  set T : Set Ω := ⋃ n, (seq n).1 with hT
  have hTm : MeasurableSet T := MeasurableSet.iUnion fun n => (seq n).2.1
  have hTS : T ⊆ S := Set.iUnion_subset fun n => (seq n).2.2.1
  have hlim : Tendsto (fun n => μ.real (seq n).1) atTop (𝓝 (μ.real T)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ T)).comp (tendsto_measure_iUnion_atTop hmono)
  have hTc : μ.real T ≤ c := le_of_tendsto' hlim fun n => (seq n).2.2.2
  have hmono_real : ∀ n, μ.real (seq n).1 ≤ μ.real T := fun n =>
    measureReal_mono (Set.subset_iUnion (fun n => (seq n).1) n)
  by_cases hEq : μ.real T = c
  · exact ⟨T, hTm, hTS, hEq⟩
  · exfalso
    have hlt : μ.real T < c := lt_of_le_of_ne hTc hEq
    have hdiffpos : 0 < μ.real (S \ T) := by
      rw [measureReal_diff hTS hTm]; linarith
    obtain ⟨V, hVm, hVS, hVpos, hVle⟩ := exists_small h (hS.diff hTm) hdiffpos
      (by linarith : 0 < c - μ.real T)
    have hVn : ∀ n, μ.real V ≤ 2 * μ.real (U (seq n)) := fun n => by
      refine hUmax (seq n) V hVm ?_ ?_
      · intro x hx
        exact ⟨(hVS hx).1, fun hxn => (hVS hx).2 (Set.mem_iUnion.mpr ⟨n, hxn⟩)⟩
      · have := hmono_real n
        linarith
    have hd : ∀ n, μ.real (seq (n + 1)).1 - μ.real (seq n).1 = μ.real (U (seq n)) := by
      intro n
      rw [hseq]
      show μ.real ((seq n).1 ∪ U (seq n)) - _ = _
      have hdis : Disjoint (seq n).1 (U (seq n)) := by
        rw [Set.disjoint_left]; intro x hx hxU; exact (hUS (seq n) hxU).2 hx
      rw [measureReal_union hdis (hUm _)]; ring
    have hlim' : Tendsto (fun n => μ.real (seq (n + 1)).1 - μ.real (seq n).1) atTop (𝓝 0) := by
      have h1 := (tendsto_add_atTop_iff_nat (f := fun n => μ.real (seq n).1) 1).mpr hlim
      simpa using h1.sub hlim
    have hlim'' := hlim'.congr hd
    obtain ⟨n, hn⟩ := (hlim''.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < μ.real V / 2))).exists
    have := hVn n
    linarith

/-- `n ≤ N` disjoint measurable sets of mass `1/N`. -/
lemma pieces (h : Atomless μ) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) :
    ∀ n, n ≤ N → ∃ A : ℕ → Set Ω, (∀ i < n, MeasurableSet (A i) ∧ μ.real (A i) = 1 / N) ∧
      (∀ i j, i < n → j < n → i ≠ j → Disjoint (A i) (A j)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  intro n
  induction n with
  | zero => intro _; exact ⟨fun _ => ∅, fun i hi => absurd hi (by omega), fun i j hi => absurd hi (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨A, hAm, hAd⟩ := ih (by omega)
    set U : Set Ω := ⋃ i ∈ Finset.range n, A i with hU
    have hUm : MeasurableSet U :=
      Finset.measurableSet_biUnion _ fun i hi => (hAm i (Finset.mem_range.mp hi)).1
    have hUr : μ.real U = n * (1 / N) := by
      rw [hU, measureReal_biUnion_finset]
      · rw [Finset.sum_congr rfl fun i hi => (hAm i (Finset.mem_range.mp hi)).2]
        simp
      · intro i hi j hj hij
        exact hAd i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
      · intro i hi; exact (hAm i (Finset.mem_range.mp hi)).1
    have hRm : MeasurableSet Uᶜ := hUm.compl
    have hRr : μ.real Uᶜ = 1 - n * (1 / N) := by
      rw [probReal_compl_eq_one_sub hUm, hUr]
    have hle : 1 / (N : ℝ) ≤ μ.real Uᶜ := by
      rw [hRr]
      have : ((n : ℝ) + 1) ≤ N := by exact_mod_cast hn
      have h1 : (n : ℝ) * (1 / N) + 1 / N = ((n : ℝ) + 1) / N := by ring
      have h2 : ((n : ℝ) + 1) / N ≤ 1 := (div_le_one hNr).mpr this
      linarith
    obtain ⟨T, hTm, hTS, hTr⟩ := exists_subset_real h hRm (by positivity) hle
    refine ⟨fun i => if i = n then T else A i, ?_, ?_⟩
    · intro i hi
      by_cases hin : i = n
      · subst hin; simpa [hTr] using hTm
      · simp only [if_neg hin]; exact hAm i (by omega)
    · intro i j hi hj hij
      by_cases hin : i = n
      · subst hin
        simp only [if_pos rfl, if_neg (Ne.symm hij)]
        rw [Set.disjoint_left]
        intro x hxT hxA
        exact (hTS hxT) (Set.mem_biUnion (Finset.mem_range.mpr (by omega)) hxA)
      · by_cases hjn : j = n
        · subst hjn
          simp only [if_neg hin, if_pos rfl]
          rw [Set.disjoint_left]
          intro x hxA hxT
          exact (hTS hxT) (Set.mem_biUnion (Finset.mem_range.mpr (by omega)) hxA)
        · simp only [if_neg hin, if_neg hjn]
          exact hAd i j (by omega) (by omega) hij

/-- A probability space without atoms splits into `N` measurable sets of mass `1/N`. -/
theorem exists_partition (h : Atomless μ) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) :
    ∃ π : Ω → Fin N, Measurable π ∧ ∀ i, μ (π ⁻¹' {i}) = (N : ENNReal)⁻¹ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨A, hAm, hAd⟩ := pieces h hN N le_rfl
  set U : Set Ω := ⋃ i ∈ Finset.range N, A i with hU
  have hUm : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun i hi => (hAm i (Finset.mem_range.mp hi)).1
  have hUr : μ.real U = 1 := by
    rw [hU, measureReal_biUnion_finset]
    · rw [Finset.sum_congr rfl fun i hi => (hAm i (Finset.mem_range.mp hi)).2]
      simp
      field_simp
    · intro i hi j hj hij
      exact hAd i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    · intro i hi; exact (hAm i (Finset.mem_range.mp hi)).1
  have hW0 : μ Uᶜ = 0 := by
    have : μ.real Uᶜ = 0 := by rw [probReal_compl_eq_one_sub hUm, hUr]; ring
    have h2 := (ENNReal.toReal_eq_zero_iff _).mp this
    exact h2.resolve_right (measure_ne_top μ _)
  let B : Fin N → Set Ω := fun i => A i ∪ (if (i : ℕ) = 0 then Uᶜ else ∅)
  have hBm : ∀ i, MeasurableSet (B i) := fun i => by
    refine (hAm i i.2).1.union ?_
    split_ifs
    · exact hUm.compl
    · exact MeasurableSet.empty
  have hBd : ∀ i j : Fin N, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    have hA := hAd i j i.2 j.2 hne
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hxU : ∀ k : Fin N, x ∈ A k → x ∈ U := fun k hk =>
      Set.mem_biUnion (Finset.mem_range.mpr k.2) hk
    rcases hxi with hxi | hxi <;> rcases hxj with hxj | hxj
    · exact Set.disjoint_left.mp hA hxi hxj
    · split_ifs at hxj
      · exact hxj (hxU i hxi)
      · exact hxj
    · split_ifs at hxi
      · exact hxi (hxU j hxj)
      · exact hxi
    · split_ifs at hxi hxj
      · exact hne (by omega)
      · exact hxj
      · exact hxi
      · exact hxi
  have hBc : ∀ x, ∃ i : Fin N, x ∈ B i := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨⟨i, Finset.mem_range.mp hi⟩, Or.inl hxi⟩
    · exact ⟨⟨0, hN⟩, Or.inr (by simp [hx])⟩
  have hBr : ∀ i, μ (B i) = (N : ENNReal)⁻¹ := by
    intro i
    have hE0 : μ (if (i : ℕ) = 0 then Uᶜ else ∅) = 0 := by
      split_ifs
      · exact hW0
      · simp
    have h1 : μ (B i) = μ (A i) :=
      le_antisymm ((measure_union_le _ _).trans (by rw [hE0, add_zero]))
        (measure_mono Set.subset_union_left)
    have h2 : μ (A i) = ENNReal.ofReal (μ.real (A i)) := (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    rw [h1, h2, (hAm i i.2).2, one_div, ENNReal.ofReal_inv_of_pos hNr, ENNReal.ofReal_natCast]
  classical
  let π : Ω → Fin N := fun x => if hx : ∃ i, x ∈ B i then hx.choose else ⟨0, hN⟩
  have hπB : ∀ x, x ∈ B (π x) := by
    intro x
    simp only [π, dif_pos (hBc x)]
    exact (hBc x).choose_spec
  have hfib : ∀ i, π ⁻¹' {i} = B i := by
    intro i
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx; rw [← hx]; exact hπB x
    · intro hx
      by_contra hne
      exact Set.disjoint_left.mp (hBd _ _ hne) (hπB x) hx
  refine ⟨π, measurable_to_countable' fun i => ?_, fun i => ?_⟩
  · rw [hfib]; exact hBm i
  · rw [hfib]; exact hBr i

end
end Formal.Stats.ELONDReuse.Continuum
