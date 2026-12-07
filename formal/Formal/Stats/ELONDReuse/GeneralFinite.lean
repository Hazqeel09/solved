import Mathlib
import Formal.Stats.ELONDReuse.GeneralThms

/-!
# The finite theorems of `Formal.Stats.ELONDReuse` as corollaries of the general ones

* `run_agree`: the run of the general framework (`panelState`) and the finite run `runFrom` of
  `Formal.Stats.ELONDReuse` have the same commit count, null-commit count and query count, when
  the activity rule of the general run is "all earlier decisions of the finite stopping rule were
  `continue`" (`finActive`).
* `fdp_one_eq_panelFdp`: the general FDP after one panel equals `panelFdp`.
* `fdr_single_panel_of_general` (Theorem 1) and `fdr_retire_at_first_commit_of_general`
  (Corollary 1): the statements of `fdr_single_panel` and `fdr_retire_at_first_commit` on a finite
  weighted space follow from the general theorems for the finite measure `∑ p(ω) δ_ω`.
-/

open MeasureTheory Finset

namespace Formal.Stats.ELONDReuse.General

section Agree

variable {Ω : Type*}

/-- Backward form of the finite run: one more step after `m` steps. -/
lemma runFrom_succ_back (cont c nl : List Bool → Bool) :
    ∀ (m : ℕ) (u : List Bool) (v : ℕ),
      runFrom cont c nl (m + 1) u v =
        if cont (runFrom cont c nl m u v).1 = true then
          (c (runFrom cont c nl m u v).1 :: (runFrom cont c nl m u v).1,
            (runFrom cont c nl m u v).2 +
              if (c (runFrom cont c nl m u v).1 && nl (runFrom cont c nl m u v).1) = true
                then 1 else 0)
        else runFrom cont c nl m u v := by
  intro m
  induction m with
  | zero =>
    intro u v
    by_cases h : cont u = true <;> simp [runFrom, h]
  | succ m ih =>
    intro u v
    by_cases h : cont u = true
    · rw [show runFrom cont c nl (m + 1 + 1) u v =
          runFrom cont c nl (m + 1) (c u :: u) (v + if (c u && nl u) = true then 1 else 0) by
        simp [runFrom, h]]
      rw [show runFrom cont c nl (m + 1) u v =
          runFrom cont c nl m (c u :: u) (v + if (c u && nl u) = true then 1 else 0) by
        simp [runFrom, h]]
      exact ih _ _
    · simp [runFrom, h]

/-- Activity rule of the general run that reproduces a finite stopping rule `cont`: the node is
queried iff `cont` said "continue" at every earlier transcript of the path and at the node. -/
def finActive (cont : List Bool → Bool) (u : List Bool) : Bool :=
  decide (∀ x ∈ u.tails, cont x = true)

/-- The finite run `runFrom` with the commit rule of e-LOND at global offsets `R0`, `T0`. -/
noncomputable def finRun (α : ℝ) (R0 T0 : ℕ) (cont nl : List Bool → Bool) (e : List Bool → ℝ)
    (φf : List Bool → ℕ → ℝ) (m : ℕ) : List Bool × ℕ :=
  runFrom cont (fun u => commitB (lev α (R0 + commits u) (φf u (T0 + u.length))) (e u)) nl m [] 0

/-- Invariant behind `run_agree`. -/
lemma run_agree_aux (S : Strategy Ω) (α : ℝ) (j R0 T0 : ℕ) (ω : Ω)
    (cont nl : List Bool → Bool) (e : List Bool → ℝ) (φf : List Bool → ℕ → ℝ)
    (hact : ∀ u, S.act j u ω = finActive cont u) (hnl : ∀ u, S.nl j u ω = nl u)
    (hev : ∀ u, S.ev j u ω = e u) (hφ : ∀ u T, S.φ j u T ω = φf u T) (m : ℕ) :
    commits (panelState S α j R0 T0 ω m).u = commits (finRun α R0 T0 cont nl e φf m).1 ∧
      (panelState S α j R0 T0 ω m).v = (finRun α R0 T0 cont nl e φf m).2 ∧
      (panelState S α j R0 T0 ω m).q = (finRun α R0 T0 cont nl e φf m).1.length ∧
      (((panelState S α j R0 T0 ω m).u = (finRun α R0 T0 cont nl e φf m).1 ∧
          ∀ x ∈ (finRun α R0 T0 cont nl e φf m).1.tails, x ≠ (finRun α R0 T0 cont nl e φf m).1 →
            cont x = true) ∨
        (cont (finRun α R0 T0 cont nl e φf m).1 = false ∧
          (finRun α R0 T0 cont nl e φf m).1 ∈ (panelState S α j R0 T0 ω m).u.tails)) := by
  induction m with
  | zero =>
    simp [finRun, runFrom, panelState_zero]
  | succ m ih =>
    set c : List Bool → Bool := fun u =>
      commitB (lev α (R0 + commits u) (φf u (T0 + u.length))) (e u) with hc
    have hfr : ∀ n, finRun α R0 T0 cont nl e φf n = runFrom cont c nl n [] 0 := fun n => rfl
    rw [hfr] at ih
    rw [hfr, runFrom_succ_back, panelState_succ]
    set rr := runFrom cont c nl m [] 0 with hrr
    set s := panelState S α j R0 T0 ω m with hs
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hself : rr.1 ∈ rr.1.tails := (List.mem_tails _ _).mpr (List.suffix_refl _)
    rcases h4 with ⟨hu, hA⟩ | ⟨hdead, hmem⟩
    · by_cases hco : cont rr.1 = true
      · have hact2 : S.act j rr.1 ω = true := by
          rw [hact]
          simp only [finActive, decide_eq_true_eq]
          intro x hx
          by_cases hxe : x = rr.1
          · rw [hxe]; exact hco
          · exact hA x hx hxe
        have hact' : S.act j s.u ω = true := by rw [hu]; exact hact2
        have hbit : bitAt S α j R0 T0 ω s = c rr.1 := by
          unfold bitAt
          rw [hact', Bool.true_and, hev, hφ, hu, h3, hc]
        have hs' : stepP S α j R0 T0 ω s =
            ⟨c rr.1 :: rr.1, rr.1.length + 1,
              rr.2 + if (c rr.1 && nl rr.1) = true then 1 else 0⟩ := by
          unfold stepP
          rw [hbit, hact', hu, hnl, h2, h3]
          simp
        rw [if_pos hco, hs']
        refine ⟨?_, ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩
        · rfl
        · rfl
        · rfl
        · intro x hx hxne
          rw [List.tails_cons] at hx
          rcases List.mem_cons.mp hx with hx | hx
          · exact absurd hx hxne
          · by_cases hxe : x = rr.1
            · rw [hxe]; exact hco
            · exact hA x hx hxe
      · have hco' : cont rr.1 = false := by simpa using hco
        have hact2 : S.act j rr.1 ω = false := by
          rw [hact]
          simp only [finActive, decide_eq_false_iff_not, not_forall]
          exact ⟨rr.1, hself, by simp [hco']⟩
        have hact' : S.act j s.u ω = false := by rw [hu]; exact hact2
        have hbit : bitAt S α j R0 T0 ω s = false := by
          unfold bitAt; rw [hact']; rfl
        have hs' : stepP S α j R0 T0 ω s = ⟨false :: rr.1, rr.1.length, rr.2⟩ := by
          unfold stepP
          rw [hbit, hact', hu, h2, h3]
          simp
        rw [if_neg hco, hs']
        refine ⟨?_, ?_, ?_, Or.inr ⟨hco', ?_⟩⟩
        · show commits (false :: rr.1) = commits rr.1
          rw [commits_cons]; simp
        · rfl
        · rfl
        · show rr.1 ∈ (false :: rr.1).tails
          rw [List.tails_cons]
          exact List.mem_cons_of_mem _ hself
    · have hact' : S.act j s.u ω = false := by
        rw [hact]
        simp only [finActive, decide_eq_false_iff_not, not_forall]
        exact ⟨rr.1, hmem, by simp [hdead]⟩
      have hbit : bitAt S α j R0 T0 ω s = false := by
        unfold bitAt; rw [hact']; rfl
      have hco : ¬ cont rr.1 = true := by simp [hdead]
      have hs' : stepP S α j R0 T0 ω s = ⟨false :: s.u, rr.1.length, rr.2⟩ := by
        unfold stepP
        rw [hbit, hact', h2, h3]
        simp
      rw [if_neg hco, hs']
      refine ⟨?_, ?_, ?_, Or.inr ⟨hdead, ?_⟩⟩
      · show commits (false :: s.u) = commits rr.1
        rw [commits_cons]; simp [h1]
      · rfl
      · rfl
      · show rr.1 ∈ (false :: s.u).tails
        rw [List.tails_cons]
        exact List.mem_cons_of_mem _ hmem

/-- **Agreement of the runs.** Let the data of panel `j` of a general strategy be given by finite
data `(cont, nl, e, φf)` (activity `finActive cont`). Then after `m` steps the general panel state
has the commit count, the null-commit count and the query count of the finite run `runFrom` with
the commit rule `c u = commitB (lev α (R0 + r(u)) (φf u (T0 + |u|))) (e u)`. -/
theorem run_agree (S : Strategy Ω) (α : ℝ) (j R0 T0 : ℕ) (ω : Ω)
    (cont nl : List Bool → Bool) (e : List Bool → ℝ) (φf : List Bool → ℕ → ℝ)
    (hact : ∀ u, S.act j u ω = finActive cont u) (hnl : ∀ u, S.nl j u ω = nl u)
    (hev : ∀ u, S.ev j u ω = e u) (hφ : ∀ u T, S.φ j u T ω = φf u T) (m : ℕ) :
    commits (panelState S α j R0 T0 ω m).u = commits (finRun α R0 T0 cont nl e φf m).1 ∧
      (panelState S α j R0 T0 ω m).v = (finRun α R0 T0 cont nl e φf m).2 ∧
      (panelState S α j R0 T0 ω m).q = (finRun α R0 T0 cont nl e φf m).1.length := by
  obtain ⟨h1, h2, h3, -⟩ := run_agree_aux S α j R0 T0 ω cont nl e φf hact hnl hev hφ m
  exact ⟨h1, h2, h3⟩

end Agree
section SinglePanel

variable {Ω : Type*}

/-- The general strategy with the data of a finite single-panel analyst (`cont`, `nl`, `e`) and
level weights `g`. -/
def ofFinite (cont nl : List Bool → Bool) (e : List Bool → Ω → ℝ) (g : List Bool → ℝ) :
    Strategy Ω where
  ev := fun _ u ω => e u ω
  nl := fun _ u _ => nl u
  act := fun _ u _ => finActive cont u
  φ := fun _ u _ _ => g u

/-- The general run after one panel is the finite run `panelRun`. -/
theorem fdp_ofFinite_eq (α : ℝ) (K : ℕ) (cont nl : List Bool → Bool) (e : List Bool → Ω → ℝ)
    (g : List Bool → ℝ) (ω : Ω) :
    fdp (ofFinite cont nl e g) α K 1 ω = panelFdp α g K cont nl e ω := by
  obtain ⟨h1, h2, -⟩ := run_agree (ofFinite cont nl e g) α 0 0 0 ω cont nl (fun u => e u ω)
    (fun u _ => g u) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) K
  have hrun : finRun α 0 0 cont nl (fun u => e u ω) (fun u _ => g u) K =
      panelRun α g K cont nl e ω := by
    unfold finRun panelRun
    simp only [zero_add]
  rw [hrun] at h1 h2
  unfold fdp panelFdp
  show (((0 + (panelState (ofFinite cont nl e g) α 0 0 0 ω K).v : ℕ) : ℝ)) /
      max (((0 + commits (panelState (ofFinite cont nl e g) α 0 0 0 ω K).u : ℕ) : ℝ)) 1 = _
  rw [zero_add, zero_add, h1, h2]

variable [Fintype Ω]

/-- The finite measure `∑ p(ω) δ_ω` on a finite type with the discrete σ-algebra. -/
noncomputable def μp [MeasurableSpace Ω] (p : Ω → ℝ) : Measure Ω :=
  ∑ ω, ENNReal.ofReal (p ω) • Measure.dirac ω

lemma μp_singleton [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : Ω → ℝ) (x : Ω) :
    μp p {x} = ENNReal.ofReal (p x) := by
  classical
  unfold μp
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb
    rw [Measure.dirac_apply' _ (measurableSet_singleton x)]
    simp [Set.indicator, hb]
  · simp

instance [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : Ω → ℝ) : IsFiniteMeasure (μp p) := by
  refine ⟨?_⟩
  have : (μp p) Set.univ = ∑ x, (μp p) {x} := by
    rw [← measure_biUnion_finset (s := (Finset.univ : Finset Ω)) (f := fun x => ({x} : Set Ω))
      (fun a _ b _ hab => by simpa using hab) (fun x _ => measurableSet_singleton x)]
    congr 1
    ext x; simp
  rw [this]
  simp only [μp_singleton]
  exact ENNReal.sum_lt_top.mpr fun x _ => ENNReal.ofReal_lt_top

lemma integral_μp [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (f : Ω → ℝ) : ∫ ω, f ω ∂(μp p) = ∑ ω, p ω * f ω := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Measure.real, μp_singleton, ENNReal.toReal_ofReal (hp x)]

/-- A bound on the lower integral for `μp p` is a bound on the weighted sum. -/
lemma sum_le_of_lintegral [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂(μp p) ≤ ENNReal.ofReal c) :
    ∑ ω, p ω * f ω ≤ c := by
  rw [lintegral_fintype] at h
  simp only [μp_singleton] at h
  have h' : ∑ x, ENNReal.ofReal (f x) * ENNReal.ofReal (p x) = ENNReal.ofReal (∑ x, f x * p x) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hf x) (hp x))]
    exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_mul (hf x)).symm
  rw [h', ENNReal.ofReal_le_ofReal_iff hc] at h
  simpa [mul_comm] using h
  
/-- **Theorem 1 of `Formal.Stats.ELONDReuse` (`fdr_single_panel`) as a corollary of the general
theorem** `fdr_single_panel_lintegral`, applied to the finite measure `∑ p(ω) δ_ω`. -/
theorem fdr_single_panel_of_general (K : ℕ) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {α : ℝ} (hα : 0 < α) (g : List Bool → ℝ) (hg : ∀ u, 0 ≤ g u)
    (hgsum : ∑ t ∈ range K, ∑ u ∈ strs t, g u ≤ 1)
    (cont nl : List Bool → Bool) (e : List Bool → Ω → ℝ) (he : ∀ u ω, 0 ≤ e u ω)
    (hnull : ∀ u, nl u = true → ∑ ω, p ω * e u ω ≤ 1) :
    ∑ ω, p ω * panelFdp α g K cont nl e ω ≤ α * ∑ t ∈ range K, ∑ u ∈ strs t, g u ∧
      α * ∑ t ∈ range K, ∑ u ∈ strs t, g u ≤ α := by
  let _ : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hgs : 0 ≤ ∑ t ∈ range K, ∑ u ∈ strs t, g u :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun u _ => hg u
  obtain ⟨h1, h2⟩ := fdr_single_panel_lintegral (μ := μp p) (ofFinite cont nl e g) hα.le K g hg
    hgsum nl (fun _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun u _ ω => he u ω)
    (fun u _ hn => ⟨Integrable.of_finite, by
      rw [integral_μp p hp]; exact hnull u hn⟩)
  refine ⟨sum_le_of_lintegral p hp (fun ω => ?_) (mul_nonneg hα.le hgs) ?_, h2⟩
  · rw [← fdp_ofFinite_eq]; exact fdp_nonneg _ _ _ _ _
  · simpa only [fdp_ofFinite_eq] using h1

/-- **Corollary 1 of `Formal.Stats.ELONDReuse` (`fdr_retire_at_first_commit`) as a corollary of
the general theorem** `fdr_retire_at_first_commit_lintegral`. -/
theorem fdr_retire_at_first_commit_of_general (K : ℕ) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) {α : ℝ} (hα : 0 < α) (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t)
    (hγsum : ∑ t ∈ range K, γ (t + 1) ≤ 1)
    (nl : List Bool → Bool) (e : List Bool → Ω → ℝ) (he : ∀ u ω, 0 ≤ e u ω)
    (hnull : ∀ u, nl u = true → ∑ ω, p ω * e u ω ≤ 1) :
    ∑ ω, p ω * panelFdp α (fun u => if commits u = 0 then γ (u.length + 1) else 0) K
        (fun u => decide (commits u = 0)) nl e ω ≤ α * ∑ t ∈ range K, γ (t + 1) ∧
      α * ∑ t ∈ range K, γ (t + 1) ≤ α := by
  let _ : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hgs : 0 ≤ ∑ t ∈ range K, γ (t + 1) := Finset.sum_nonneg fun t _ => hγ _
  obtain ⟨h1, h2⟩ := fdr_retire_at_first_commit_lintegral (μ := μp p)
    (ofFinite (fun u => decide (commits u = 0)) nl e
      (fun u => if commits u = 0 then γ (u.length + 1) else 0)) hα.le K γ hγ hγsum nl
    (fun _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun u _ ω => he u ω)
    (fun u _ hn => ⟨Integrable.of_finite, by
      rw [integral_μp p hp]; exact hnull u hn⟩)
  refine ⟨sum_le_of_lintegral p hp (fun ω => ?_) (mul_nonneg hα.le hgs) ?_, h2⟩
  · rw [← fdp_ofFinite_eq]; exact fdp_nonneg _ _ _ _ _
  · simpa only [fdp_ofFinite_eq] using h1

end SinglePanel

section MultiPanel

variable {Ω : Type*}

/-- The general strategy on the sample space `List Ω` of all panel samples that is the finite
`Analyst` `A` with level factors `φ` (the history of panel `j` is `L.take j`, the sample of panel
`j` is `L[j]`; outside the list the e-variable is `0`). -/
noncomputable def ofAnalyst (A : Analyst Ω) (φ : List Ω → List Bool → ℕ → ℝ) :
    Strategy (List Ω) where
  ev := fun j u L => match L[j]? with
    | some ω => A.e (L.take j) u ω
    | none => 0
  nl := fun j u L => A.nul (L.take j) u
  act := fun j u L => finActive (A.cont (L.take j)) u
  φ := fun j u T L => φ (L.take j) u T

/-- **Agreement of the runs for several panels (Theorems 2 and D).** On every list `L` of panel
samples, the realised false discovery proportion of the general run `tot` for the strategy
`ofAnalyst A φ` equals the finite `fdp` of `Formal.Stats.ELONDReuse`, which in particular computes
the same global commit count `R`, null-commit count `V` and query count `T`. Hence the quantity
bounded by `fdr_control_panels` and `fdr_epoch_count_code` is the quantity bounded by
`fdr_panels_lintegral` and `fdr_epoch_count_code_lintegral` for the corresponding strategy. -/
theorem fdp_ofAnalyst_eq (A : Analyst Ω) (α : ℝ) (K : ℕ)
    (φ : List Ω → List Bool → ℕ → ℝ) (L : List Ω) :
    fdp (ofAnalyst A φ) α K L.length L = ELONDReuse.fdp A α K φ L := by
  have key : ∀ j, j ≤ L.length →
      ELONDReuse.proc A α K φ [] L 0 0 0 =
        ELONDReuse.proc A α K φ (L.take j) (L.drop j) (tot (ofAnalyst A φ) α K L j).R
          (tot (ofAnalyst A φ) α K L j).V (tot (ofAnalyst A φ) α K L j).T := by
    intro j
    induction j with
    | zero => intro _; simp [tot]
    | succ j ih =>
      intro hj
      have hjl : j < L.length := hj
      rw [ih hjl.le]
      have hd : L.drop j = L[j] :: L.drop (j + 1) := (List.drop_eq_getElem_cons hjl)
      have ht : L.take (j + 1) = L.take j ++ [L[j]] := by
        rw [List.take_succ, List.getElem?_eq_getElem hjl]; rfl
      rw [hd, ht]
      set t := tot (ofAnalyst A φ) α K L j with htdef
      have hget : L[j]? = some L[j] := List.getElem?_eq_getElem hjl
      obtain ⟨h1, h2, h3⟩ := run_agree (ofAnalyst A φ) α j t.R t.T L (A.cont (L.take j))
        (A.nul (L.take j)) (fun u => A.e (L.take j) u L[j]) (φ (L.take j))
        (fun u => rfl) (fun u => rfl)
        (fun u => by simp [ofAnalyst, hget]) (fun u T => rfl) K
      have hpo : ELONDReuse.panelOut A α K φ (L.take j) L[j] t.R t.T =
          finRun α t.R t.T (A.cont (L.take j)) (A.nul (L.take j))
            (fun u => A.e (L.take j) u L[j]) (φ (L.take j)) K := rfl
      rw [ELONDReuse.proc, hpo]
      have htot : tot (ofAnalyst A φ) α K L (j + 1) =
          ⟨t.R + commits (finRun α t.R t.T (A.cont (L.take j)) (A.nul (L.take j))
              (fun u => A.e (L.take j) u L[j]) (φ (L.take j)) K).1,
            t.V + (finRun α t.R t.T (A.cont (L.take j)) (A.nul (L.take j))
              (fun u => A.e (L.take j) u L[j]) (φ (L.take j)) K).2,
            t.T + (finRun α t.R t.T (A.cont (L.take j)) (A.nul (L.take j))
              (fun u => A.e (L.take j) u L[j]) (φ (L.take j)) K).1.length⟩ := by
        show (⟨t.R + commits (panelState (ofAnalyst A φ) α j t.R t.T L K).u,
          t.V + (panelState (ofAnalyst A φ) α j t.R t.T L K).v,
          t.T + (panelState (ofAnalyst A φ) α j t.R t.T L K).q⟩ : Tot) = _
        rw [h1, h2, h3]
      rw [htot]
  have := key L.length le_rfl
  rw [List.take_length, List.drop_length] at this
  unfold ELONDReuse.fdp fdp
  rw [this]
  rfl

end MultiPanel

end Formal.Stats.ELONDReuse.General
