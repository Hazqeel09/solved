import Mathlib
import Formal.Stats.OnlineELOND

/-!
# e-LOND on a reused panel: validity under adaptive queries with one-bit feedback

Formalization of the catalogue entry `elond-adaptive-reuse` (`results/elond-adaptive-reuse/PROOF.md`).

A panel is a finite probability space `(Ω, p)`; the analyst is deterministic (its internal
randomness is fixed) and its candidate at a query is a function of the transcript of earlier
commit bits (stored most recent bit first). The e-variable `e u` at transcript `u` is nonnegative
and, at a null node, has `∑ ω, p ω * e u ω ≤ 1`.

* `fdr_single_panel` (Theorem 1), `fdr_retire_at_first_commit` (Corollary 1) and
  `fdr_retire_via_elond` (Corollary 1 again, derived from `elond_online_fdr_control`);
* `fdr_control_panels` (Theorem 2) on the product space of independent panels, in a form where the
  level factor may be any `φ ≤ G h`; `fdr_control_panels_randomized` (averaging over the analyst's
  randomness); `fdr_epoch_count_code` (Theorem D) and the exact weight sums `epoch_budget_sum`,
  `count_code_depth_sum`, `count_code_tree_sum_le`, `bSymbolCountCode_depth_sum`;
* Result 3: `plain_worst_case` (the exact supremum of the FDR over all analysts is the Bellman
  value, attained) with `result3_table` and `result3_K7_exceeds`;
* Result 4: `result4_fdr` (exact closed form for the explicit analyst) with `result4_n10_K12`,
  `result4_K24`, `result4_budget_n14_K24`, `result4_n3_K4_alpha34`.

Credit: the exact weight sums (`epoch_budget_sum`, `bSymbolCountCode_depth_sum`) are ported from
`Arah.GateReuse` (`lean/Arah/GateReuse.lean` in the downstream `arah` repository); everything
else (the process model, the product-space independence argument, Results 3 and 4) is new here.
-/

open scoped BigOperators
open Finset

namespace Formal.Stats.ELONDReuse

/-! ### Transcripts -/

/-- Number of commits (ones) in a transcript. -/
def commits (u : List Bool) : ℕ := u.count true

@[simp] lemma commits_nil : commits [] = 0 := rfl

lemma commits_cons (b : Bool) (u : List Bool) :
    commits (b :: u) = commits u + if b then 1 else 0 := by
  cases b <;> simp [commits]

/-- All bit strings of length `t`. -/
def strs : ℕ → Finset (List Bool)
  | 0 => {[]}
  | t + 1 => (strs t).image (List.cons true) ∪ (strs t).image (List.cons false)

lemma mem_strs : ∀ {t : ℕ} {u : List Bool}, u ∈ strs t ↔ u.length = t := by
  intro t
  induction t with
  | zero => intro u; simp [strs]
  | succ t ih =>
    intro u
    cases u with
    | nil => simp [strs]
    | cons b l =>
      cases b <;> simp [strs, ih]

lemma sum_strs_succ (t : ℕ) (f : List Bool → ℝ) :
    ∑ u ∈ strs (t + 1), f u = ∑ u ∈ strs t, f (true :: u) + ∑ u ∈ strs t, f (false :: u) := by
  have hdisj : Disjoint ((strs t).image (List.cons true)) ((strs t).image (List.cons false)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_image] at ha hb
    obtain ⟨x, _, rfl⟩ := ha
    obtain ⟨y, _, hy⟩ := hb
    simp at hy
  rw [strs, Finset.sum_union hdisj,
    Finset.sum_image (fun x _ y _ h => by simpa using h),
    Finset.sum_image (fun x _ y _ h => by simpa using h)]

/-- The number of bit strings of length `t` with `r` ones is `C(t, r)`, in weighted form. -/
lemma sum_strs_commits (t : ℕ) :
    ∀ f : ℕ → ℝ, ∑ u ∈ strs t, f (commits u) = ∑ r ∈ range (t + 1), (t.choose r : ℝ) * f r := by
  induction t with
  | zero => intro f; simp [strs]
  | succ t ih =>
    intro f
    rw [sum_strs_succ]
    simp only [commits_cons, ite_true, Bool.false_eq_true, ite_false, add_zero]
    rw [ih (fun r => f (r + 1)), ih f]
    rw [Finset.sum_range_succ' (fun r => ((t + 1).choose r : ℝ) * f r)]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [Finset.sum_range_succ' (fun r => (t.choose r : ℝ) * f r) t]
    rw [Finset.sum_range_succ (fun r => (t.choose (r + 1) : ℝ) * f (r + 1)) t]
    simp [Nat.choose_succ_self]
    ring

/-! ### Exact weight sums (Theorem D, "check of the proof"; Result 7) -/

/-- Epoch budget `G_j = 1/((j+1)(j+2))` for the 0-based panel index `j` (so `G = 1/(j'(j'+1))`
for the 1-based index `j' = j + 1`). Ported from `Arah.GateReuse.epochBudget`. -/
noncomputable def epochBudget (j : ℕ) : ℝ := 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))

/-- Telescoping sum `∑_{j<P} 1/((j+1)(j+2)) = 1 - 1/(P+1)` (ported from `Arah.GateReuse`). -/
theorem epoch_budget_sum (P : ℕ) :
    ∑ j ∈ range P, epochBudget j = 1 - 1 / ((P : ℝ) + 1) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Finset.sum_range_succ, ih]
    unfold epochBudget
    push_cast
    have h1 : (P : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (P : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

/-- Count-code weight `w(r)/C(d, r)` with `w(r) = 1/((r+1)(r+2))`. -/
noncomputable def countCode (d r : ℕ) : ℝ :=
  1 / (((r : ℝ) + 1) * ((r : ℝ) + 2) * (d.choose r : ℝ))

lemma countCode_nonneg (d r : ℕ) : 0 ≤ countCode d r := by
  unfold countCode; positivity

/-- Exact depth sum: over the `2^d` transcripts of length `d`, `∑ w(r(u))/C(d, r(u)) = 1 - 1/(d+2)`
(PROOF.md, Result 7). -/
theorem count_code_depth_sum (d : ℕ) :
    ∑ u ∈ strs d, countCode d (commits u) = 1 - 1 / ((d : ℝ) + 2) := by
  rw [sum_strs_commits d (countCode d)]
  have : ∀ r ∈ range (d + 1), (d.choose r : ℝ) * countCode d r = epochBudget r := by
    intro r hr
    have hle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hc : (d.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hle).ne'
    unfold countCode epochBudget
    have h1 : (r : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (r : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl this, epoch_budget_sum (d + 1)]
  push_cast
  ring

/-- Tree weight `h(u) = γ_{|u|+1} w(r(u)) / C(|u|, r(u))` of Theorem D (`γ t` is `γ_t`, `t ≥ 1`). -/
noncomputable def countH (γ : ℕ → ℝ) (u : List Bool) : ℝ :=
  γ (u.length + 1) * countCode u.length (commits u)

/-- The count-code tree sum over all transcripts of length `< K` is at most `∑_{t ≤ K} γ_t`
(hence at most `1`). -/
theorem count_code_tree_sum_le (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (K : ℕ) :
    ∑ t ∈ range K, ∑ u ∈ strs t, countH γ u ≤ ∑ t ∈ range K, γ (t + 1) := by
  refine Finset.sum_le_sum fun t _ => ?_
  have : ∑ u ∈ strs t, countH γ u = γ (t + 1) * (1 - 1 / ((t : ℝ) + 2)) := by
    rw [← count_code_depth_sum t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    unfold countH
    rw [mem_strs.mp hu]
  rw [this]
  have : 0 ≤ 1 / ((t : ℝ) + 2) := by positivity
  nlinarith [hγ (t + 1)]

/-- The number of non-zero symbols of a `B`-symbol transcript. -/
def nonzeroCount {d B : ℕ} (u : Fin d → Fin B) : ℕ :=
  (univ.filter (fun i => (u i).val ≠ 0)).card

/-- `B`-symbol count-code weight `w(r)/(C(d, r) (B-1)^r)`. -/
noncomputable def bSymbolCountCode (B d r : ℕ) : ℝ :=
  1 / (((r : ℝ) + 1) * ((r : ℝ) + 2) * ((d.choose r : ℝ) * (((B - 1 : ℕ) : ℝ) ^ r)))

private lemma nonzeroCount_cons {d B : ℕ} (a : Fin B) (v : Fin d → Fin B) :
    nonzeroCount (Fin.cons a v : Fin (d + 1) → Fin B) =
      nonzeroCount v + if a.val ≠ 0 then 1 else 0 := by
  unfold nonzeroCount
  rw [Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_succ (f := fun i : Fin (d + 1) =>
      if ((Fin.cons a v : Fin (d + 1) → Fin B) i).val ≠ 0 then 1 else 0)]
  simp only [Fin.cons_zero, Fin.cons_succ]
  omega

/-- Ported from `Arah.GateReuse.card_bSymbol_nonzeroCount`: the number of `B`-symbol transcripts of
length `d` with `r` non-zero symbols is `C(d, r) (B-1)^r`. -/
private lemma card_bSymbol_nonzeroCount (B : ℕ) (hB : 1 ≤ B) :
    ∀ d r : ℕ,
      (univ.filter (fun u : Fin d → Fin B => nonzeroCount u = r)).card =
        Nat.choose d r * (B - 1) ^ r := by
  intro d
  induction d with
  | zero =>
    intro r
    cases r with
    | zero =>
      have : univ.filter (fun u : Fin 0 → Fin B => nonzeroCount u = 0) = univ := by
        ext u; simp [nonzeroCount]
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp
    | succ r =>
      have : univ.filter (fun u : Fin 0 → Fin B => nonzeroCount u = r + 1) = ∅ := by
        ext u; simp [nonzeroCount]
      rw [this]
      simp
  | succ d ih =>
    intro r
    have hsplit :
        (univ.filter (fun u : Fin (d + 1) → Fin B => nonzeroCount u = r)).card =
          ∑ a : Fin B,
            (univ.filter (fun v : Fin d → Fin B =>
              nonzeroCount v + (if a.val ≠ 0 then 1 else 0) = r)).card := by
      have heq :
          (univ.filter (fun u : Fin (d + 1) → Fin B => nonzeroCount u = r)).card =
            (univ.filter (fun p : Fin B × (Fin d → Fin B) =>
              nonzeroCount p.2 + (if p.1.val ≠ 0 then 1 else 0) = r)).card := by
        refine Finset.card_bij (fun u _ => (u 0, Fin.tail u)) ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_filter] at hu ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hcons : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
          have hnc := nonzeroCount_cons (u 0) (Fin.tail u)
          rw [hcons] at hnc
          rw [← hnc]
          exact hu.2
        · intro u₁ _ u₂ _ h
          have h0 : u₁ 0 = u₂ 0 := congrArg Prod.fst h
          have ht : Fin.tail u₁ = Fin.tail u₂ := congrArg Prod.snd h
          rw [← Fin.cons_self_tail u₁, ← Fin.cons_self_tail u₂, h0, ht]
        · intro p hp
          rw [Finset.mem_filter] at hp
          refine ⟨Fin.cons p.1 p.2, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [nonzeroCount_cons]
            exact hp.2
          · ext <;> simp
      rw [heq]
      have hfib :
          (univ.filter (fun p : Fin B × (Fin d → Fin B) =>
              nonzeroCount p.2 + (if p.1.val ≠ 0 then 1 else 0) = r)).card =
            ∑ a : Fin B,
              (univ.filter (fun p : Fin B × (Fin d → Fin B) =>
                p.1 = a ∧ nonzeroCount p.2 + (if p.1.val ≠ 0 then 1 else 0) = r)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
          (t := (univ : Finset (Fin B))) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp [and_comm]
      rw [hfib]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, by simpa [hp.2.1] using hp.2.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        rw [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.1.trans hp₂.2.1.symm) h
      · intro v hv
        rw [Finset.mem_filter] at hv
        exact ⟨(a, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hv.2⟩, rfl⟩
    rw [hsplit]
    have hzero : (univ.filter (fun a : Fin B => a.val = 0)).card = 1 := by
      have : univ.filter (fun a : Fin B => a.val = 0) = {⟨0, hB⟩} := by
        ext a; simp [Fin.ext_iff]
      rw [this, Finset.card_singleton]
    have hnz : (univ.filter (fun a : Fin B => a.val ≠ 0)).card = B - 1 := by
      have hdisj : Disjoint (univ.filter (fun a : Fin B => a.val = 0))
          (univ.filter (fun a : Fin B => a.val ≠ 0)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : univ.filter (fun a : Fin B => a.val = 0) ∪
          univ.filter (fun a : Fin B => a.val ≠ 0) = (univ : Finset (Fin B)) := by
        ext a; simp [em]
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin, hzero] at htot
      omega
    cases r with
    | zero =>
      have hsum :
          ∑ a : Fin B,
              (univ.filter (fun v : Fin d → Fin B =>
                nonzeroCount v + (if a.val ≠ 0 then 1 else 0) = 0)).card =
            ∑ a : Fin B, if a.val = 0 then Nat.choose d 0 * (B - 1) ^ 0 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a.val = 0
        · simp [ha, ih 0]
        · simp [ha]
      rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        hzero]
      simp
    | succ r =>
      have hsum :
          ∑ a : Fin B,
              (univ.filter (fun v : Fin d → Fin B =>
                nonzeroCount v + (if a.val ≠ 0 then 1 else 0) = r + 1)).card =
            ∑ a : Fin B,
              if a.val = 0 then Nat.choose d (r + 1) * (B - 1) ^ (r + 1)
              else Nat.choose d r * (B - 1) ^ r := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a.val = 0
        · simp [ha, ih (r + 1)]
        · simp [ha, ih r]
      rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        hzero, hnz, Nat.choose_succ_succ]
      ring

/-- `B`-symbol version of the depth sum (`B ≥ 2`; PROOF.md, Theorem D, `B`-symbol feedback):
`∑_{u : Fin d → Fin B} w(r(u))/(C(d, r(u)) (B-1)^r(u)) = 1 - 1/(d+2)`, `r` the number of non-zero
symbols. Ported from `Arah.GateReuse.count_code_b_symbol_depth_sum`. -/
theorem bSymbolCountCode_depth_sum (B : ℕ) (hB : 2 ≤ B) (d : ℕ) :
    ∑ u : Fin d → Fin B, bSymbolCountCode B d (nonzeroCount u) = 1 - 1 / ((d : ℝ) + 2) := by
  have hmaps : ∀ u ∈ (univ : Finset (Fin d → Fin B)), nonzeroCount u ∈ range (d + 1) := by
    intro u _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (by
      calc nonzeroCount u ≤ (univ : Finset (Fin d)).card := Finset.card_filter_le _ _
        _ = d := Finset.card_fin d)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ r ∈ range (d + 1),
      ∑ u ∈ univ.filter (fun u : Fin d → Fin B => nonzeroCount u = r),
          bSymbolCountCode B d (nonzeroCount u) = epochBudget r := by
    intro r hr
    have hle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hchoose : (Nat.choose d r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hle).ne'
    have hpow : (((B - 1 : ℕ) : ℝ) ^ r) ≠ 0 := by
      have hpos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < B - 1 by omega)
      exact (pow_pos hpos r).ne'
    calc
      ∑ u ∈ univ.filter (fun u : Fin d → Fin B => nonzeroCount u = r),
            bSymbolCountCode B d (nonzeroCount u)
          = ∑ _u ∈ univ.filter (fun u : Fin d → Fin B => nonzeroCount u = r),
              bSymbolCountCode B d r :=
            Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
      _ = ((univ.filter (fun u : Fin d → Fin B => nonzeroCount u = r)).card : ℝ) *
            bSymbolCountCode B d r := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Nat.choose d r * (B - 1) ^ r : ℕ) : ℝ) * bSymbolCountCode B d r := by
            rw [card_bSymbol_nonzeroCount B (by omega) d r]
      _ = epochBudget r := by
            unfold bSymbolCountCode epochBudget
            push_cast
            have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
            have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
            field_simp
  rw [Finset.sum_congr rfl hterm, epoch_budget_sum (d + 1)]
  push_cast
  ring


/-! ### The e-LOND controller and the within-panel run -/

/-- e-LOND level `min(1, α (R + 1) g)` for a query made after `R` commits. -/
noncomputable def lev (α : ℝ) (R : ℕ) (g : ℝ) : ℝ := min 1 (α * ((R : ℝ) + 1) * g)

/-- A query commits iff its level is positive and its e-value reaches `1/level`. -/
noncomputable def commitB (a e : ℝ) : Bool := decide (0 < a ∧ 1 / a ≤ e)

lemma commitB_spec {a e : ℝ} (h : commitB a e = true) : 0 < a ∧ 1 ≤ a * e := by
  unfold commitB at h
  have h' := of_decide_eq_true h
  refine ⟨h'.1, ?_⟩
  have := h'.2
  rw [div_le_iff₀ h'.1] at this
  linarith

/-- A commit at level `lev α R φ` with `φ ≤ x` gives `1 ≤ (R + 1) (α x e)` (the Markov step). -/
lemma commit_bound {α : ℝ} (hα : 0 ≤ α) {R : ℕ} {φ x e : ℝ} (he : 0 ≤ e) (hφ : φ ≤ x)
    (h : commitB (lev α R φ) e = true) : 1 ≤ ((R : ℝ) + 1) * (α * x * e) := by
  obtain ⟨_, h2⟩ := commitB_spec h
  have hl : lev α R φ ≤ α * ((R : ℝ) + 1) * x := by
    refine (min_le_right _ _).trans ?_
    exact mul_le_mul_of_nonneg_left hφ (by positivity)
  have := mul_le_mul_of_nonneg_right hl he
  nlinarith

/-- Within-panel run. State: transcript `u` (most recent bit first) and the number `v` of commits
at null nodes. `cont u` is the analyst's decision to keep querying this panel, `c u` the commit
decision of the query at node `u`, `nl u` whether node `u` is null. At most `m` queries. -/
def runFrom (cont c nl : List Bool → Bool) : ℕ → List Bool → ℕ → List Bool × ℕ
  | 0, u, v => (u, v)
  | m + 1, u, v =>
    if cont u = true then
      runFrom cont c nl m (c u :: u) (v + if (c u && nl u) = true then 1 else 0)
    else (u, v)

lemma runFrom_commits_ge (cont c nl : List Bool → Bool) :
    ∀ (m : ℕ) (u : List Bool) (v : ℕ), commits u ≤ commits (runFrom cont c nl m u v).1 := by
  intro m
  induction m with
  | zero => intro u v; simp [runFrom]
  | succ m ih =>
    intro u v
    by_cases hcont : cont u = true
    · have hrun : runFrom cont c nl (m + 1) u v =
          runFrom cont c nl m (c u :: u) (v + if (c u && nl u) = true then 1 else 0) := by
        simp [runFrom, hcont]
      rw [hrun]
      refine le_trans ?_ (ih _ _)
      rw [commits_cons]; omega
    · have hrun : runFrom cont c nl (m + 1) u v = (u, v) := by simp [runFrom, hcont]
      rw [hrun]

lemma sum_strs_nonneg {f : List Bool → ℝ} (hf : ∀ w, 0 ≤ f w) (T : Finset ℕ) :
    0 ≤ ∑ t ∈ T, ∑ w ∈ strs t, f w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun w _ => hf w

/-- **Panel lemma** (the Markov step of Theorems 1 and 2, with the cancellation of the factor
`r + 1`): along a run, the number of null commits is at most `(R₀ + r_final)` times the sum of the
node weights `d` over all null nodes of the tree, whenever a null commit at `u` forces
`1 ≤ (R₀ + r(u) + 1) d(u)`. -/
theorem runFrom_bound (cont c nl : List Bool → Bool) (R0 : ℝ) (hR0 : 0 ≤ R0)
    (d : List Bool → ℝ) (hd : ∀ u, 0 ≤ d u)
    (hc : ∀ u, c u = true → nl u = true → 1 ≤ (R0 + (commits u : ℝ) + 1) * d u) :
    ∀ (m : ℕ) (u : List Bool) (v : ℕ),
      ((runFrom cont c nl m u v).2 : ℝ) ≤ v +
        (R0 + (commits (runFrom cont c nl m u v).1 : ℝ)) *
          ∑ t ∈ Ico u.length (u.length + m), ∑ w ∈ strs t, (if nl w = true then d w else 0) := by
  have hdn : ∀ w, 0 ≤ (if nl w = true then d w else 0) := fun w => by
    split_ifs
    · exact hd w
    · exact le_rfl
  intro m
  induction m with
  | zero => intro u v; simp [runFrom]
  | succ m ih =>
    intro u v
    by_cases hcont : cont u = true
    · have hrun : runFrom cont c nl (m + 1) u v =
          runFrom cont c nl m (c u :: u) (v + if (c u && nl u) = true then 1 else 0) := by
        simp [runFrom, hcont]
      rw [hrun]
      have h1 := ih (c u :: u) (v + if (c u && nl u) = true then 1 else 0)
      set res := runFrom cont c nl m (c u :: u) (v + if (c u && nl u) = true then 1 else 0)
        with hres
      have hge : commits (c u :: u) ≤ commits res.1 := runFrom_commits_ge cont c nl m _ _
      simp only [List.length_cons] at h1
      have hsplit : ∑ t ∈ Ico u.length (u.length + (m + 1)), ∑ w ∈ strs t,
            (if nl w = true then d w else 0) =
          (∑ w ∈ strs u.length, (if nl w = true then d w else 0)) +
            ∑ t ∈ Ico (u.length + 1) (u.length + 1 + m), ∑ w ∈ strs t,
              (if nl w = true then d w else 0) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega),
          show u.length + (m + 1) = u.length + 1 + m by omega]
      rw [hsplit]
      set S' := ∑ t ∈ Ico (u.length + 1) (u.length + 1 + m), ∑ w ∈ strs t,
              (if nl w = true then d w else 0) with hS'
      have hS'0 : 0 ≤ S' := sum_strs_nonneg hdn _
      set D := ∑ w ∈ strs u.length, (if nl w = true then d w else 0) with hD
      have hD0 : 0 ≤ D := Finset.sum_nonneg fun w _ => hdn w
      have hX : 0 ≤ R0 + (commits res.1 : ℝ) := by positivity
      by_cases hb : (c u && nl u) = true
      · have hcu : c u = true := by simpa using (Bool.and_eq_true_iff.mp hb).1
        have hnu : nl u = true := (Bool.and_eq_true_iff.mp hb).2
        simp only [hb, ↓reduceIte] at h1
        have hge' : commits u + 1 ≤ commits res.1 := by
          have := hge; rw [commits_cons, hcu] at this; simpa using this
        have hgeR : R0 + (commits u : ℝ) + 1 ≤ R0 + (commits res.1 : ℝ) := by
          have : ((commits u + 1 : ℕ) : ℝ) ≤ (commits res.1 : ℝ) := by exact_mod_cast hge'
          push_cast at this; linarith
        have hdu : d u ≤ D := by
          have hmem : u ∈ strs u.length := mem_strs.mpr rfl
          calc d u = (if nl u = true then d u else 0) := by simp [hnu]
            _ ≤ D := Finset.single_le_sum (f := fun w => if nl w = true then d w else 0)
                (fun w _ => hdn w) hmem
        have h1d := hc u hcu hnu
        have : 1 ≤ (R0 + (commits res.1 : ℝ)) * D := by
          calc (1 : ℝ) ≤ (R0 + (commits u : ℝ) + 1) * d u := h1d
            _ ≤ (R0 + (commits res.1 : ℝ)) * D :=
                mul_le_mul hgeR hdu (hd u) hX
        push_cast at h1 ⊢
        nlinarith
      · have h0 : (if (c u && nl u) = true then 1 else 0) = 0 := by simp [hb]
        rw [h0] at h1
        simp only [add_zero] at h1
        have : 0 ≤ (R0 + (commits res.1 : ℝ)) * D := mul_nonneg hX hD0
        nlinarith
    · have hrun : runFrom cont c nl (m + 1) u v = (u, v) := by simp [runFrom, hcont]
      rw [hrun]
      simp only
      have : 0 ≤ (R0 + (commits u : ℝ)) *
          ∑ t ∈ Ico u.length (u.length + (m + 1)), ∑ w ∈ strs t,
            (if nl w = true then d w else 0) :=
        mul_nonneg (by positivity) (sum_strs_nonneg hdn _)
      linarith

/-- `∑_ω p ω ∑_{t ∈ T} ∑_{w ∈ strs t} F w ω = ∑_{t ∈ T} ∑_{w ∈ strs t} ∑_ω p ω F w ω`. -/
lemma sum_swap_tree {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (T : Finset ℕ) (F : List Bool → Ω → ℝ) :
    ∑ ω, p ω * ∑ t ∈ T, ∑ w ∈ strs t, F w ω = ∑ t ∈ T, ∑ w ∈ strs t, ∑ ω, p ω * F w ω := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]

/-! ### Theorem 1: one panel, transcript-discounted levels -/

/-- The run of a deterministic analyst on one panel at outcome `ω` with transcript weights `g`:
level `min(1, α (r(u) + 1) g(u))` at node `u`, at most `K` queries, stopping rule `cont`. Returns
the final transcript and the number of null commits. -/
noncomputable def panelRun {Ω : Type*} (α : ℝ) (g : List Bool → ℝ) (K : ℕ)
    (cont nl : List Bool → Bool) (e : List Bool → Ω → ℝ) (ω : Ω) : List Bool × ℕ :=
  runFrom cont (fun u => commitB (lev α (commits u) (g u)) (e u ω)) nl K [] 0

/-- Realised false discovery proportion `V / max(R_T, 1)` of `panelRun`. -/
noncomputable def panelFdp {Ω : Type*} (α : ℝ) (g : List Bool → ℝ) (K : ℕ)
    (cont nl : List Bool → Bool) (e : List Bool → Ω → ℝ) (ω : Ω) : ℝ :=
  ((panelRun α g K cont nl e ω).2 : ℝ) /
    max ((commits (panelRun α g K cont nl e ω).1 : ℝ)) 1

/-- Pointwise bound of Theorem 1: `FDP ≤ α ∑_{u null} g(u) e_u(ω)` (sum over the whole tree). -/
theorem panelFdp_le {Ω : Type*} {α : ℝ} (hα : 0 < α) (g : List Bool → ℝ) (hg : ∀ u, 0 ≤ g u)
    (K : ℕ) (cont nl : List Bool → Bool) (e : List Bool → Ω → ℝ) (he : ∀ u ω, 0 ≤ e u ω)
    (ω : Ω) :
    panelFdp α g K cont nl e ω ≤
      α * ∑ t ∈ range K, ∑ w ∈ strs t, (if nl w = true then g w * e w ω else 0) := by
  have hb := runFrom_bound cont (fun u => commitB (lev α (commits u) (g u)) (e u ω)) nl 0 le_rfl
    (fun w => α * g w * e w ω) (fun w => mul_nonneg (mul_nonneg hα.le (hg w)) (he w ω))
    (fun u hcu _ => by
      have := commit_bound (α := α) hα.le (R := commits u) (φ := g u) (x := g u) (he u ω) le_rfl hcu
      simpa using this) K [] 0
  unfold panelFdp panelRun
  simp only [List.length_nil, zero_add, Nat.cast_zero] at hb ⊢
  rw [← Finset.range_eq_Ico] at hb
  set res := runFrom cont (fun u => commitB (lev α (commits u) (g u)) (e u ω)) nl K [] 0
  have hsum : ∑ t ∈ range K, ∑ w ∈ strs t,
        (if nl w = true then α * g w * e w ω else 0) =
      α * ∑ t ∈ range K, ∑ w ∈ strs t, (if nl w = true then g w * e w ω else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  rw [hsum] at hb
  have hS : 0 ≤ α * ∑ t ∈ range K, ∑ w ∈ strs t, (if nl w = true then g w * e w ω else 0) := by
    refine mul_nonneg hα.le (sum_strs_nonneg (fun w => ?_) _)
    split_ifs
    · exact mul_nonneg (hg w) (he w ω)
    · exact le_rfl
  rw [div_le_iff₀ (lt_max_of_lt_right one_pos)]
  calc (res.2 : ℝ) ≤ (commits res.1 : ℝ) *
        (α * ∑ t ∈ range K, ∑ w ∈ strs t, (if nl w = true then g w * e w ω else 0)) := hb
    _ = _ := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hS

/-- **Theorem 1 (transcript-discounted levels, one panel; PROOF.md Result 1).**
On a finite probability space `(Ω, p)` (`p ≥ 0`), let `g ≥ 0` be a weight on bit strings with
`∑_{|u| < K} g(u) ≤ 1` (finite horizon `K`; any `K` for the infinite-tree case), `α > 0`, and let
the analyst be arbitrary: `e u ≥ 0` is its e-variable at transcript `u`, `nl u` says whether node
`u` is null, and `∑ p e_u ≤ 1` at each null node (the unconditional bound only), `cont` is any
stopping rule on transcripts. With levels `min(1, α (r(u) + 1) g(u))` the FDR obeys
`FDR ≤ α ∑_u g(u) ≤ α`. A stopping time of the transcript is a special case of `cont` (on a
finite space every almost-surely finite stopping time is bounded by some `K`). -/
theorem fdr_single_panel {Ω : Type*} [Fintype Ω] (K : ℕ) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {α : ℝ} (hα : 0 < α) (g : List Bool → ℝ) (hg : ∀ u, 0 ≤ g u)
    (hgsum : ∑ t ∈ range K, ∑ u ∈ strs t, g u ≤ 1)
    (cont nl : List Bool → Bool) (e : List Bool → Ω → ℝ) (he : ∀ u ω, 0 ≤ e u ω)
    (hnull : ∀ u, nl u = true → ∑ ω, p ω * e u ω ≤ 1) :
    ∑ ω, p ω * panelFdp α g K cont nl e ω ≤ α * ∑ t ∈ range K, ∑ u ∈ strs t, g u ∧
      α * ∑ t ∈ range K, ∑ u ∈ strs t, g u ≤ α := by
  constructor
  · calc ∑ ω, p ω * panelFdp α g K cont nl e ω
        ≤ ∑ ω, p ω * (α * ∑ t ∈ range K, ∑ w ∈ strs t,
            (if nl w = true then g w * e w ω else 0)) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (panelFdp_le hα g hg K cont nl e he ω) (hp ω)
      _ = α * ∑ t ∈ range K, ∑ w ∈ strs t, ∑ ω, p ω *
            (if nl w = true then g w * e w ω else 0) := by
          rw [← sum_swap_tree p (range K) (fun w ω => if nl w = true then g w * e w ω else 0),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ α * ∑ t ∈ range K, ∑ u ∈ strs t, g u := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
            Finset.sum_le_sum fun w _ => ?_) hα.le
          by_cases hw : nl w = true
          · simp only [hw, ↓reduceIte]
            calc ∑ ω, p ω * (g w * e w ω) = g w * ∑ ω, p ω * e w ω := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
              _ ≤ g w * 1 := mul_le_mul_of_nonneg_left (hnull w hw) (hg w)
              _ = g w := mul_one _
          · simp [hw, hg w]
  · nlinarith

/-- The level function of the first-commit retirement rule is the plain e-LOND level: at a node
`0^d` (the only nodes reached) the level of `g(u) = γ_{d+1}` is `min(1, α γ_{d+1})`. -/
lemma retire_level (α : ℝ) (γ : ℕ → ℝ) (u : List Bool) (hu : commits u = 0) :
    lev α (commits u) (if commits u = 0 then γ (u.length + 1) else 0) = min 1 (α * γ (u.length + 1)) := by
  simp [lev, hu]

/-- **Corollary 1 (one panel, plain levels, first commit; PROOF.md Result 2).**
If the analyst stops querying the panel at its first commit (`cont u` iff `u` has no commit), the
nodes reached are `0^d` only; with `g(0^d) = γ_{d+1}` (and `g = 0` elsewhere) the levels are the
plain e-LOND levels (`retire_level`) and `FDR ≤ α ∑ γ ≤ α`, for any number `K` of queries on that
panel, `γ ≥ 0`, `∑_{t ≤ K} γ_t ≤ 1`. -/
theorem fdr_retire_at_first_commit {Ω : Type*} [Fintype Ω] (K : ℕ) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) {α : ℝ} (hα : 0 < α) (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t)
    (hγsum : ∑ t ∈ range K, γ (t + 1) ≤ 1)
    (nl : List Bool → Bool) (e : List Bool → Ω → ℝ) (he : ∀ u ω, 0 ≤ e u ω)
    (hnull : ∀ u, nl u = true → ∑ ω, p ω * e u ω ≤ 1) :
    ∑ ω, p ω * panelFdp α (fun u => if commits u = 0 then γ (u.length + 1) else 0) K
        (fun u => decide (commits u = 0)) nl e ω ≤ α * ∑ t ∈ range K, γ (t + 1) ∧
      α * ∑ t ∈ range K, γ (t + 1) ≤ α := by
  have hsum : ∑ t ∈ range K, ∑ u ∈ strs t,
      (if commits u = 0 then γ (u.length + 1) else 0) = ∑ t ∈ range K, γ (t + 1) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have : ∀ u ∈ strs t, (if commits u = 0 then γ (u.length + 1) else 0) =
        if u = List.replicate t false then γ (t + 1) else 0 := by
      intro u hu
      have hl := mem_strs.mp hu
      subst hl
      have : commits u = 0 ↔ u = List.replicate u.length false := by
        unfold commits
        rw [List.count_eq_zero]
        constructor
        · intro h; apply List.eq_replicate_iff.mpr
          refine ⟨rfl, fun b hb => ?_⟩
          cases b
          · rfl
          · exact absurd hb (by simpa using h)
        · intro h; rw [h]; simp
      simp only [this]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (strs t) (List.replicate t false)
      (fun _ => γ (t + 1))]
    simp [mem_strs]
  have h := fdr_single_panel K p hp hα (fun u => if commits u = 0 then γ (u.length + 1) else 0)
    (fun u => by split_ifs; exacts [hγ _, le_rfl]) (by rw [hsum]; exact hγsum)
    (fun u => decide (commits u = 0)) nl e he hnull
  rw [hsum] at h
  exact h


/-! ### Theorem 2: several independent panels with per-panel budgets -/

/-- A deterministic analyst facing a sequence of panels. After the history `H` of earlier panels
(the full samples `S¹, …, Sʲ⁻¹` of the earlier panels, a list of length `j - 1`) its candidate at
the node with within-panel transcript `u` has e-variable `e H u`, node `u` is null iff `nul H u`,
and the analyst keeps querying this panel at `u` iff `cont H u` (otherwise it moves to the next
panel). All three may depend on everything before panel `j`, and on `u`, but not on `Sʲ` itself. -/
structure Analyst (Ω : Type*) where
  /-- the e-variable of the candidate at node `u` of the panel that follows the history `H` -/
  e : List Ω → List Bool → Ω → ℝ
  /-- whether the node is null (a property of `H` and `u`, not of the sample of this panel) -/
  nul : List Ω → List Bool → Bool
  /-- whether the analyst keeps querying the current panel at transcript `u` -/
  cont : List Ω → List Bool → Bool

section Panels

variable {Ω : Type*}

/-- The run on one panel: history `H`, sample `ω`, `R0` commits and `T0` queries made so far in
the whole run. The query at node `u` has e-LOND level `min(1, α (R0 + r(u) + 1) φ H u (T0 + |u|))`
(`R0 + r(u)` is the global commit count). Returns the final transcript and the number of commits
at null nodes. -/
noncomputable def panelOut (A : Analyst Ω) (α : ℝ) (K : ℕ) (φ : List Ω → List Bool → ℕ → ℝ)
    (H : List Ω) (ω : Ω) (R0 T0 : ℕ) : List Bool × ℕ :=
  runFrom (A.cont H)
    (fun u => commitB (lev α (R0 + commits u) (φ H u (T0 + u.length))) (A.e H u ω))
    (A.nul H) K [] 0

/-- The whole run on the list of panel samples `rest` after history `H`, with `R` commits, `V`
null commits and `T` queries so far; returns the final `(R_T, V)`. -/
noncomputable def proc (A : Analyst Ω) (α : ℝ) (K : ℕ) (φ : List Ω → List Bool → ℕ → ℝ) :
    List Ω → List Ω → ℕ → ℕ → ℕ → ℕ × ℕ
  | _, [], R, V, _ => (R, V)
  | H, ω :: rest, R, V, T =>
    proc A α K φ (H ++ [ω]) rest (R + commits (panelOut A α K φ H ω R T).1)
      (V + (panelOut A α K φ H ω R T).2) (T + (panelOut A α K φ H ω R T).1.length)

/-- Realised false discovery proportion `V / max(R_T, 1)` over all panels `L`. -/
noncomputable def fdp (A : Analyst Ω) (α : ℝ) (K : ℕ) (φ : List Ω → List Bool → ℕ → ℝ)
    (L : List Ω) : ℝ :=
  ((proc A α K φ [] L 0 0 0).2 : ℝ) / max ((proc A α K φ [] L 0 0 0).1 : ℝ) 1

lemma proc_fst_ge (A : Analyst Ω) (α : ℝ) (K : ℕ) (φ : List Ω → List Bool → ℕ → ℝ) :
    ∀ (rest H : List Ω) (R V T : ℕ), R ≤ (proc A α K φ H rest R V T).1 := by
  intro rest
  induction rest with
  | nil => intro H R V T; simp [proc]
  | cons ω rest ih =>
    intro H R V T
    rw [proc]
    exact le_trans (Nat.le_add_right _ _) (ih _ _ _ _)

/-- `∑_{t<K} ∑_{|u|=t} 1{u null after H} h(u) e_{H,u}(ω)`. -/
noncomputable def nullSum (A : Analyst Ω) (h : List Bool → ℝ) (K : ℕ) (H : List Ω) (ω : Ω) : ℝ :=
  ∑ t ∈ range K, ∑ u ∈ strs t, if A.nul H u = true then h u * A.e H u ω else 0

/-- Bound `∑_j G_j(H_j) · nullSum` over the panels of `rest`. -/
noncomputable def bd (G : List Ω → ℝ) (D : List Ω → Ω → ℝ) : List Ω → List Ω → ℝ
  | _, [] => 0
  | H, ω :: rest => G H * D H ω + bd G D (H ++ [ω]) rest

/-- `∑_j G_j(H_j)` over the panels of `rest`. -/
noncomputable def gs (G : List Ω → ℝ) : List Ω → List Ω → ℝ
  | _, [] => 0
  | H, ω :: rest => G H + gs G (H ++ [ω]) rest

lemma nullSum_nonneg (A : Analyst Ω) {h : List Bool → ℝ} (hh : ∀ u, 0 ≤ h u)
    (he : ∀ H u ω, 0 ≤ A.e H u ω) (K : ℕ) (H : List Ω) (ω : Ω) : 0 ≤ nullSum A h K H ω :=
  sum_strs_nonneg (fun w => by
    split_ifs
    · exact mul_nonneg (hh w) (he H w ω)
    · exact le_rfl) _

/-- One panel: null commits are at most `(R + r_panel) · α G(H) · nullSum`. -/
theorem panelOut_bound (A : Analyst Ω) {α : ℝ} (hα : 0 < α) (K : ℕ)
    (φ : List Ω → List Bool → ℕ → ℝ) (G : List Ω → ℝ) (h : List Bool → ℝ)
    (hG : ∀ H, 0 ≤ G H) (hh : ∀ u, 0 ≤ h u) (hφ : ∀ H u T, φ H u T ≤ G H * h u)
    (he : ∀ H u ω, 0 ≤ A.e H u ω) (H : List Ω) (ω : Ω) (R T : ℕ) :
    ((panelOut A α K φ H ω R T).2 : ℝ) ≤
      ((R : ℝ) + (commits (panelOut A α K φ H ω R T).1 : ℝ)) * (α * G H * nullSum A h K H ω) := by
  have hb := runFrom_bound (A.cont H)
    (fun u => commitB (lev α (R + commits u) (φ H u (T + u.length))) (A.e H u ω)) (A.nul H)
    (R : ℝ) (Nat.cast_nonneg R) (fun w => α * (G H * h w) * A.e H w ω)
    (fun w => mul_nonneg (mul_nonneg hα.le (mul_nonneg (hG H) (hh w))) (he H w ω))
    (fun u hcu _ => by
      have := commit_bound (α := α) hα.le (R := R + commits u) (φ := φ H u (T + u.length))
        (x := G H * h u) (he H u ω) (hφ H u _) hcu
      push_cast at this
      linarith) K [] 0
  unfold panelOut
  simp only [List.length_nil, zero_add, Nat.cast_zero] at hb ⊢
  rw [← Finset.range_eq_Ico] at hb
  have hsum : ∑ t ∈ range K, ∑ w ∈ strs t,
        (if A.nul H w = true then α * (G H * h w) * A.e H w ω else 0) =
      α * G H * nullSum A h K H ω := by
    unfold nullSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  rw [hsum] at hb
  simpa using hb

theorem proc_bound (A : Analyst Ω) {α : ℝ} (hα : 0 < α) (K : ℕ)
    (φ : List Ω → List Bool → ℕ → ℝ) (G : List Ω → ℝ) (h : List Bool → ℝ)
    (hG : ∀ H, 0 ≤ G H) (hh : ∀ u, 0 ≤ h u) (hφ : ∀ H u T, φ H u T ≤ G H * h u)
    (he : ∀ H u ω, 0 ≤ A.e H u ω) :
    ∀ (rest H : List Ω) (R V T : ℕ),
      ((proc A α K φ H rest R V T).2 : ℝ) ≤
        V + ((proc A α K φ H rest R V T).1 : ℝ) * (α * bd G (nullSum A h K) H rest) := by
  intro rest
  induction rest with
  | nil => intro H R V T; simp [proc, bd]
  | cons ω rest ih =>
    intro H R V T
    rw [proc]
    have h1 := ih (H ++ [ω]) (R + commits (panelOut A α K φ H ω R T).1)
      (V + (panelOut A α K φ H ω R T).2) (T + (panelOut A α K φ H ω R T).1.length)
    have hge := proc_fst_ge A α K φ rest (H ++ [ω]) (R + commits (panelOut A α K φ H ω R T).1)
      (V + (panelOut A α K φ H ω R T).2) (T + (panelOut A α K φ H ω R T).1.length)
    have hp := panelOut_bound A hα K φ G h hG hh hφ he H ω R T
    set fin := proc A α K φ (H ++ [ω]) rest (R + commits (panelOut A α K φ H ω R T).1)
      (V + (panelOut A α K φ H ω R T).2) (T + (panelOut A α K φ H ω R T).1.length)
    have hgeR : (R : ℝ) + (commits (panelOut A α K φ H ω R T).1 : ℝ) ≤ (fin.1 : ℝ) := by
      exact_mod_cast hge
    have hnn : 0 ≤ α * G H * nullSum A h K H ω :=
      mul_nonneg (mul_nonneg hα.le (hG H)) (nullSum_nonneg A hh he K H ω)
    have h2 : ((panelOut A α K φ H ω R T).2 : ℝ) ≤ (fin.1 : ℝ) * (α * G H * nullSum A h K H ω) :=
      hp.trans (mul_le_mul_of_nonneg_right hgeR hnn)
    have : (fin.2 : ℝ) ≤ V + (fin.1 : ℝ) * (α * G H * nullSum A h K H ω) +
        (fin.1 : ℝ) * (α * bd G (nullSum A h K) (H ++ [ω]) rest) := by
      push_cast at h1
      linarith
    simp only [bd]
    nlinarith

/-- Pointwise FDP bound: `FDP ≤ α ∑_j G_j · nullSum_j`. -/
theorem fdp_le (A : Analyst Ω) {α : ℝ} (hα : 0 < α) (K : ℕ)
    (φ : List Ω → List Bool → ℕ → ℝ) (G : List Ω → ℝ) (h : List Bool → ℝ)
    (hG : ∀ H, 0 ≤ G H) (hh : ∀ u, 0 ≤ h u) (hφ : ∀ H u T, φ H u T ≤ G H * h u)
    (he : ∀ H u ω, 0 ≤ A.e H u ω) (L : List Ω) :
    fdp A α K φ L ≤ α * bd G (nullSum A h K) [] L := by
  have hbd : 0 ≤ bd G (nullSum A h K) [] L := by
    have : ∀ (rest H : List Ω), 0 ≤ bd G (nullSum A h K) H rest := by
      intro rest
      induction rest with
      | nil => intro H; simp [bd]
      | cons ω rest ih =>
        intro H
        simp only [bd]
        exact add_nonneg (mul_nonneg (hG H) (nullSum_nonneg A hh he K H ω)) (ih _)
    exact this L []
  have hb := proc_bound A hα K φ G h hG hh hφ he L [] 0 0 0
  unfold fdp
  rw [div_le_iff₀ (lt_max_of_lt_right one_pos)]
  have hS : 0 ≤ α * bd G (nullSum A h K) [] L := mul_nonneg hα.le hbd
  calc _ ≤ _ := by simpa using hb
    _ = _ := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hS

variable [Fintype Ω]

/-- Iterated expectation over the panels after history `H`, `n` panels remaining: the panel after a
history of length `j` has weights `P j`; `F` is applied to the list of the remaining samples. -/
noncomputable def ExS (P : ℕ → Ω → ℝ) : ℕ → List Ω → (List Ω → ℝ) → ℝ
  | 0, _, F => F []
  | n + 1, H, F => ∑ ω, P H.length ω * ExS P n (H ++ [ω]) (fun s => F (ω :: s))

lemma exS_add_const (P : ℕ → Ω → ℝ) (hP1 : ∀ j, ∑ ω, P j ω = 1) (c : ℝ) :
    ∀ (n : ℕ) (H : List Ω) (F : List Ω → ℝ),
      ExS P n H (fun s => c + F s) = c + ExS P n H F := by
  intro n
  induction n with
  | zero => intro H F; simp [ExS]
  | succ n ih =>
    intro H F
    simp only [ExS]
    have : ∀ ω, ExS P n (H ++ [ω]) (fun s => c + F (ω :: s)) =
        c + ExS P n (H ++ [ω]) (fun s => F (ω :: s)) := fun ω => ih _ _
    simp_rw [this, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP1]
    ring

lemma exS_one (P : ℕ → Ω → ℝ) (hP1 : ∀ j, ∑ ω, P j ω = 1) :
    ∀ (n : ℕ) (H : List Ω), ExS P n H (fun _ => 1) = 1 := by
  intro n
  induction n with
  | zero => intro H; simp [ExS]
  | succ n ih => intro H; simp [ExS, ih, hP1]

lemma exS_mono (P : ℕ → Ω → ℝ) (hP0 : ∀ j ω, 0 ≤ P j ω) :
    ∀ (n : ℕ) (H : List Ω) (F F' : List Ω → ℝ), (∀ s, s.length = n → F s ≤ F' s) →
      ExS P n H F ≤ ExS P n H F' := by
  intro n
  induction n with
  | zero => intro H F F' hF; exact hF [] rfl
  | succ n ih =>
    intro H F F' hF
    exact Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (ih _ _ _ fun s hs => hF _ (by simp [hs])) (hP0 _ ω)

/-- The product-space sum over `x : Fin n → Ω` with weight `∏ P (|H| + i) (x i)` is `ExS`. -/
lemma sum_pi_eq_exS (P : ℕ → Ω → ℝ) :
    ∀ (n : ℕ) (H : List Ω) (F : List Ω → ℝ),
      ∑ x : Fin n → Ω, (∏ i : Fin n, P (H.length + (i : ℕ)) (x i)) * F (List.ofFn x) =
        ExS P n H F := by
  intro n
  induction n with
  | zero => intro H F; simp [ExS]
  | succ n ih =>
    intro H F
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Ω)).sum_comp, Fintype.sum_prod_type]
    simp only [ExS]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← ih (H ++ [a]) (fun s => F (a :: s)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, Fin.val_zero, Fin.val_succ, List.length_append, List.length_singleton,
      add_zero]
    have : ∀ i : Fin n, H.length + (i + 1 : ℕ) = H.length + 1 + (i : ℕ) := fun i => by omega
    simp only [this]
    ring

omit [Fintype Ω] in
lemma gs_eq (G : List Ω → ℝ) :
    ∀ (rest H : List Ω), gs G H rest = ∑ j ∈ range rest.length, G (H ++ rest.take j) := by
  intro rest
  induction rest with
  | nil => intro H; simp [gs]
  | cons ω rest ih =>
    intro H
    rw [gs, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma exS_bd_le (P : ℕ → Ω → ℝ) (hP0 : ∀ j ω, 0 ≤ P j ω) (hP1 : ∀ j, ∑ ω, P j ω = 1)
    (J : ℕ) (G : List Ω → ℝ) (hG : ∀ H, 0 ≤ G H) (D : List Ω → Ω → ℝ)
    (hD : ∀ H : List Ω, H.length < J → ∑ ω, P H.length ω * D H ω ≤ 1) :
    ∀ (n : ℕ) (H : List Ω), H.length + n ≤ J →
      ExS P n H (bd G D H) ≤ ExS P n H (gs G H) := by
  intro n
  induction n with
  | zero => intro H _; simp [ExS, bd, gs]
  | succ n ih =>
    intro H hHn
    simp only [ExS]
    have e1 : ∀ ω, ExS P n (H ++ [ω]) (fun s => bd G D H (ω :: s)) =
        G H * D H ω + ExS P n (H ++ [ω]) (bd G D (H ++ [ω])) := fun ω =>
      exS_add_const P hP1 (G H * D H ω) n (H ++ [ω]) (bd G D (H ++ [ω]))
    have e2 : ∀ ω, ExS P n (H ++ [ω]) (fun s => gs G H (ω :: s)) =
        G H + ExS P n (H ++ [ω]) (gs G (H ++ [ω])) := fun ω =>
      exS_add_const P hP1 (G H) n (H ++ [ω]) (gs G (H ++ [ω]))
    simp_rw [e1, e2, mul_add, Finset.sum_add_distrib]
    have hD1 := hD H (by omega)
    have hA : ∑ ω, P H.length ω * (G H * D H ω) ≤ ∑ ω, P H.length ω * G H := by
      calc ∑ ω, P H.length ω * (G H * D H ω) = G H * ∑ ω, P H.length ω * D H ω := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
        _ ≤ G H * 1 := mul_le_mul_of_nonneg_left hD1 (hG H)
        _ = ∑ ω, P H.length ω * G H := by rw [← Finset.sum_mul, hP1]; ring
    have hB : ∑ ω, P H.length ω * ExS P n (H ++ [ω]) (bd G D (H ++ [ω])) ≤
        ∑ ω, P H.length ω * ExS P n (H ++ [ω]) (gs G (H ++ [ω])) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (ih _ (by simp; omega)) (hP0 _ ω)
    linarith

end Panels

/-- **Theorem 2 (several panels, per-panel budgets; PROOF.md Result 5).**
Panels `S⁰, S¹, …, S^{J-1}` are independent: the sample space is `Fin J → Ω` with product weights
`∏ P j (x j)` (each `P j` a probability vector on the finite set `Ω`). The analyst is arbitrary
and deterministic (`Analyst`): the e-variable, nullness and the decision to move to the next
panel at a node may depend on the whole history `H` of earlier panels and on the within-panel
transcript `u`, and each null node has `∑ P_j e_{H,u} ≤ 1` (only the unconditional mean bound for
the fresh panel `j = |H|`). The level at a query with `R` commits so far is
`min(1, α (R + 1) φ)` with any `φ H u T ≤ G(H) h(u)` (the PROOF.md rule is `φ = G h`; the
generalisation covers any smaller level, and lets the level depend on the global query count `T`),
where `G ≥ 0` is a function of the history with `∑_j G(H_j) ≤ 1` on every path, and `h ≥ 0` has
`∑_{|u| < K} h(u) ≤ 1`. Then `FDR ≤ α`, for any number `J` of panels and any `K`. -/
theorem fdr_control_panels {Ω : Type*} [Fintype Ω] (J K : ℕ) (P : ℕ → Ω → ℝ)
    (hP0 : ∀ j ω, 0 ≤ P j ω) (hP1 : ∀ j, ∑ ω, P j ω = 1)
    (A : Analyst Ω) (he : ∀ H u ω, 0 ≤ A.e H u ω)
    (hnull : ∀ H : List Ω, H.length < J → ∀ u, A.nul H u = true →
      ∑ ω, P H.length ω * A.e H u ω ≤ 1)
    (G : List Ω → ℝ) (hG0 : ∀ H, 0 ≤ G H)
    (hGsum : ∀ L : List Ω, L.length = J → ∑ j ∈ range J, G (L.take j) ≤ 1)
    (h : List Bool → ℝ) (hh0 : ∀ u, 0 ≤ h u)
    (hhsum : ∑ t ∈ range K, ∑ u ∈ strs t, h u ≤ 1)
    (φ : List Ω → List Bool → ℕ → ℝ) (hφ : ∀ H u T, φ H u T ≤ G H * h u)
    {α : ℝ} (hα : 0 < α) :
    ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) * fdp A α K φ (List.ofFn x) ≤ α := by
  have hD : ∀ H : List Ω, H.length < J →
      ∑ ω, P H.length ω * nullSum A h K H ω ≤ 1 := by
    intro H hH
    unfold nullSum
    rw [sum_swap_tree (P H.length) (range K)
      (fun w ω => if A.nul H w = true then h w * A.e H w ω else 0)]
    refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun w _ => ?_) hhsum
    by_cases hw : A.nul H w = true
    · simp only [hw, ↓reduceIte]
      calc ∑ ω, P H.length ω * (h w * A.e H w ω) = h w * ∑ ω, P H.length ω * A.e H w ω := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
        _ ≤ h w * 1 := mul_le_mul_of_nonneg_left (hnull H hH w hw) (hh0 w)
        _ = h w := mul_one _
    · simp [hw, hh0 w]
  have hclaim := exS_bd_le P hP0 hP1 J G hG0 (nullSum A h K) hD J [] (by simp)
  have hmain : ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) * fdp A α K φ (List.ofFn x) ≤
      ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) *
        (α * bd G (nullSum A h K) [] (List.ofFn x)) := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (fdp_le A hα K φ G h hG0 hh0 hφ he _) (Finset.prod_nonneg fun j _ => hP0 _ _)
  refine hmain.trans ?_
  have hpi : ∀ F : List Ω → ℝ, ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) * F (List.ofFn x) =
      ExS P J [] F := fun F => by
    have := sum_pi_eq_exS P J [] F
    simpa using this
  have e1 : ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) *
        (α * bd G (nullSum A h K) [] (List.ofFn x)) =
      α * ExS P J [] (bd G (nullSum A h K) []) := by
    rw [← hpi (bd G (nullSum A h K) []), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1]
  have h2 : ExS P J [] (gs G []) ≤ 1 := by
    rw [← exS_one P hP1 J []]
    refine exS_mono P hP0 J [] _ _ fun s hs => ?_
    rw [gs_eq]
    have := hGsum s hs
    rw [← hs] at this
    simpa using this
  have h3 := hclaim.trans h2
  nlinarith

/-- **Randomised analyst (PROOF.md, Theorem 1 and 2: "averaging over the analyst's randomness
keeps the bound").** If the analyst's internal randomness `ω₀` ranges over a finite space with
weights `q ≥ 0`, `∑ q ≤ 1`, independent of the panels, and every deterministic analyst `A ω₀`
(with its `G ω₀`, `h ω₀`, `φ ω₀`) satisfies the hypotheses of `fdr_control_panels`, then the
FDR averaged over `ω₀` and the panels is at most `α`. -/
theorem fdr_control_panels_randomized {Ω₀ Ω : Type*} [Fintype Ω₀] [Fintype Ω] (J K : ℕ)
    (q : Ω₀ → ℝ) (hq0 : ∀ ω₀, 0 ≤ q ω₀) (hq1 : ∑ ω₀, q ω₀ ≤ 1)
    (P : ℕ → Ω → ℝ) (hP0 : ∀ j ω, 0 ≤ P j ω) (hP1 : ∀ j, ∑ ω, P j ω = 1)
    (A : Ω₀ → Analyst Ω) (he : ∀ ω₀ H u ω, 0 ≤ (A ω₀).e H u ω)
    (hnull : ∀ ω₀, ∀ H : List Ω, H.length < J → ∀ u, (A ω₀).nul H u = true →
      ∑ ω, P H.length ω * (A ω₀).e H u ω ≤ 1)
    (G : Ω₀ → List Ω → ℝ) (hG0 : ∀ ω₀ H, 0 ≤ G ω₀ H)
    (hGsum : ∀ ω₀, ∀ L : List Ω, L.length = J → ∑ j ∈ range J, G ω₀ (L.take j) ≤ 1)
    (h : Ω₀ → List Bool → ℝ) (hh0 : ∀ ω₀ u, 0 ≤ h ω₀ u)
    (hhsum : ∀ ω₀, ∑ t ∈ range K, ∑ u ∈ strs t, h ω₀ u ≤ 1)
    (φ : Ω₀ → List Ω → List Bool → ℕ → ℝ) (hφ : ∀ ω₀ H u T, φ ω₀ H u T ≤ G ω₀ H * h ω₀ u)
    {α : ℝ} (hα : 0 < α) :
    ∑ ω₀, q ω₀ * ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) *
        fdp (A ω₀) α K (φ ω₀) (List.ofFn x) ≤ α := by
  calc ∑ ω₀, q ω₀ * ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) *
        fdp (A ω₀) α K (φ ω₀) (List.ofFn x) ≤ ∑ ω₀, q ω₀ * α :=
        Finset.sum_le_sum fun ω₀ _ => mul_le_mul_of_nonneg_left
          (fdr_control_panels J K P hP0 hP1 (A ω₀) (he ω₀) (hnull ω₀) (G ω₀) (hG0 ω₀)
            (hGsum ω₀) (h ω₀) (hh0 ω₀) (hhsum ω₀) (φ ω₀) (hφ ω₀) hα) (hq0 ω₀)
    _ = (∑ ω₀, q ω₀) * α := by rw [Finset.sum_mul]
    _ ≤ 1 * α := mul_le_mul_of_nonneg_right hq1 hα.le
    _ = α := one_mul α

/-- The Theorem D level factor `G_j γ_s w(r) / C(s-1, r)` (`j = |H| + 1` the 1-based panel
index, `s = |u| + 1` the 1-based index of the query on the panel, `r = r(u)` the number of commits
on this panel): `epochBudget |H| * countH γ u`, with `G_j = 1/(j(j+1))`, `w(r) = 1/((r+1)(r+2))`. -/
lemma epoch_level_formula (γ : ℕ → ℝ) {Ω : Type*} (H : List Ω) (u : List Bool) :
    epochBudget H.length * countH γ u =
      (1 / (((H.length + 1 : ℕ) : ℝ) * (((H.length + 1 : ℕ) : ℝ) + 1))) * γ (u.length + 1) *
        (1 / (((commits u : ℝ) + 1) * ((commits u : ℝ) + 2))) /
          (u.length.choose (commits u) : ℝ) := by
  unfold epochBudget countH countCode
  push_cast
  field_simp
  ring

/-- **Theorem D (epoch-budgeted count code; PROOF.md Result 6).** Panel epoch `j` (1-based) has
budget `G_j = 1/(j(j+1))`; at the query with 1-based index `s` on the current panel, `r` commits on
this panel and `R` online rejections in the whole run, the level is
`min(1, α (R+1) G_j γ_s w(r) / C(s-1, r))`, `w(r) = 1/((r+1)(r+2))` (see `epoch_level_formula`).
For `γ ≥ 0` with `∑_{t ≤ K} γ_t ≤ 1`, every adaptive analyst (`Analyst`), any number `J` of
panels and any horizon `K`, the FDR over online rejections is at most `α`. -/
theorem fdr_epoch_count_code {Ω : Type*} [Fintype Ω] (J K : ℕ) (P : ℕ → Ω → ℝ)
    (hP0 : ∀ j ω, 0 ≤ P j ω) (hP1 : ∀ j, ∑ ω, P j ω = 1)
    (A : Analyst Ω) (he : ∀ H u ω, 0 ≤ A.e H u ω)
    (hnull : ∀ H : List Ω, H.length < J → ∀ u, A.nul H u = true →
      ∑ ω, P H.length ω * A.e H u ω ≤ 1)
    (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (hγsum : ∑ t ∈ range K, γ (t + 1) ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) *
      fdp A α K (fun H u _ => epochBudget H.length * countH γ u) (List.ofFn x) ≤ α := by
  refine fdr_control_panels J K P hP0 hP1 A he hnull (fun H => epochBudget H.length)
    (fun H => ?_) ?_ (countH γ) (fun u => ?_) ?_ _ (fun H u T => le_rfl) hα
  · unfold epochBudget; positivity
  · intro L hL
    have : ∑ j ∈ range J, epochBudget (L.take j).length = ∑ j ∈ range J, epochBudget j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [List.length_take, hL, min_eq_left (Finset.mem_range.mp hj).le]
    rw [this, epoch_budget_sum J]
    have : 0 ≤ 1 / ((J : ℝ) + 1) := by positivity
    linarith
  · unfold countH; exact mul_nonneg (hγ _) (countCode_nonneg _ _)
  · exact (count_code_tree_sum_le γ hγ K).trans hγsum


/-! ### Result 3: exact worst case of plain e-LOND on one reused panel -/

/-- Level of the query with `t` earlier queries and `r` earlier commits (plain e-LOND). -/
def lvl (α : ℚ) (γ : ℕ → ℚ) (t r : ℕ) : ℚ := min 1 (α * ((r : ℚ) + 1) * γ (t + 1))

/-- Cap on the size of a commit set at a null node (Markov): `⌊level · N⌋`. -/
def capNull (N : ℕ) (α : ℚ) (γ : ℕ → ℚ) (t r : ℕ) : ℕ := ⌊lvl α γ t r * N⌋₊

/-- Cap on the size of a commit set at a node that is not null. -/
def capAny (N : ℕ) (α : ℚ) (γ : ℕ → ℚ) (t r : ℕ) : ℕ := if 0 < lvl α γ t r then N else 0

/-- Scaled Bellman value (scale `L`): the largest `L ·` total payoff on a cell of `c` outcomes,
with `m` queries left, `t` earlier queries, `r` earlier commits and `v` earlier null commits. -/
def Fv (N L : ℕ) (α : ℚ) (γ : ℕ → ℚ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, r, v, c => c * (v * (L / max r 1))
  | m + 1, t, r, v, c =>
    max ((range (min c (capNull N α γ t r) + 1)).sup
          (fun k => Fv N L α γ m (t + 1) (r + 1) (v + 1) k + Fv N L α γ m (t + 1) r v (c - k)))
      ((range (min c (capAny N α γ t r) + 1)).sup
          (fun k => Fv N L α γ m (t + 1) (r + 1) v k + Fv N L α γ m (t + 1) r v (c - k)))

/-- Loop of the max-plus convolution of two rows: `max_k (A k + B k)` along two lists. Written
with `List.rec` directly so that the kernel evaluates it cheaply. -/
def convGo (A : List ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun a _ ih B acc => List.casesOn (motive := fun _ => ℕ) B acc
      (fun b bs => ih bs (acc + (a + b - acc)))) A

/-- Max-plus convolution `max_{k ≤ min(c, cap)} A k + B (c - k)` of two rows. -/
def conv (A B : List ℕ) (cap c : ℕ) : ℕ :=
  convGo (A.take (cap + 1)) ((B.take (c + 1)).reverse) 0

/-- A whole row of `max (conv fn f0, conv ft f0)`, scanning `f0` once and keeping the reversed
prefix (this is what keeps the kernel's memory use low). -/
def rowGo (an at' : List ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | b :: bs, Brev =>
    (let x := convGo an (b :: Brev) 0; let y := convGo at' (b :: Brev) 0; x + (y - x)) ::
      rowGo an at' bs (b :: Brev)

def rowStep (capn capa : ℕ) (f0 fn ft : List ℕ) : List ℕ :=
  rowGo (fn.take (capn + 1)) (ft.take (capa + 1)) f0 []

def stepLayer (N B : ℕ) (α : ℚ) (γ : ℕ → ℚ) (t : ℕ) (P : List (List (List ℕ))) :
    List (List (List ℕ)) :=
  (List.range B).map (fun r => (List.range B).map (fun v =>
    if v ≤ r ∧ r ≤ t then
      rowStep (capNull N α γ t r) (capAny N α γ t r) ((P.getD r []).getD v [])
        ((P.getD (r + 1) []).getD (v + 1) []) ((P.getD (r + 1) []).getD v [])
    else []))

def termLayer (N L B : ℕ) : List (List (List ℕ)) :=
  (List.range B).map (fun r => (List.range B).map (fun v =>
    (List.range (N + 1)).map (fun c => c * (v * (L / max r 1)))))

def tabL (N K L : ℕ) (α : ℚ) (γ : ℕ → ℚ) : ℕ → List (List (List ℕ))
  | 0 => termLayer N L (K + 1)
  | m + 1 => stepLayer N (K + 1) α γ (K - (m + 1)) (tabL N K L α γ m)

/-- The tabulated value `F_K(0,0,0)(N)`. -/
def tabVal (N K L : ℕ) (α : ℚ) (γ : ℕ → ℚ) : ℕ :=
  (((tabL N K L α γ K).getD 0 []).getD 0 []).getD N 0

lemma convGo_eq (A : List ℕ) : ∀ (B : List ℕ) (acc : ℕ),
    convGo A B acc = (List.zipWith (· + ·) A B).foldl max acc := by
  induction A with
  | nil => intro B acc; rfl
  | cons a as ih =>
    intro B acc
    cases B with
    | nil => rfl
    | cons b bs =>
      show convGo as bs (acc + (a + b - acc)) = _
      rw [ih]
      simp only [List.zipWith_cons_cons, List.foldl_cons]
      congr 1
      omega

lemma foldl_max_map_range (f : ℕ → ℕ) (m : ℕ) :
    (List.map f (List.range (m + 1))).foldl max 0 = (range (m + 1)).sup f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih, Finset.range_add_one (n := m + 1),
      Finset.sup_insert]
    simp [max_comm]

lemma conv_eq (A B : List ℕ) (cap c : ℕ) (hc : c + 1 ≤ A.length) (hB : c + 1 ≤ B.length) :
    conv A B cap c = (range (min c cap + 1)).sup (fun k => A.getD k 0 + B.getD (c - k) 0) := by
  unfold conv
  rw [convGo_eq, ← foldl_max_map_range]
  congr 1
  apply List.ext_getElem
  · simp
    omega
  · intro i h1 h2
    have hi : i < min c cap + 1 := by simpa using h2
    simp only [List.getElem_zipWith, List.getElem_take, List.getElem_map, List.getElem_range,
      List.getElem_reverse]
    have hcB : (List.take (c + 1) B).length = c + 1 := by simp; omega
    have hAi : i < A.length := by omega
    have hBi : c - i < B.length := by omega
    have hBi' : c + 1 - 1 - i < B.length := by omega
    simp only [hcB]
    rw [List.getD_eq_getElem _ _ hAi, List.getD_eq_getElem _ _ hBi]
    congr 2

lemma rowGo_spec (an at' : List ℕ) : ∀ (rest pre : List ℕ),
    rowGo an at' rest pre = (List.range rest.length).map (fun i =>
      max (convGo an ((rest.take (i + 1)).reverse ++ pre) 0)
        (convGo at' ((rest.take (i + 1)).reverse ++ pre) 0)) := by
  intro rest
  induction rest with
  | nil => intro pre; rfl
  | cons b bs ih =>
    intro pre
    rw [rowGo, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp only [List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append]
      omega
    · refine List.map_congr_left fun i _ => ?_
      simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]

lemma stepLayer_get (N B : ℕ) (α : ℚ) (γ : ℕ → ℚ) (t : ℕ) (P : List (List (List ℕ)))
    {r v : ℕ} (hr : r < B) (hv : v < B) :
    ((stepLayer N B α γ t P).getD r []).getD v [] =
      if v ≤ r ∧ r ≤ t then
        rowStep (capNull N α γ t r) (capAny N α γ t r) ((P.getD r []).getD v [])
          ((P.getD (r + 1) []).getD (v + 1) []) ((P.getD (r + 1) []).getD v [])
      else [] := by
  simp [stepLayer, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hr, hv]

lemma rowStep_length (capn capa : ℕ) (f0 fn ft : List ℕ) :
    (rowStep capn capa f0 fn ft).length = f0.length := by
  simp [rowStep, rowGo_spec]

lemma rowStep_get (capn capa : ℕ) (f0 fn ft : List ℕ) {c : ℕ} (hc : c < f0.length) :
    (rowStep capn capa f0 fn ft).getD c 0 =
      max (conv fn f0 capn c) (conv ft f0 capa c) := by
  simp [rowStep, rowGo_spec, conv, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range, hc]

theorem tabL_spec (N K L : ℕ) (α : ℚ) (γ : ℕ → ℚ) :
    ∀ m r v, r + m ≤ K → v ≤ r →
      (((tabL N K L α γ m).getD r []).getD v []).length = N + 1 ∧
      ∀ c ≤ N, (((tabL N K L α γ m).getD r []).getD v []).getD c 0 =
        Fv N L α γ m (K - m) r v c := by
  intro m
  induction m with
  | zero =>
    intro r v hr hv
    have hr' : r < K + 1 := by omega
    have hv' : v < K + 1 := by omega
    refine ⟨?_, fun c hc => ?_⟩
    · simp [tabL, termLayer, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
        hr', hv']
    · simp [tabL, termLayer, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
        hr', hv', Nat.lt_succ_of_le hc, Fv]
  | succ m ih =>
    intro r v hr hv
    have hr' : r < K + 1 := by omega
    have hv' : v < K + 1 := by omega
    have hcond : v ≤ r ∧ r ≤ K - (m + 1) := ⟨hv, by omega⟩
    have h0 := ih r v (by omega) hv
    have hn := ih (r + 1) (v + 1) (by omega) (by omega)
    have ht := ih (r + 1) v (by omega) (by omega)
    have hget : (((tabL N K L α γ (m + 1)).getD r []).getD v []) =
        rowStep (capNull N α γ (K - (m + 1)) r) (capAny N α γ (K - (m + 1)) r)
          (((tabL N K L α γ m).getD r []).getD v [])
          (((tabL N K L α γ m).getD (r + 1) []).getD (v + 1) [])
          (((tabL N K L α γ m).getD (r + 1) []).getD v []) := by
      simp only [tabL]
      rw [stepLayer_get _ _ _ _ _ _ hr' hv', if_pos hcond]
    rw [hget]
    refine ⟨by rw [rowStep_length, h0.1], fun c hc => ?_⟩
    rw [rowStep_get _ _ _ _ _ (by rw [h0.1]; omega),
      conv_eq _ _ _ _ (by rw [hn.1]; omega) (by rw [h0.1]; omega),
      conv_eq _ _ _ _ (by rw [ht.1]; omega) (by rw [h0.1]; omega)]
    have hK : K - (m + 1) + 1 = K - m := by omega
    simp only [Fv, hK]
    congr 1
    · refine Finset.sup_congr rfl fun k hk => ?_
      have hkc : k ≤ c := by
        have := Finset.mem_range.mp hk; omega
      rw [hn.2 k (by omega), h0.2 (c - k) (by omega)]
    · refine Finset.sup_congr rfl fun k hk => ?_
      have hkc : k ≤ c := by
        have := Finset.mem_range.mp hk; omega
      rw [ht.2 k (by omega), h0.2 (c - k) (by omega)]

/-! #### The exact upper bound over all analysts -/

/-- Payoff `V / max(R, 1)` of a final state. -/
noncomputable def pay (R V : ℕ) : ℝ := (V : ℝ) / max (R : ℝ) 1

/-- Commit decisions of an analyst at relative node `w`, in the subtree that starts after `t`
queries and `r` commits. -/
noncomputable def cmt {Ω : Type*} (α : ℝ) (γ : ℕ → ℝ) (t r : ℕ) (e : List Bool → Ω → ℝ)
    (ω : Ω) : List Bool → Bool :=
  fun w => commitB (lev α (r + commits w) (γ (t + w.length + 1))) (e w ω)

lemma commits_append_singleton (w : List Bool) (b : Bool) :
    commits (w ++ [b]) = commits w + if b then 1 else 0 := by
  cases b <;> simp [commits, List.count_append]

lemma runFrom_snoc (c nl : List Bool → Bool) (b : Bool) :
    ∀ (m : ℕ) (w : List Bool) (v : ℕ),
      runFrom (fun _ => true) c nl m (w ++ [b]) v =
        ((runFrom (fun _ => true) (fun x => c (x ++ [b])) (fun x => nl (x ++ [b])) m w v).1 ++ [b],
          (runFrom (fun _ => true) (fun x => c (x ++ [b])) (fun x => nl (x ++ [b])) m w v).2) := by
  intro m
  induction m with
  | zero => intro w v; simp [runFrom]
  | succ m ih =>
    intro w v
    simp only [runFrom, ite_true]
    rw [← List.cons_append, ih]

lemma cmt_snoc {Ω : Type*} (α : ℝ) (γ : ℕ → ℝ) (t r : ℕ) (e : List Bool → Ω → ℝ) (ω : Ω)
    (b : Bool) (w : List Bool) :
    cmt α γ t r e ω (w ++ [b]) =
      cmt α γ (t + 1) (r + if b then 1 else 0) (fun x => e (x ++ [b])) ω w := by
  unfold cmt
  rw [commits_append_singleton, List.length_append]
  have h1 : r + (commits w + if b then 1 else 0) = r + (if b then 1 else 0) + commits w := by
    omega
  have h2 : t + (w.length + [b].length) + 1 = t + 1 + w.length + 1 := by simp; omega
  rw [h1, h2]

/-- One step of the run of an analyst that queries every time: split on the first commit bit. -/
lemma run3_step {Ω : Type*} (α : ℝ) (γ : ℕ → ℝ) (t r : ℕ) (e : List Bool → Ω → ℝ)
    (nl : List Bool → Bool) (ω : Ω) (m v : ℕ) :
    let b := cmt α γ t r e ω []
    runFrom (fun _ => true) (cmt α γ t r e ω) nl (m + 1) [] v =
      ((runFrom (fun _ => true) (cmt α γ (t + 1) (r + if b then 1 else 0) (fun x => e (x ++ [b])) ω)
          (fun x => nl (x ++ [b])) m [] (v + if (b && nl []) = true then 1 else 0)).1 ++ [b],
        (runFrom (fun _ => true) (cmt α γ (t + 1) (r + if b then 1 else 0) (fun x => e (x ++ [b])) ω)
          (fun x => nl (x ++ [b])) m [] (v + if (b && nl []) = true then 1 else 0)).2) := by
  intro b
  have h := runFrom_snoc (cmt α γ t r e ω) nl b m [] (v + if (b && nl []) = true then 1 else 0)
  simp only [List.nil_append] at h
  have hc : (fun x => cmt α γ t r e ω (x ++ [b])) =
      cmt α γ (t + 1) (r + if b then 1 else 0) (fun x => e (x ++ [b])) ω := by
    funext x; exact cmt_snoc α γ t r e ω b x
  rw [hc] at h
  simp only [runFrom, ite_true]
  exact h

lemma lev_cast (α : ℚ) (γ : ℕ → ℚ) (t r : ℕ) :
    lev (α : ℝ) r ((γ (t + 1) : ℚ) : ℝ) = ((lvl α γ t r : ℚ) : ℝ) := by
  unfold lev lvl
  push_cast
  rfl

/-- Markov cap on the commit set of a null node: at most `⌊level · N⌋` outcomes commit. -/
lemma commit_card_le_floor (N : ℕ) (q : ℚ) (e : Fin N → ℝ) (he : ∀ ω, 0 ≤ e ω)
    (hsum : ∑ ω, e ω ≤ N) :
    (univ.filter (fun ω => commitB (q : ℝ) (e ω) = true)).card ≤ ⌊q * N⌋₊ := by
  set A := univ.filter (fun ω => commitB (q : ℝ) (e ω) = true) with hA
  by_cases hne : A.Nonempty
  · obtain ⟨ω0, hω0⟩ := hne
    have hq : (0 : ℝ) < q := (commitB_spec (Finset.mem_filter.mp hω0).2).1
    have h1 : (A.card : ℝ) ≤ ∑ ω ∈ A, (q : ℝ) * e ω := by
      calc (A.card : ℝ) = ∑ _ω ∈ A, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun ω hω => (commitB_spec (Finset.mem_filter.mp hω).2).2
    have h2 : ∑ ω ∈ A, (q : ℝ) * e ω ≤ (q : ℝ) * N := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hq.le
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun ω _ _ => he ω)).trans hsum
    have h3 : (A.card : ℚ) ≤ q * N := by
      have : (A.card : ℝ) ≤ ((q * N : ℚ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact Nat.le_floor h3
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

lemma commit_card_le_capAny (N : ℕ) (q : ℚ) (e : Fin N → ℝ) :
    (univ.filter (fun ω => commitB (q : ℝ) (e ω) = true)).card ≤ if 0 < q then N else 0 := by
  split_ifs with hq
  · calc _ ≤ (univ : Finset (Fin N)).card := Finset.card_le_univ _
      _ = N := by simp
  · have : univ.filter (fun ω => commitB (q : ℝ) (e ω) = true) = ∅ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      exact hq (by exact_mod_cast (commitB_spec h).1)
    rw [this]; simp


/-- The run of the subtree entered by the first commit bit `b`. -/
noncomputable def tailRun {Ω : Type*} (α : ℝ) (γ : ℕ → ℝ) (t r : ℕ) (e : List Bool → Ω → ℝ)
    (nl : List Bool → Bool) (ω : Ω) (m v : ℕ) (b : Bool) : List Bool × ℕ :=
  runFrom (fun _ => true) (cmt α γ (t + 1) (r + if b then 1 else 0) (fun x => e (x ++ [b])) ω)
    (fun x => nl (x ++ [b])) m [] (v + if (b && nl []) = true then 1 else 0)

lemma pay_run_succ {Ω : Type*} (α : ℝ) (γ : ℕ → ℝ) (t r : ℕ) (e : List Bool → Ω → ℝ)
    (nl : List Bool → Bool) (ω : Ω) (m v : ℕ) :
    pay (r + commits (runFrom (fun _ => true) (cmt α γ t r e ω) nl (m + 1) [] v).1)
        (runFrom (fun _ => true) (cmt α γ t r e ω) nl (m + 1) [] v).2 =
      pay ((r + if cmt α γ t r e ω [] = true then 1 else 0) +
          commits (tailRun α γ t r e nl ω m v (cmt α γ t r e ω [])).1)
        (tailRun α γ t r e nl ω m v (cmt α γ t r e ω [])).2 := by
  rw [run3_step]
  simp only [tailRun, pay, commits_append_singleton]
  have key : ∀ x y z : ℕ, x + (y + z) = x + z + y := fun x y z => by omega
  rw [key]

/-- The scaled upper bound: for every analyst (a nonnegative e-variable family `e`, null flags `nl`
with `∑ e_u ≤ N` at null nodes, i.e. `E[e_u] ≤ 1` for the uniform law on `N` outcomes), every cell
`S` of outcomes, `L ·` (the sum of the payoffs over `S`) is at most the Bellman value `Fv`. -/
theorem worst_case_le (N K L : ℕ) (α : ℚ) (γ : ℕ → ℚ) (hL : ∀ i, 1 ≤ i → i ≤ K → i ∣ L) :
    ∀ (m t r v : ℕ), r + m ≤ K →
      ∀ (e : List Bool → Fin N → ℝ) (nl : List Bool → Bool), (∀ u ω, 0 ≤ e u ω) →
        (∀ u, nl u = true → ∑ ω, e u ω ≤ N) →
        ∀ S : Finset (Fin N),
          (L : ℝ) * ∑ ω ∈ S,
            pay (r + commits (runFrom (fun _ => true)
                  (cmt (α : ℝ) (fun s => ((γ s : ℚ) : ℝ)) t r e ω) nl m [] v).1)
              (runFrom (fun _ => true)
                  (cmt (α : ℝ) (fun s => ((γ s : ℚ) : ℝ)) t r e ω) nl m [] v).2 ≤
          (Fv N L α γ m t r v S.card : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro t r v hrm e nl he hnl S
    have hdvd : max r 1 ∣ L := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp
      · rw [max_eq_left h]; exact hL r h (by omega)
    have hmax : (0 : ℝ) < max (r : ℝ) 1 := lt_max_of_lt_right one_pos
    simp only [runFrom, commits_nil, add_zero, pay, Fv]
    rw [Finset.sum_const, nsmul_eq_mul]
    push_cast [Nat.cast_div hdvd (by positivity : ((max r 1 : ℕ) : ℝ) ≠ 0)]
    exact le_of_eq (by ring)
  | succ m ih =>
    intro t r v hrm e nl he hnl S
    set cf := fun s => ((γ s : ℚ) : ℝ) with hcf
    -- the tails of the run, after the first commit bit `bb`
    let Rr : Bool → Fin N → List Bool × ℕ := fun bb ω =>
      runFrom (fun _ => true) (cmt (α : ℝ) cf (t + 1) (r + if bb then 1 else 0)
        (fun x => e (x ++ [bb])) ω) (fun x => nl (x ++ [bb])) m []
        (v + if (bb && nl []) = true then 1 else 0)
    let Tb : Bool → Fin N → ℝ := fun bb ω =>
      pay ((r + if bb then 1 else 0) + commits (Rr bb ω).1) (Rr bb ω).2
    have hIH : ∀ (bb : Bool) (S' : Finset (Fin N)),
        (L : ℝ) * ∑ ω ∈ S', Tb bb ω ≤
          (Fv N L α γ m (t + 1) (r + if bb then 1 else 0)
            (v + if (bb && nl []) = true then 1 else 0) S'.card : ℝ) := by
      intro bb S'
      refine ih (t + 1) (r + if bb then 1 else 0) _ (by cases bb <;> simp <;> omega)
        (fun x => e (x ++ [bb])) (fun x => nl (x ++ [bb])) (fun u ω => he _ _)
        (fun u hu => hnl _ hu) S'
    -- the first commit bit
    let c0 : Fin N → Bool := fun ω => cmt (α : ℝ) cf t r e ω []
    have hc0 : ∀ ω, c0 ω = commitB ((lvl α γ t r : ℚ) : ℝ) (e [] ω) := by
      intro ω
      simp only [c0, cmt, commits_nil, add_zero, List.length_nil]
      rw [← lev_cast]
    have hterm : ∀ ω, pay (r + commits (runFrom (fun _ => true) (cmt (α : ℝ) cf t r e ω) nl
          (m + 1) [] v).1) (runFrom (fun _ => true) (cmt (α : ℝ) cf t r e ω) nl (m + 1) [] v).2 =
        Tb (c0 ω) ω := fun ω => pay_run_succ (α : ℝ) cf t r e nl ω m v
    simp_rw [hterm]
    set A := S.filter (fun ω => c0 ω = true) with hA
    set B := S.filter (fun ω => ¬ c0 ω = true) with hB
    have hsplit : ∑ ω ∈ S, Tb (c0 ω) ω = ∑ ω ∈ A, Tb true ω + ∑ ω ∈ B, Tb false ω := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun ω => c0 ω = true)]
      congr 1
      · exact Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]
      · refine Finset.sum_congr rfl fun ω hω => ?_
        have : c0 ω = false := by simpa using (Finset.mem_filter.mp hω).2
        rw [this]
    have hcard : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
    have hAle : A.card ≤ S.card := Finset.card_filter_le _ _
    have hAsub : A.card ≤ (univ.filter (fun ω : Fin N =>
        commitB ((lvl α γ t r : ℚ) : ℝ) (e [] ω) = true)).card := by
      refine Finset.card_le_card fun ω hω => ?_
      have := (Finset.mem_filter.mp hω).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← hc0]
    have h1 := hIH true A
    have h2 := hIH false B
    rw [hsplit, mul_add]
    refine (add_le_add h1 h2).trans ?_
    simp only [Fv, ite_true, Bool.false_eq_true, ite_false, add_zero, Bool.true_and,
      Bool.false_and]
    by_cases hn : nl [] = true
    · simp only [hn, ite_true, Bool.and_true, Bool.false_and]
      have hk : A.card ≤ min S.card (capNull N α γ t r) := by
        refine le_min hAle (hAsub.trans ?_)
        exact commit_card_le_floor N (lvl α γ t r) (fun ω => e [] ω) (fun ω => he [] ω) (hnl [] hn)
      have : A.card < min S.card (capNull N α γ t r) + 1 := by omega
      have hle := Finset.le_sup (f := fun k => Fv N L α γ m (t + 1) (r + 1) (v + 1) k +
        Fv N L α γ m (t + 1) r v (S.card - k)) (Finset.mem_range.mpr this)
      have hB' : B.card = S.card - A.card := by omega
      rw [hB']
      exact_mod_cast hle.trans (le_max_left _ _)
    · simp only [hn, Bool.not_eq_true] at *
      simp only [Bool.and_false, Bool.false_eq_true, ite_false, add_zero]
      have hk : A.card ≤ min S.card (capAny N α γ t r) := by
        refine le_min hAle (hAsub.trans ?_)
        exact commit_card_le_capAny N (lvl α γ t r) (fun ω => e [] ω)
      have : A.card < min S.card (capAny N α γ t r) + 1 := by omega
      have hle := Finset.le_sup (f := fun k => Fv N L α γ m (t + 1) (r + 1) v k +
        Fv N L α γ m (t + 1) r v (S.card - k)) (Finset.mem_range.mpr this)
      have hB' : B.card = S.card - A.card := by omega
      rw [hB']
      exact_mod_cast hle.trans (le_max_right _ _)


/-! #### The upper bound is attained -/

/-- Glue a root value and two subtree families (the subtree entered by bit `b` is read from the
end of the transcript, which is where `runFrom_snoc` puts the first bit). -/
def glueG {β : Type*} (x0 : β) (f1 f2 : List Bool → β) : List Bool → β := fun u =>
  match u.getLast? with
  | none => x0
  | some b => if b then f1 u.dropLast else f2 u.dropLast

lemma glueG_nil {β : Type*} (x0 : β) (f1 f2 : List Bool → β) : glueG x0 f1 f2 [] = x0 := rfl

lemma glueG_snoc {β : Type*} (x0 : β) (f1 f2 : List Bool → β) (w : List Bool) (b : Bool) :
    glueG x0 f1 f2 (w ++ [b]) = if b then f1 w else f2 w := by
  simp [glueG]

lemma Fv_zero_card (N L : ℕ) (α : ℚ) (γ : ℕ → ℚ) :
    ∀ m t r v, Fv N L α γ m t r v 0 = 0 := by
  intro m
  induction m with
  | zero => intro t r v; simp [Fv]
  | succ m ih => intro t r v; simp [Fv, ih]

/-- The maximiser in the Bellman recursion: a branch (null or not) and a commit-set size. -/
lemma Fv_choice (N L : ℕ) (α : ℚ) (γ : ℕ → ℚ) (m t r v c : ℕ) :
    ∃ (isNull : Bool) (k : ℕ), k ≤ c ∧
      k ≤ (if isNull then capNull N α γ t r else capAny N α γ t r) ∧
      Fv N L α γ (m + 1) t r v c =
        Fv N L α γ m (t + 1) (r + 1) (v + if isNull then 1 else 0) k +
          Fv N L α γ m (t + 1) r v (c - k) := by
  simp only [Fv]
  rcases le_total ((range (min c (capNull N α γ t r) + 1)).sup
          (fun k => Fv N L α γ m (t + 1) (r + 1) (v + 1) k + Fv N L α γ m (t + 1) r v (c - k)))
      ((range (min c (capAny N α γ t r) + 1)).sup
          (fun k => Fv N L α γ m (t + 1) (r + 1) v k + Fv N L α γ m (t + 1) r v (c - k))) with h | h
  · obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup (range (min c (capAny N α γ t r) + 1))
      ⟨0, by simp⟩ (fun k => Fv N L α γ m (t + 1) (r + 1) v k + Fv N L α γ m (t + 1) r v (c - k))
    have hk' := Finset.mem_range.mp hk
    refine ⟨false, k, by omega, by simp only [Bool.false_eq_true, ite_false]; omega, ?_⟩
    simp only [Bool.false_eq_true, ite_false, add_zero]
    rw [max_eq_right h, hkeq]
  · obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup (range (min c (capNull N α γ t r) + 1))
      ⟨0, by simp⟩ (fun k => Fv N L α γ m (t + 1) (r + 1) (v + 1) k + Fv N L α γ m (t + 1) r v (c - k))
    have hk' := Finset.mem_range.mp hk
    refine ⟨true, k, by omega, by simp only [ite_true]; omega, ?_⟩
    simp only [ite_true]
    rw [max_eq_left h, hkeq]

/-- **The Bellman value is attained**: for every cell `S` there is an analyst (an explicit
family of commit sets: `e = N/|A|` on `A` at null nodes, `e = 1/level` on `A` at the others)
whose `L ·` total payoff on `S` equals `Fv`. -/
theorem worst_case_attained (N K L : ℕ) (α : ℚ) (γ : ℕ → ℚ) (hL : ∀ i, 1 ≤ i → i ≤ K → i ∣ L) :
    ∀ (m t r v : ℕ), r + m ≤ K → ∀ S : Finset (Fin N),
      ∃ (e : List Bool → Fin N → ℝ) (nl : List Bool → Bool), (∀ u ω, 0 ≤ e u ω) ∧
        (∀ u, nl u = true → ∑ ω, e u ω ≤ N) ∧
        (L : ℝ) * ∑ ω ∈ S,
            pay (r + commits (runFrom (fun _ => true)
                  (cmt (α : ℝ) (fun s => ((γ s : ℚ) : ℝ)) t r e ω) nl m [] v).1)
              (runFrom (fun _ => true)
                  (cmt (α : ℝ) (fun s => ((γ s : ℚ) : ℝ)) t r e ω) nl m [] v).2 =
          (Fv N L α γ m t r v S.card : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro t r v hrm S
    refine ⟨fun _ _ => 0, fun _ => false, fun _ _ => le_rfl, by simp, ?_⟩
    have hdvd : max r 1 ∣ L := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp
      · rw [max_eq_left h]; exact hL r h (by omega)
    have hmax : (0 : ℝ) < max (r : ℝ) 1 := lt_max_of_lt_right one_pos
    simp only [runFrom, commits_nil, add_zero, pay, Fv]
    rw [Finset.sum_const, nsmul_eq_mul]
    push_cast [Nat.cast_div hdvd (by positivity : ((max r 1 : ℕ) : ℝ) ≠ 0)]
    ring
  | succ m ih =>
    intro t r v hrm S
    obtain ⟨isNull, k, hkS, hkcap, hFv⟩ := Fv_choice N L α γ m t r v S.card
    obtain ⟨A, hAS, hAk⟩ := Finset.exists_subset_card_eq (s := S) hkS
    set a : ℚ := lvl α γ t r with ha
    -- the root candidate
    let e0 : Fin N → ℝ := fun ω =>
      if ω ∈ A then (if isNull then (N : ℝ) / k else 1 / (a : ℝ)) else 0
    have hApos : ∀ ω ∈ A, 1 ≤ k ∧ 0 < a ∧ (isNull = true → (k : ℝ) ≤ (a : ℝ) * N) := by
      intro ω hω
      have hk1 : 1 ≤ k := by
        rw [← hAk]; exact Finset.card_pos.mpr ⟨ω, hω⟩
      cases isNull with
      | true =>
        simp only [ite_true] at hkcap
        have h1 : (k : ℚ) ≤ a * N := (Nat.le_floor_iff' (by omega)).mp hkcap
        have h2 : 0 < a := by
          have hN : 0 < N := by
            have := ω.2; omega
          have : (0 : ℚ) < a * N := lt_of_lt_of_le (by exact_mod_cast hk1) h1
          exact pos_of_mul_pos_left this (by exact_mod_cast hN.le)
        exact ⟨hk1, h2, fun _ => by exact_mod_cast h1⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hkcap
        have : 0 < a := by
          unfold capAny at hkcap
          by_contra hnot
          rw [if_neg hnot] at hkcap
          omega
        exact ⟨hk1, this, fun h => absurd h (by simp)⟩
    have he0 : ∀ ω, 0 ≤ e0 ω := by
      intro ω
      simp only [e0]
      split_ifs with h1 h2
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · have := (hApos ω h1).2.1
        exact div_nonneg zero_le_one (by exact_mod_cast this.le)
      · exact le_rfl
    have hsum0 : isNull = true → ∑ ω, e0 ω ≤ N := by
      intro hnull
      by_cases hAe : A = ∅
      · simp [e0, hAe]
      · obtain ⟨ω0, hω0⟩ := Finset.nonempty_iff_ne_empty.mpr hAe
        have hk1 := (hApos ω0 hω0).1
        have : ∑ ω, e0 ω = N := by
          simp only [e0, hnull, ite_true]
          rw [← Finset.sum_filter_add_sum_filter_not univ (fun ω => ω ∈ A)]
          simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [Finset.sum_congr rfl (fun ω hω => if_pos hω), Finset.sum_const, hAk]
          rw [Finset.sum_congr rfl (fun ω hω => if_neg (Finset.mem_filter.mp hω).2)]
          simp only [Finset.sum_const_zero, add_zero, nsmul_eq_mul]
          have : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          field_simp
        exact this.le
    have hc0 : ∀ ω, commitB ((a : ℚ) : ℝ) (e0 ω) = true ↔ ω ∈ A := by
      intro ω
      constructor
      · intro h
        by_contra hω
        have h2 := (commitB_spec h).2
        have h0 : e0 ω = 0 := by simp [e0, hω]
        rw [h0, mul_zero] at h2
        exact absurd h2 (by norm_num)
      · intro hω
        obtain ⟨hk1, hapos, hnull⟩ := hApos ω hω
        simp only [e0, hω, ite_true]
        unfold commitB
        apply decide_eq_true
        have hapos' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hapos
        refine ⟨hapos', ?_⟩
        by_cases hn : isNull = true
        · simp only [hn, ite_true]
          have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
          rw [div_le_div_iff₀ hapos' hk']
          have := hnull hn
          linarith
        · simp only [hn, Bool.false_eq_true, ite_false]
          exact le_rfl
    -- the subtree analysts
    obtain ⟨e1, nl1, he1, hn1, heq1⟩ :=
      ih (t + 1) (r + 1) (v + if isNull then 1 else 0) (by omega) A
    obtain ⟨e2, nl2, he2, hn2, heq2⟩ := ih (t + 1) r v (by omega) (S \ A)
    have hBcard : (S \ A).card = S.card - k := by
      rw [Finset.card_sdiff_of_subset hAS, hAk]
    refine ⟨glueG e0 e1 e2, glueG isNull nl1 nl2, ?_, ?_, ?_⟩
    · intro u ω
      rcases List.eq_nil_or_concat' u with rfl | ⟨w, b, rfl⟩
      · exact he0 ω
      · rw [glueG_snoc]; split_ifs
        · exact he1 w ω
        · exact he2 w ω
    · intro u hu
      rcases List.eq_nil_or_concat' u with rfl | ⟨w, b, rfl⟩
      · rw [glueG_nil] at hu; simpa [glueG_nil] using hsum0 hu
      · rw [glueG_snoc] at hu ⊢
        cases b
        · simp only [Bool.false_eq_true, ite_false] at hu ⊢
          exact hn2 w hu
        · simp only [ite_true] at hu ⊢
          exact hn1 w hu
    · set cf := fun s => ((γ s : ℚ) : ℝ) with hcf
      have hroot : ∀ ω, cmt (α : ℝ) cf t r (glueG e0 e1 e2) ω [] = true ↔ ω ∈ A := by
        intro ω
        have : cmt (α : ℝ) cf t r (glueG e0 e1 e2) ω [] = commitB ((a : ℚ) : ℝ) (e0 ω) := by
          simp only [cmt, commits_nil, add_zero, List.length_nil, glueG_nil, hcf]
          rw [lev_cast]
        rw [this]; exact hc0 ω
      have hA : ∀ ω ∈ A,
          pay (r + commits (runFrom (fun _ => true) (cmt (α : ℝ) cf t r (glueG e0 e1 e2) ω)
            (glueG isNull nl1 nl2) (m + 1) [] v).1)
            (runFrom (fun _ => true) (cmt (α : ℝ) cf t r (glueG e0 e1 e2) ω)
            (glueG isNull nl1 nl2) (m + 1) [] v).2 =
          pay (r + 1 + commits (runFrom (fun _ => true) (cmt (α : ℝ) cf (t + 1) (r + 1) e1 ω) nl1
              m [] (v + if isNull = true then 1 else 0)).1)
            (runFrom (fun _ => true) (cmt (α : ℝ) cf (t + 1) (r + 1) e1 ω) nl1 m []
              (v + if isNull = true then 1 else 0)).2 := by
        intro ω hω
        rw [pay_run_succ, (hroot ω).mpr hω]
        have h1 : (fun x => glueG e0 e1 e2 (x ++ [true])) = e1 := by
          funext x; simp [glueG_snoc]
        have h2 : (fun x => glueG isNull nl1 nl2 (x ++ [true])) = nl1 := by
          funext x; simp [glueG_snoc]
        simp only [tailRun, h1, h2, glueG_nil, ite_true, Bool.true_and]
      have hB : ∀ ω ∈ S \ A,
          pay (r + commits (runFrom (fun _ => true) (cmt (α : ℝ) cf t r (glueG e0 e1 e2) ω)
            (glueG isNull nl1 nl2) (m + 1) [] v).1)
            (runFrom (fun _ => true) (cmt (α : ℝ) cf t r (glueG e0 e1 e2) ω)
            (glueG isNull nl1 nl2) (m + 1) [] v).2 =
          pay (r + commits (runFrom (fun _ => true) (cmt (α : ℝ) cf (t + 1) r e2 ω) nl2 m [] v).1)
            (runFrom (fun _ => true) (cmt (α : ℝ) cf (t + 1) r e2 ω) nl2 m [] v).2 := by
        intro ω hω
        have hωA : ω ∉ A := (Finset.mem_sdiff.mp hω).2
        have hfalse : cmt (α : ℝ) cf t r (glueG e0 e1 e2) ω [] = false := by
          by_contra hne
          exact hωA ((hroot ω).mp (by simpa using hne))
        rw [pay_run_succ, hfalse]
        have h1 : (fun x => glueG e0 e1 e2 (x ++ [false])) = e2 := by
          funext x; simp [glueG_snoc]
        have h2 : (fun x => glueG isNull nl1 nl2 (x ++ [false])) = nl2 := by
          funext x; simp [glueG_snoc]
        simp only [tailRun, h1, h2, glueG_nil, Bool.false_eq_true, ite_false, Bool.false_and,
          add_zero]
      rw [← Finset.sum_sdiff hAS, Finset.sum_congr rfl hB, Finset.sum_congr rfl hA, mul_add,
        heq2, heq1, hFv, hBcard, hAk]
      push_cast
      ring


/-! #### Result 3: the exact worst case -/

/-- FDR of the analyst `(e, nl)` that queries `K` times on a panel of `N` equally likely outcomes,
with plain e-LOND levels `min(1, α (r + 1) γ_t)` (`g(u) = γ_{|u|+1}`, `γ t = γ_t`). -/
noncomputable def plainFdr (N K : ℕ) (α : ℚ) (γ : ℕ → ℚ) (e : List Bool → Fin N → ℝ)
    (nl : List Bool → Bool) : ℝ :=
  ∑ ω, (1 / (N : ℝ)) * panelFdp (α : ℝ) (fun u => ((γ (u.length + 1) : ℚ) : ℝ)) K
    (fun _ => true) nl e ω

lemma panelFdp_eq_pay {Ω : Type*} (α : ℝ) (γ : ℕ → ℝ) (K : ℕ) (nl : List Bool → Bool)
    (e : List Bool → Ω → ℝ) (ω : Ω) :
    panelFdp α (fun u => γ (u.length + 1)) K (fun _ => true) nl e ω =
      pay (0 + commits (runFrom (fun _ => true) (cmt α γ 0 0 e ω) nl K [] 0).1)
        (runFrom (fun _ => true) (cmt α γ 0 0 e ω) nl K [] 0).2 := by
  have h : (fun u => commitB (lev α (commits u) (γ (u.length + 1))) (e u ω)) =
      cmt α γ 0 0 e ω := by
    funext u; simp [cmt]
  unfold panelFdp panelRun pay
  rw [h, zero_add]

/-- **Result 3 (general form).** On `N ≥ 1` equally likely outcomes, `K` queries, plain e-LOND
levels, the worst case over all analysts and all valid e-variables (`E[e_u] ≤ 1` at null nodes,
arbitrary at the others) is attained and equals the scaled Bellman value `Fv / (L N)`. -/
theorem plain_worst_case (N K L : ℕ) (hN : 0 < N) (hLpos : 0 < L) (α : ℚ) (γ : ℕ → ℚ)
    (hL : ∀ i, 1 ≤ i → i ≤ K → i ∣ L) :
    IsGreatest {x : ℝ | ∃ (e : List Bool → Fin N → ℝ) (nl : List Bool → Bool),
        (∀ u ω, 0 ≤ e u ω) ∧ (∀ u, nl u = true → ∑ ω, (1 / (N : ℝ)) * e u ω ≤ 1) ∧
        x = plainFdr N K α γ e nl}
      ((Fv N L α γ K 0 0 0 N : ℝ) / (L * N)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hconv : ∀ (e : List Bool → Fin N → ℝ) (u : List Bool),
      ∑ ω, (1 / (N : ℝ)) * e u ω ≤ 1 ↔ ∑ ω, e u ω ≤ N := by
    intro e u
    rw [← Finset.mul_sum, one_div, inv_mul_le_iff₀ hNr, mul_one]
  have hfdr : ∀ (e : List Bool → Fin N → ℝ) (nl : List Bool → Bool),
      plainFdr N K α γ e nl = (1 / (N : ℝ)) * ∑ ω ∈ (Finset.univ : Finset (Fin N)),
        pay (0 + commits (runFrom (fun _ => true)
              (cmt (α : ℝ) (fun s => ((γ s : ℚ) : ℝ)) 0 0 e ω) nl K [] 0).1)
          (runFrom (fun _ => true) (cmt (α : ℝ) (fun s => ((γ s : ℚ) : ℝ)) 0 0 e ω) nl K [] 0).2 := by
    intro e nl
    unfold plainFdr
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [panelFdp_eq_pay (α : ℝ) (fun s => ((γ s : ℚ) : ℝ)) K nl e ω]
  constructor
  · obtain ⟨e, nl, he, hn, heq⟩ := worst_case_attained N K L α γ hL K 0 0 0 (by omega) Finset.univ
    refine ⟨e, nl, he, fun u hu => (hconv e u).mpr (hn u hu), ?_⟩
    rw [hfdr]
    simp only [Finset.card_univ, Fintype.card_fin] at heq
    field_simp
    linarith
  · rintro x ⟨e, nl, he, hn, rfl⟩
    have h := worst_case_le N K L α γ hL K 0 0 0 (by omega) e nl he
      (fun u hu => (hconv e u).mp (hn u hu)) Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rw [hfdr, le_div_iff₀ (by positivity)]
    have key : ∀ s : ℝ, 1 / (N : ℝ) * s * (L * N) = L * s := fun s => by field_simp
    exact (le_of_eq (key _)).trans h

/-- The tabulated value is the Bellman value. -/
lemma tabVal_eq_Fv (N K L : ℕ) (α : ℚ) (γ : ℕ → ℚ) :
    tabVal N K L α γ = Fv N L α γ K 0 0 0 N := by
  have := (tabL_spec N K L α γ K 0 0 (by omega) le_rfl).2 N le_rfl
  simpa [tabVal] using this


/-- `γ_t = 1/(t(t+1))`. -/
def harmGamma (t : ℕ) : ℚ := 1 / ((t : ℚ) * ((t : ℚ) + 1))

/-- The set of FDR values attained by valid analysts on `N` equally likely outcomes. -/
def plainSet (N K : ℕ) (α : ℚ) (γ : ℕ → ℚ) : Set ℝ :=
  {x : ℝ | ∃ (e : List Bool → Fin N → ℝ) (nl : List Bool → Bool),
    (∀ u ω, 0 ≤ e u ω) ∧ (∀ u, nl u = true → ∑ ω, (1 / (N : ℝ)) * e u ω ≤ 1) ∧
    x = plainFdr N K α γ e nl}

lemma result3_of_tab (K L val : ℕ) (hLpos : 0 < L) (hL : ∀ i, 1 ≤ i → i ≤ K → i ∣ L)
    (htab : tabVal 256 K L (1 / 10) harmGamma = val) :
    IsGreatest (plainSet 256 K (1 / 10) harmGamma) ((val : ℝ) / (L * 256)) := by
  have := plain_worst_case 256 K L (by norm_num) hLpos (1 / 10) harmGamma hL
  rw [← tabVal_eq_Fv, htab] at this
  exact this


/-! ### Result 4: retiring each panel at its first commit is not enough with fresh panels -/

/-- Start (offset of the first point) of block `d` (1-based) in the list of block sizes. -/
def blkStart (bs : List ℕ) (d : ℕ) : ℕ := (bs.take (d - 1)).sum

/-- Size of block `d` (1-based); `0` beyond the list. -/
def blkSize (bs : List ℕ) (d : ℕ) : ℕ := bs.getD (d - 1) 0

lemma blkStart_succ (bs : List ℕ) {d : ℕ} (hd : 1 ≤ d) :
    blkStart bs (d + 1) = blkStart bs d + blkSize bs d := by
  unfold blkStart blkSize
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_cases h : e < bs.length
  · rw [List.sum_take_succ _ _ h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by omega), List.take_of_length_le (by omega),
      List.take_of_length_le (by omega)]
    simp

lemma blkStart_len (bs : List ℕ) : blkStart bs (bs.length + 1) = bs.sum := by
  simp [blkStart]

lemma run_hit (cont c nl : List Bool → Bool)
    (hcont : ∀ u, cont u = true ↔ ∀ b ∈ u, b = false) (d v : ℕ)
    (hcd : c (List.replicate d false) = true) (hnld : nl (List.replicate d false) = true) :
    ∀ fuel, 1 ≤ fuel →
      runFrom cont c nl fuel (List.replicate d false) v = (true :: List.replicate d false, v + 1) := by
  intro fuel hf
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have h1 : cont (List.replicate d false) = true := (hcont _).mpr (by simp [List.mem_replicate])
  have hnc : ¬ cont (true :: List.replicate d false) = true := by
    rw [hcont]; intro h; exact absurd (h true (by simp)) (by simp)
  rw [runFrom, if_pos h1, hcd, hnld]
  cases f with
  | zero => simp [runFrom]
  | succ f => simp [runFrom, hnc]

lemma run_miss (cont c nl : List Bool → Bool)
    (hcont : ∀ u, cont u = true ↔ ∀ b ∈ u, b = false) (d v : ℕ)
    (hcd : c (List.replicate d false) = false) (f : ℕ) :
    runFrom cont c nl (f + 1) (List.replicate d false) v =
      runFrom cont c nl f (List.replicate (d + 1) false) v := by
  have h1 : cont (List.replicate d false) = true := (hcont _).mpr (by simp [List.mem_replicate])
  rw [runFrom, if_pos h1, hcd]
  simp [List.replicate_succ]

/-- The all-false run of the retiring analyst: the first block containing `p` commits. -/
lemma run_blocks (bs : List ℕ) (p : ℕ) (hp : p < bs.sum) (cont c nl : List Bool → Bool)
    (hcont : ∀ u, cont u = true ↔ ∀ b ∈ u, b = false)
    (hc : ∀ d, 1 ≤ d → d ≤ bs.length → c (List.replicate d false) =
      decide (blkStart bs d ≤ p ∧ p < blkStart bs d + blkSize bs d))
    (hnl : ∀ d, 1 ≤ d → nl (List.replicate d false) = true) :
    ∀ (k d v : ℕ), bs.length - d = k → 1 ≤ d → d ≤ bs.length → blkStart bs d ≤ p →
      ∃ d', d ≤ d' ∧ d' ≤ bs.length ∧ ∀ fuel, d' - d + 1 ≤ fuel →
        runFrom cont c nl fuel (List.replicate d false) v =
          (true :: List.replicate d' false, v + 1) := by
  intro k
  induction k with
  | zero =>
    intro d v hk hd1 hd2 hstart
    have hdl : d = bs.length := by omega
    subst hdl
    have hin : p < blkStart bs bs.length + blkSize bs bs.length := by
      rw [← blkStart_succ bs hd1, blkStart_len]; exact hp
    refine ⟨bs.length, le_rfl, le_rfl, fun fuel hf => ?_⟩
    exact run_hit cont c nl hcont _ v (by rw [hc _ hd1 le_rfl]; simp [hstart, hin]) (hnl _ hd1) fuel
      (by omega)
  | succ k ih =>
    intro d v hk hd1 hd2 hstart
    by_cases hin : p < blkStart bs d + blkSize bs d
    · refine ⟨d, le_rfl, hd2, fun fuel hf => ?_⟩
      exact run_hit cont c nl hcont _ v (by rw [hc _ hd1 hd2]; simp [hstart, hin]) (hnl _ hd1) fuel
        (by omega)
    · have hmiss : c (List.replicate d false) = false := by
        rw [hc _ hd1 hd2]; simp [hin]
      have hstart' : blkStart bs (d + 1) ≤ p := by
        rw [blkStart_succ bs hd1]; omega
      obtain ⟨d', hd'1, hd'2, hrun⟩ := ih (d + 1) v (by omega) (by omega) (by omega) hstart'
      refine ⟨d', by omega, hd'2, fun fuel hf => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [run_miss cont c nl hcont d v hmiss f]
      exact hrun f (by omega)


/-- Level `min(1, α (j + 1) ψ)` at the node with `j` earlier commits and within-panel depth `d`. -/
def aLev (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ) (j d : ℕ) : ℚ :=
  min 1 (α * ((j : ℚ) + 1) * ψ j d (j + d))

/-- Block sizes: block `d` has the size `min(cap d, remaining)`. -/
def blocksAux (cap : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, rem, d => min (cap d) rem :: blocksAux cap n (rem - min (cap d) rem) (d + 1)

/-- Block sizes of panel `j` (0-based): depths `1, …, K - j - 1`, each at most `⌊level · N⌋`,
total at most `N`. -/
def blocks (N K : ℕ) (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ) (j : ℕ) : List ℕ :=
  blocksAux (fun d => ⌊aLev α ψ j d * N⌋₊) (K - j - 1) N 1

/-- Size of the left-over cell of panel `j`. -/
def mOf (N K : ℕ) (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ) (j : ℕ) : ℕ := (blocks N K α ψ j).sum

lemma blocksAux_length (cap : ℕ → ℕ) : ∀ n rem d, (blocksAux cap n rem d).length = n := by
  intro n; induction n with
  | zero => intro rem d; rfl
  | succ n ih => intro rem d; simp [blocksAux, ih]

lemma blocksAux_sum_le (cap : ℕ → ℕ) : ∀ n rem d, (blocksAux cap n rem d).sum ≤ rem := by
  intro n; induction n with
  | zero => intro rem d; simp [blocksAux]
  | succ n ih =>
    intro rem d
    simp only [blocksAux, List.sum_cons]
    have := ih (rem - min (cap d) rem) (d + 1)
    have h2 : min (cap d) rem ≤ rem := min_le_right _ _
    omega

lemma blocksAux_get_le (cap : ℕ → ℕ) : ∀ n rem d i, (blocksAux cap n rem d).getD i 0 ≤ cap (d + i) := by
  intro n; induction n with
  | zero => intro rem d i; simp [blocksAux]
  | succ n ih =>
    intro rem d i
    cases i with
    | zero => simp [blocksAux]
    | succ i =>
      simp only [blocksAux, List.getD_cons_succ]
      have := ih (rem - min (cap d) rem) (d + 1) i
      rwa [show d + (i + 1) = d + 1 + i by omega]

lemma blkSize_blocks_le (N K : ℕ) (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ) (j d : ℕ) (hd : 1 ≤ d) :
    blkSize (blocks N K α ψ j) d ≤ ⌊aLev α ψ j d * N⌋₊ := by
  unfold blkSize blocks
  have := blocksAux_get_le (fun d => ⌊aLev α ψ j d * N⌋₊) (K - j - 1) N 1 (d - 1)
  simpa [show 1 + (d - 1) = d by omega] using this

lemma mOf_le (N K : ℕ) (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ) (j : ℕ) : mOf N K α ψ j ≤ N :=
  blocksAux_sum_le _ _ _ _

/-- Whether all earlier panels committed on their first candidate (none was left over). -/
def aliveFrom {N : ℕ} (m : ℕ → ℕ) : ℕ → List (Fin N) → Bool
  | _, [] => true
  | i, ω :: rest => decide (m i ≤ ω.val) && aliveFrom m (i + 1) rest

def alive {N : ℕ} (m : ℕ → ℕ) (H : List (Fin N)) : Bool := aliveFrom m 0 H

lemma aliveFrom_append {N : ℕ} (m : ℕ → ℕ) :
    ∀ (H : List (Fin N)) (i : ℕ) (ω : Fin N),
      aliveFrom m i (H ++ [ω]) = (aliveFrom m i H && decide (m (i + H.length) ≤ ω.val)) := by
  intro H
  induction H with
  | nil => intro i ω; simp [aliveFrom]
  | cons a H ih =>
    intro i ω
    simp only [List.cons_append, aliveFrom, ih, List.length_cons, Bool.and_assoc]
    rw [show i + 1 + H.length = i + (H.length + 1) by omega]

lemma alive_append {N : ℕ} (m : ℕ → ℕ) (H : List (Fin N)) (ω : Fin N) :
    alive m (H ++ [ω]) = (alive m H && decide (m H.length ≤ ω.val)) := by
  simp [alive, aliveFrom_append]

/-- **The explicit analyst of Result 4.** Panel `j` (0-based, after `j` committed panels): the
first candidate is genuinely better (not null; `e = 1/level` off the left-over cell, which has
`m_j` points); if it does not commit, the analyst proposes null candidates committing on disjoint
blocks of the left-over cell (`e = N/|B|` on block `B`, sizes from `blocks`) and stops after the
first commit; once a panel was left over, it stops for good. -/
noncomputable def attacker (N K : ℕ) (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ) : Analyst (Fin N) where
  e H u ω :=
    if alive (mOf N K α ψ) H = true then
      (if u = [] then
        (if mOf N K α ψ H.length ≤ ω.val then 1 / ((aLev α ψ H.length 0 : ℚ) : ℝ) else 0)
      else if (∀ b ∈ u, b = false) then
        (if blkStart (blocks N K α ψ H.length) u.length ≤ ω.val ∧
            ω.val < blkStart (blocks N K α ψ H.length) u.length +
              blkSize (blocks N K α ψ H.length) u.length ∧
            0 < blkSize (blocks N K α ψ H.length) u.length then
          (N : ℝ) / (blkSize (blocks N K α ψ H.length) u.length : ℝ)
        else 0)
      else 0)
    else 0
  nul _ u := decide (u ≠ [])
  cont H u := alive (mOf N K α ψ) H && u.all (fun b => !b)


/-- Level factor of the plain/budgeted controller: `φ H u T = ψ(|H|, |u|, T)`. -/
def phiA {N : ℕ} (ψ : ℕ → ℕ → ℕ → ℚ) : List (Fin N) → List Bool → ℕ → ℝ :=
  fun H u T => ((ψ H.length u.length T : ℚ) : ℝ)

lemma lev_aLev (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ) (j d : ℕ) :
    lev (α : ℝ) (j + 0) ((ψ j d (j + d) : ℚ) : ℝ) = ((aLev α ψ j d : ℚ) : ℝ) := by
  unfold lev aLev
  push_cast
  simp

lemma commits_replicate_false (d : ℕ) : commits (List.replicate d false) = 0 := by
  simp [commits, List.count_replicate]

lemma commitB_zero (a : ℝ) : commitB a 0 = false := by
  cases h : commitB a 0 with
  | false => rfl
  | true => have := (commitB_spec h).2; norm_num at this

/-- `commitB a (N / b) = true` when `1 ≤ b`, `0 < N` and `b ≤ ⌊a N⌋`. -/
lemma commitB_block (N b : ℕ) (q : ℚ) (hN : 0 < N) (hb : 1 ≤ b) (hbq : b ≤ ⌊q * N⌋₊) :
    commitB (q : ℝ) ((N : ℝ) / (b : ℝ)) = true := by
  have h1 : (b : ℚ) ≤ q * N := (Nat.le_floor_iff' (by omega)).mp hbq
  have hq : 0 < q := by
    have : (0 : ℚ) < q * N := lt_of_lt_of_le (by exact_mod_cast hb) h1
    exact pos_of_mul_pos_left this (by exact_mod_cast hN.le)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have h1r : (b : ℝ) ≤ q * N := by exact_mod_cast h1
  unfold commitB
  apply decide_eq_true
  refine ⟨hqr, ?_⟩
  rw [div_le_div_iff₀ hqr hbr]
  linarith

lemma runFrom_step (cont c nl : List Bool → Bool) (f : ℕ) (u : List Bool) (v : ℕ)
    (h : cont u = true) :
    runFrom cont c nl (f + 1) u v =
      runFrom cont c nl f (c u :: u) (v + if (c u && nl u) = true then 1 else 0) := by
  simp [runFrom, h]

/-- On an alive history the retiring analyst's panel run is: first candidate commits (off the
left-over cell), or the left-over cell is covered by null blocks and exactly one commits. -/
theorem panel_alive {N : ℕ} (hN : 0 < N) (K : ℕ) (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ)
    (hpos : ∀ j, j < K → 0 < aLev α ψ j 0) (H : List (Fin N))
    (hH : alive (mOf N K α ψ) H = true) (hj : H.length < K) (ω : Fin N) :
    (mOf N K α ψ H.length ≤ ω.val →
      panelOut (attacker N K α ψ) (α : ℝ) K (phiA ψ) H ω H.length H.length = ([true], 0)) ∧
    (ω.val < mOf N K α ψ H.length → ∃ d,
      panelOut (attacker N K α ψ) (α : ℝ) K (phiA ψ) H ω H.length H.length =
        (true :: List.replicate d false, 1)) := by
  have hcont : ∀ u, (attacker N K α ψ).cont H u = true ↔ ∀ b ∈ u, b = false := by
    intro u
    simp [attacker, hH]
  have hcont0 : (attacker N K α ψ).cont H [] = true := (hcont []).mpr (by simp)
  have hnil_e : (attacker N K α ψ).e H [] ω =
      if mOf N K α ψ H.length ≤ ω.val then 1 / ((aLev α ψ H.length 0 : ℚ) : ℝ) else 0 := by
    simp [attacker, hH]
  have hnl0 : (attacker N K α ψ).nul H [] = false := by simp [attacker]
  have hc_nil : commitB (lev (α : ℝ) (H.length + commits [])
        (phiA ψ H [] (H.length + ([] : List Bool).length))) ((attacker N K α ψ).e H [] ω) =
      decide (mOf N K α ψ H.length ≤ ω.val) := by
    have hl : lev (α : ℝ) (H.length + commits [])
        (phiA ψ H [] (H.length + ([] : List Bool).length)) =
        ((aLev α ψ H.length 0 : ℚ) : ℝ) := by
      have := lev_aLev α ψ H.length 0
      simpa [phiA] using this
    rw [hl, hnil_e]
    by_cases hmj : mOf N K α ψ H.length ≤ ω.val
    · simp only [hmj, ite_true, decide_true]
      unfold commitB
      apply decide_eq_true
      have hq : (0 : ℝ) < ((aLev α ψ H.length 0 : ℚ) : ℝ) := by exact_mod_cast hpos _ hj
      exact ⟨hq, le_rfl⟩
    · simp only [hmj, ite_false, decide_false]
      exact commitB_zero _
  have hstep := runFrom_step ((attacker N K α ψ).cont H)
    (fun u => commitB (lev (α : ℝ) (H.length + commits u) (phiA ψ H u (H.length + u.length)))
      ((attacker N K α ψ).e H u ω)) ((attacker N K α ψ).nul H) (K - 1) [] 0 hcont0
  rw [Nat.sub_add_cancel (by omega)] at hstep
  unfold panelOut
  rw [hstep]
  simp only [hc_nil, hnl0, Bool.and_false, Bool.false_eq_true, ite_false, add_zero, zero_add]
  refine ⟨fun hmj => ?_, fun hmj => ?_⟩
  · simp only [hmj, decide_true]
    cases hK1 : K - 1 with
    | zero => simp [runFrom]
    | succ f =>
      have hnc : ¬ (attacker N K α ψ).cont H [true] = true := by
        rw [hcont]; intro h; exact absurd (h true (by simp)) (by simp)
      simp [runFrom, hnc]
  · have hmj' : ¬ mOf N K α ψ H.length ≤ ω.val := by omega
    simp only [hmj', decide_false]
    have hrep : ([false] : List Bool) = List.replicate 1 false := rfl
    rw [hrep]
    have hlen : (blocks N K α ψ H.length).length = K - H.length - 1 := by
      simp only [blocks]; exact blocksAux_length _ _ _ _
    by_cases hlen0 : (blocks N K α ψ H.length).length = 0
    · exfalso
      have : mOf N K α ψ H.length = 0 := by
        have : blocks N K α ψ H.length = [] := List.length_eq_zero_iff.mp hlen0
        simp [mOf, this]
      omega
    · obtain ⟨d', hd1, hd2, hrun⟩ := run_blocks (blocks N K α ψ H.length) ω.val hmj
        ((attacker N K α ψ).cont H)
        (fun u => commitB (lev (α : ℝ) (H.length + commits u)
          (phiA ψ H u (H.length + u.length))) ((attacker N K α ψ).e H u ω))
        ((attacker N K α ψ).nul H) hcont
        (fun d hd1 hd2 => by
          have hdc : commits (List.replicate d false) = 0 := commits_replicate_false d
          have hl : lev (α : ℝ) (H.length + commits (List.replicate d false))
              (phiA ψ H (List.replicate d false) (H.length + (List.replicate d false).length)) =
              ((aLev α ψ H.length d : ℚ) : ℝ) := by
            have := lev_aLev α ψ H.length d
            simpa [phiA, hdc] using this
          rw [hl]
          have hrne : List.replicate d false ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          have he : (attacker N K α ψ).e H (List.replicate d false) ω =
              if blkStart (blocks N K α ψ H.length) d ≤ ω.val ∧
                  ω.val < blkStart (blocks N K α ψ H.length) d +
                    blkSize (blocks N K α ψ H.length) d ∧
                  0 < blkSize (blocks N K α ψ H.length) d then
                (N : ℝ) / (blkSize (blocks N K α ψ H.length) d : ℝ) else 0 := by
            simp [attacker, hH, hrne]
          rw [he]
          by_cases hin : blkStart (blocks N K α ψ H.length) d ≤ ω.val ∧
              ω.val < blkStart (blocks N K α ψ H.length) d +
                blkSize (blocks N K α ψ H.length) d ∧
              0 < blkSize (blocks N K α ψ H.length) d
          · rw [if_pos hin]
            have hb := blkSize_blocks_le N K α ψ H.length d hd1
            rw [commitB_block N _ _ hN hin.2.2 hb]
            simp [hin.1, hin.2.1]
          · rw [if_neg hin, commitB_zero]
            have : ¬ (blkStart (blocks N K α ψ H.length) d ≤ ω.val ∧
                ω.val < blkStart (blocks N K α ψ H.length) d +
                  blkSize (blocks N K α ψ H.length) d) := by
              intro h; exact hin ⟨h.1, h.2, by omega⟩
            simp [this])
        (fun d hd => by
          simp [attacker, List.replicate_eq_nil_iff]
          omega)
        ((blocks N K α ψ H.length).length - 1) 1 0 (by omega) le_rfl (by omega)
        (by simp [blkStart])
      refine ⟨d', ?_⟩
      have := hrun (K - 1) (by omega)
      simpa using this


lemma panel_dead {N : ℕ} (K : ℕ) (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ) (H : List (Fin N))
    (hH : alive (mOf N K α ψ) H = false) (ω : Fin N) (R0 T0 : ℕ) :
    panelOut (attacker N K α ψ) (α : ℝ) K (phiA ψ) H ω R0 T0 = ([], 0) := by
  unfold panelOut
  have hc : (attacker N K α ψ).cont H [] = false := by simp [attacker, hH]
  cases K with
  | zero => simp [runFrom]
  | succ f => simp [runFrom, hc]

lemma proc_dead {N : ℕ} (K : ℕ) (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ) :
    ∀ (rest H : List (Fin N)) (R V T : ℕ), alive (mOf N K α ψ) H = false →
      proc (attacker N K α ψ) (α : ℝ) K (phiA ψ) H rest R V T = (R, V) := by
  intro rest
  induction rest with
  | nil => intro H R V T _; simp [proc]
  | cons ω rest ih =>
    intro H R V T hH
    rw [proc, panel_dead K α ψ H hH ω R T]
    simp only [commits_nil, add_zero, List.length_nil]
    exact ih _ _ _ _ (by simp [alive_append, hH])

lemma exS_const' {Ω : Type*} [Fintype Ω] (P : ℕ → Ω → ℝ) (hP1 : ∀ j, ∑ ω, P j ω = 1) (c : ℝ) :
    ∀ (n : ℕ) (H : List Ω), ExS P n H (fun _ => c) = c := by
  intro n
  induction n with
  | zero => intro H; simp [ExS]
  | succ n ih => intro H; simp [ExS, ih, ← Finset.sum_mul, hP1]

/-- The closed form of Result 4 (recursive form): `m_j = |left-over cell of panel j|`,
`FDR = ∑_j ρ_j (m_j/N)/(j+1)` with `ρ_j = ∏_{i<j} (1 - m_i/N)`. -/
def cfS (N K : ℕ) (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | n + 1, j => ((mOf N K α ψ j : ℚ) / N) * (1 / ((j : ℚ) + 1)) +
      (1 - (mOf N K α ψ j : ℚ) / N) * cfS N K α ψ n (j + 1)

lemma card_filter_le_fin (N m : ℕ) (hm : m ≤ N) :
    (Finset.univ.filter (fun ω : Fin N => ω.val < m)).card = m := by
  have := Fin.card_filter_val_lt (n := N) (m := m)
  simpa [min_eq_right hm] using this

theorem exS_attacker {N : ℕ} (hN : 0 < N) (K : ℕ) (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ)
    (hpos : ∀ j, j < K → 0 < aLev α ψ j 0) :
    ∀ (n : ℕ) (H : List (Fin N)), alive (mOf N K α ψ) H = true → H.length + n ≤ K →
      ExS (fun _ _ => 1 / (N : ℝ)) n H
        (fun s => ((proc (attacker N K α ψ) (α : ℝ) K (phiA ψ) H s H.length 0 H.length).2 : ℝ) /
          max ((proc (attacker N K α ψ) (α : ℝ) K (phiA ψ) H s H.length 0 H.length).1 : ℝ) 1) =
        (cfS N K α ψ n H.length : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hP1 : ∀ j : ℕ, ∑ _ω : Fin N, (1 / (N : ℝ)) = 1 := by
    intro j; simp; field_simp
  intro n
  induction n with
  | zero =>
    intro H _ _
    simp [ExS, proc, cfS]
  | succ n ih =>
    intro H hH hHn
    have hjK : H.length < K := by omega
    have hm : mOf N K α ψ H.length ≤ N := mOf_le N K α ψ H.length
    simp only [ExS]
    have hterm : ∀ ω : Fin N,
        ExS (fun _ _ => 1 / (N : ℝ)) n (H ++ [ω]) (fun s =>
          ((proc (attacker N K α ψ) (α : ℝ) K (phiA ψ) H (ω :: s) H.length 0 H.length).2 : ℝ) /
            max ((proc (attacker N K α ψ) (α : ℝ) K (phiA ψ) H (ω :: s) H.length 0 H.length).1 : ℝ)
              1) =
        if mOf N K α ψ H.length ≤ ω.val then (cfS N K α ψ n (H.length + 1) : ℝ) else 1 / (((H.length : ℕ) : ℝ) + 1) := by
      intro ω
      obtain ⟨hA1, hA2⟩ := panel_alive hN K α ψ hpos H hH hjK ω
      by_cases hmj : mOf N K α ψ H.length ≤ ω.val
      · rw [if_pos hmj]
        have ho := hA1 hmj
        have halive : alive (mOf N K α ψ) (H ++ [ω]) = true := by
          simp [alive_append, hH, hmj]
        have := ih (H ++ [ω]) halive (by simp; omega)
        simp only [List.length_append, List.length_singleton] at this
        have hc1 : commits [true] = 1 := by simp [commits]
        simp only [proc, ho, hc1]
        simpa using this
      · rw [if_neg hmj]
        obtain ⟨d, ho⟩ := hA2 (by omega)
        have hdead : alive (mOf N K α ψ) (H ++ [ω]) = false := by
          simp [alive_append, hmj]
        simp only [proc, ho]
        have hp : ∀ s, proc (attacker N K α ψ) (α : ℝ) K (phiA ψ) (H ++ [ω]) s
            (H.length + commits (true :: List.replicate d false)) (0 + 1)
            (H.length + (true :: List.replicate d false).length) =
            (H.length + commits (true :: List.replicate d false), 0 + 1) := fun s =>
          proc_dead K α ψ s _ _ _ _ hdead
        simp only [hp]
        rw [exS_const' (fun _ _ => 1 / (N : ℝ)) hP1]
        simp only [commits_cons, commits_replicate_false, ite_true, zero_add]
        simp
    simp_rw [hterm]
    have hsplit : ∑ ω : Fin N, 1 / (N : ℝ) *
        (if mOf N K α ψ H.length ≤ ω.val then (cfS N K α ψ n (H.length + 1) : ℝ) else 1 / (((H.length : ℕ) : ℝ) + 1)) =
        ((N - mOf N K α ψ H.length : ℕ) : ℝ) / N * (cfS N K α ψ n (H.length + 1) : ℝ) +
          ((mOf N K α ψ H.length : ℕ) : ℝ) / N * (1 / (((H.length : ℕ) : ℝ) + 1)) := by
      rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
        nsmul_eq_mul]
      have h1 : (Finset.univ.filter (fun ω : Fin N => mOf N K α ψ H.length ≤ ω.val)).card =
          N - mOf N K α ψ H.length := by
        have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
          (fun ω : Fin N => ω.val < mOf N K α ψ H.length)
        have h2 := card_filter_le_fin N (mOf N K α ψ H.length) hm
        have h3 : (Finset.univ.filter (fun ω : Fin N => mOf N K α ψ H.length ≤ ω.val)) =
            Finset.univ.filter (fun ω : Fin N => ¬ ω.val < mOf N K α ψ H.length) := by
          ext ω; simp
        rw [h3]
        simp only [Finset.card_univ, Fintype.card_fin] at hc
        omega
      have h4 : (Finset.univ.filter (fun ω : Fin N => ¬ mOf N K α ψ H.length ≤ ω.val)).card =
          mOf N K α ψ H.length := by
        have h3 : (Finset.univ.filter (fun ω : Fin N => ¬ mOf N K α ψ H.length ≤ ω.val)) =
            Finset.univ.filter (fun ω : Fin N => ω.val < mOf N K α ψ H.length) := by
          ext ω; simp
        rw [h3]; exact card_filter_le_fin N _ hm
      rw [h1, h4]
      ring
    rw [hsplit]
    simp only [cfS]
    push_cast [Nat.cast_sub hm]
    field_simp
    ring


/-- FDR of the explicit analyst of Result 4 against the fresh-panel controller: `K` independent
panels of `N` equally likely outcomes, `K` panels in total, global commit count `R`, level factor
`ψ(|H|, |u|, T)` at the query with global index `T + 1`. -/
noncomputable def result4Fdr (N K : ℕ) (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ) : ℝ :=
  ∑ x : Fin K → Fin N, (∏ _j : Fin K, 1 / (N : ℝ)) *
    fdp (attacker N K α ψ) (α : ℝ) K (phiA ψ) (List.ofFn x)

/-- **Result 4, mechanism (exact closed form).** For `N ≥ 1` equally likely outcomes per panel, a
positive level for the first candidate of every panel, the explicit analyst has
`FDR = ∑_j ρ_j (m_j/N)/(j+1)`, `ρ_j = ∏_{i<j} (1 - m_i/N)`, `m_j` the size of the left-over cell
(the total of the null blocks), in its recursive form `cfS`. -/
theorem result4_fdr {N : ℕ} (hN : 0 < N) (K : ℕ) (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ)
    (hpos : ∀ j, j < K → 0 < aLev α ψ j 0) :
    result4Fdr N K α ψ = (cfS N K α ψ K 0 : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hP1 : ∀ j : ℕ, ∑ _ω : Fin N, (1 / (N : ℝ)) = 1 := by
    intro j; simp; field_simp
  have h := sum_pi_eq_exS (fun (_ : ℕ) (_ : Fin N) => 1 / (N : ℝ)) K []
    (fdp (attacker N K α ψ) (α : ℝ) K (phiA ψ))
  have h2 := exS_attacker hN K α ψ hpos K [] (by simp [alive, aliveFrom]) (by simp)
  unfold result4Fdr
  simp only [List.length_nil, zero_add] at h h2
  rw [h]
  exact h2

/-- The sum form `∑_j ρ_j (m_j/N)/(j+1)` of the closed form. -/
lemma cfS_eq_sum (N K : ℕ) (α : ℚ) (ψ : ℕ → ℕ → ℕ → ℚ) :
    ∀ n j, cfS N K α ψ n j = ∑ i ∈ range n,
      (∏ l ∈ range i, (1 - (mOf N K α ψ (j + l) : ℚ) / N)) *
        ((mOf N K α ψ (j + i) : ℚ) / N) / ((j : ℚ) + i + 1) := by
  intro n
  induction n with
  | zero => intro j; simp [cfS]
  | succ n ih =>
    intro j
    rw [Finset.sum_range_succ', cfS, ih (j + 1)]
    simp only [Finset.prod_range_succ', Finset.prod_range_zero, mul_one, add_zero, Nat.cast_add,
      Nat.cast_one]
    rw [Finset.mul_sum]
    have : ∀ i ∈ range n, (1 - (mOf N K α ψ j : ℚ) / N) *
        ((∏ l ∈ range i, (1 - (mOf N K α ψ (j + 1 + l) : ℚ) / N)) *
          ((mOf N K α ψ (j + 1 + i) : ℚ) / N) / (((j : ℚ) + 1) + i + 1)) =
        (∏ l ∈ range i, (1 - (mOf N K α ψ (j + (l + 1)) : ℚ) / N)) *
          (1 - (mOf N K α ψ j : ℚ) / N) * ((mOf N K α ψ (j + (i + 1)) : ℚ) / N) /
            ((j : ℚ) + (i + 1) + 1) := by
      intro i _
      have e1 : ∀ l, j + 1 + l = j + (l + 1) := fun l => by omega
      have e2 : j + 1 + i = j + (i + 1) := by omega
      simp only [e1, e2]
      ring
    rw [Finset.sum_congr rfl this]
    ring

/-- `γ_t = 1/(t(t+1))` for the plain e-LOND controller of Result 4: the query with global index
`T + 1`; `φ = γ_{T+1}`. -/
def psiPlain (_j _d T : ℕ) : ℚ := harmGamma (T + 1)

/-- The per-panel budget of Theorem 2 (`G_j = 1/(j'(j'+1))` with `j' = j + 1`,
`h(0^d) = γ_{d+1}`): `φ = G_j γ_{d+1}` on the all-zero transcripts. -/
def psiBudget (j d _T : ℕ) : ℚ :=
  (1 / (((j : ℚ) + 1) * ((j : ℚ) + 2))) * harmGamma (d + 1)


lemma aLev_plain_pos {α : ℚ} (hα : 0 < α) (j : ℕ) : 0 < aLev α psiPlain j 0 := by
  unfold aLev psiPlain harmGamma
  refine lt_min one_pos ?_
  positivity

lemma aLev_budget_pos {α : ℚ} (hα : 0 < α) (j : ℕ) : 0 < aLev α psiBudget j 0 := by
  unfold aLev psiBudget harmGamma
  refine lt_min one_pos ?_
  positivity

set_option maxRecDepth 100000 in
lemma cfS_plain_n10_K12 : cfS 1024 12 (1 / 10) psiPlain 12 0 =
    1949971070997711777751543211440073 / 18740946473774143471727260188278784 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma cfS_plain_n10_K12_bounds : (10404 / 10000) * (1 / 10 : ℚ) < cfS 1024 12 (1 / 10) psiPlain 12 0 ∧
    cfS 1024 12 (1 / 10) psiPlain 12 0 < (10405 / 10000) * (1 / 10 : ℚ) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma cfS_plain_n10_K24_bounds : (130 / 100) * (1 / 10 : ℚ) < cfS 1024 24 (1 / 10) psiPlain 24 0 ∧
    cfS 1024 24 (1 / 10) psiPlain 24 0 < (131 / 100) * (1 / 10 : ℚ) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma cfS_plain_n14_K24_bounds : (151 / 100) * (1 / 10 : ℚ) < cfS 16384 24 (1 / 10) psiPlain 24 0 ∧
    cfS 16384 24 (1 / 10) psiPlain 24 0 < (152 / 100) * (1 / 10 : ℚ) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma cfS_budget_n14_K24_bounds : (40 / 100) * (1 / 10 : ℚ) < cfS 16384 24 (1 / 10) psiBudget 24 0 ∧
    cfS 16384 24 (1 / 10) psiBudget 24 0 < (41 / 100) * (1 / 10 : ℚ) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma cfS_plain_n3_K4 : cfS 8 4 (3 / 4) psiPlain 4 0 = 23 / 128 := by
  decide +kernel

lemma ratCast_lt {a b : ℚ} (h : a < b) : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr h

/-- **Result 4 (finite verification, exact).** Retiring each panel at its first commit and
replacing it by a fresh independent panel, with plain e-LOND levels and the global commit count
`R`: `α = 1/10`, `γ_t = 1/(t(t+1))`. For panels of `2^10` outcomes and `K = 12` queries in total
the explicit analyst has `FDR = 1949971070997711777751543211440073 / 18740946473774143471727260188278784`,
i.e. `1.0404 α < FDR < 1.0405 α > α`. -/
theorem result4_n10_K12 :
    result4Fdr 1024 12 (1 / 10) psiPlain =
        (1949971070997711777751543211440073 / 18740946473774143471727260188278784 : ℚ) ∧
      (10404 / 10000 : ℝ) * (1 / 10) < result4Fdr 1024 12 (1 / 10) psiPlain ∧
      result4Fdr 1024 12 (1 / 10) psiPlain < (10405 / 10000 : ℝ) * (1 / 10) ∧
      (1 / 10 : ℝ) < result4Fdr 1024 12 (1 / 10) psiPlain := by
  rw [result4_fdr (by norm_num) 12 _ _ (fun j _ => aLev_plain_pos (by norm_num) j),
    cfS_plain_n10_K12]
  have hb := cfS_plain_n10_K12_bounds
  rw [cfS_plain_n10_K12] at hb
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have := ratCast_lt hb.1; push_cast at this ⊢; exact this
  · have := ratCast_lt hb.2; push_cast at this ⊢; exact this
  · have h2 : (1 / 10 : ℚ) < 1949971070997711777751543211440073 / 18740946473774143471727260188278784 := by
      refine lt_trans ?_ hb.1
      norm_num
    have := ratCast_lt h2; push_cast at this ⊢; exact this

/-- **Result 4, longer horizons.** `K = 24` queries: `1.30 α < FDR < 1.31 α` for panels of `2^10`
outcomes and `1.51 α < FDR < 1.52 α` for panels of `2^14` outcomes (both above `α = 1/10`). -/
theorem result4_K24 :
    ((130 / 100 : ℝ) * (1 / 10) < result4Fdr 1024 24 (1 / 10) psiPlain ∧
      result4Fdr 1024 24 (1 / 10) psiPlain < (131 / 100 : ℝ) * (1 / 10)) ∧
    ((151 / 100 : ℝ) * (1 / 10) < result4Fdr 16384 24 (1 / 10) psiPlain ∧
      result4Fdr 16384 24 (1 / 10) psiPlain < (152 / 100 : ℝ) * (1 / 10)) := by
  rw [result4_fdr (by norm_num) 24 _ _ (fun j _ => aLev_plain_pos (by norm_num) j),
    result4_fdr (by norm_num) 24 _ _ (fun j _ => aLev_plain_pos (by norm_num) j)]
  obtain ⟨h1, h2⟩ := cfS_plain_n10_K24_bounds
  obtain ⟨h3, h4⟩ := cfS_plain_n14_K24_bounds
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := ratCast_lt h1; push_cast at this ⊢; exact this
  · have := ratCast_lt h2; push_cast at this ⊢; exact this
  · have := ratCast_lt h3; push_cast at this ⊢; exact this
  · have := ratCast_lt h4; push_cast at this ⊢; exact this

/-- **Result 4, with the per-panel budget of Theorem 2** (`G_j = 1/(j(j+1))`, `h(0^d) = γ_{d+1}`):
the same analyst has `0.40 α < FDR < 0.41 α` at `n = 14`, `K = 24` (below `α`, as Theorem 2
requires). -/
theorem result4_budget_n14_K24 :
    (40 / 100 : ℝ) * (1 / 10) < result4Fdr 16384 24 (1 / 10) psiBudget ∧
      result4Fdr 16384 24 (1 / 10) psiBudget < (41 / 100 : ℝ) * (1 / 10) := by
  rw [result4_fdr (by norm_num) 24 _ _ (fun j _ => aLev_budget_pos (by norm_num) j)]
  obtain ⟨h1, h2⟩ := cfS_budget_n14_K24_bounds
  refine ⟨?_, ?_⟩
  · have := ratCast_lt h1; push_cast at this ⊢; exact this
  · have := ratCast_lt h2; push_cast at this ⊢; exact this

/-- The closed form agrees with the exhaustive enumeration quoted in PROOF.md:
`23/128` at `n = 3`, `K = 4`, `α = 3/4`. -/
theorem result4_n3_K4_alpha34 : result4Fdr 8 4 (3 / 4) psiPlain = (23 / 128 : ℚ) := by
  rw [result4_fdr (by norm_num) 4 _ _ (fun j _ => aLev_plain_pos (by norm_num) j),
    cfS_plain_n3_K4]


set_option maxRecDepth 100000 in
lemma tab_K1 : tabVal 256 1 1 (1 / 10) harmGamma = 12 := by decide +kernel

set_option maxRecDepth 100000 in
lemma tab_K2 : tabVal 256 2 2 (1 / 10) harmGamma = 32 := by decide +kernel

set_option maxRecDepth 100000 in
lemma tab_K3 : tabVal 256 3 6 (1 / 10) harmGamma = 108 := by decide +kernel

set_option maxRecDepth 100000 in
lemma tab_K4 : tabVal 256 4 12 (1 / 10) harmGamma = 228 := by decide +kernel


/-! #### An explicit optimal analyst for `n = 8`, `K = 7` (lower bound, replayed in the kernel) -/

/-- A policy tree: at a node, commit on `k` outcomes of the cell (null node or not), then the
`k` committed outcomes continue in the first subtree and the others in the second. -/
inductive Pol : Type
  | leaf : Pol
  | node : Bool → ℕ → Pol → Pol → Pol

/-- `L ·` payoff of a policy on a cell of `c` outcomes (`m` queries left, `r` commits, `v` null
commits so far). -/
def pv (L : ℕ) : Pol → ℕ → ℕ → ℕ → ℕ → ℕ
  | _, 0, r, v, c => c * (v * (L / max r 1))
  | Pol.leaf, _ + 1, r, v, c => c * (v * (L / max r 1))
  | Pol.node isN k y n, m + 1, r, v, c =>
      pv L y m (r + 1) (v + if isN then 1 else 0) k + pv L n m r v (c - k)

/-- The policy respects the Markov caps (and `k ≤ c`) at every node. -/
def polOk (N : ℕ) (α : ℚ) (γ : ℕ → ℚ) : Pol → ℕ → ℕ → ℕ → ℕ → Bool
  | Pol.leaf, _, _, _, _ => true
  | _, 0, _, _, _ => true
  | Pol.node isN k y n, m + 1, t, r, c =>
      decide (k ≤ c) &&
        decide (k ≤ if isN then capNull N α γ t r else capAny N α γ t r) &&
        polOk N α γ y m (t + 1) (r + 1) k && polOk N α γ n m (t + 1) r (c - k)

lemma Fv_ge_term (N L : ℕ) (α : ℚ) (γ : ℕ → ℚ) :
    ∀ m t r v c, c * (v * (L / max r 1)) ≤ Fv N L α γ m t r v c := by
  intro m
  induction m with
  | zero => intro t r v c; simp [Fv]
  | succ m ih =>
    intro t r v c
    have h1 := ih (t + 1) r v c
    have h2 : Fv N L α γ m (t + 1) (r + 1) (v + 1) 0 + Fv N L α γ m (t + 1) r v (c - 0) ≤
        Fv N L α γ (m + 1) t r v c := by
      refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup (f := fun k => Fv N L α γ m (t + 1) (r + 1) (v + 1) k +
        Fv N L α γ m (t + 1) r v (c - k)) (Finset.mem_range.mpr (by omega))
    rw [Fv_zero_card] at h2
    simp only [Nat.sub_zero, zero_add] at h2
    omega

/-- Any policy that respects the caps is dominated by the Bellman value. -/
lemma pv_le_Fv (N L : ℕ) (α : ℚ) (γ : ℕ → ℚ) :
    ∀ (m : ℕ) (pol : Pol) (t r v c : ℕ), polOk N α γ pol m t r c = true →
      pv L pol m r v c ≤ Fv N L α γ m t r v c := by
  intro m
  induction m with
  | zero => intro pol t r v c _; cases pol <;> simp [pv, Fv]
  | succ m ih =>
    intro pol t r v c hok
    cases pol with
    | leaf => simpa [pv] using Fv_ge_term N L α γ (m + 1) t r v c
    | node isN k y n =>
      simp only [polOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨hkc, hkcap⟩, hy⟩, hn⟩ := hok
      have h1 := ih y (t + 1) (r + 1) (v + if isN then 1 else 0) k hy
      have h2 := ih n (t + 1) r v (c - k) hn
      simp only [pv]
      refine le_trans (add_le_add h1 h2) ?_
      cases isN
      · simp only [Bool.false_eq_true, ite_false, add_zero] at hkcap ⊢
        refine le_trans ?_ (le_max_right _ _)
        exact Finset.le_sup (f := fun k => Fv N L α γ m (t + 1) (r + 1) v k +
          Fv N L α γ m (t + 1) r v (c - k)) (Finset.mem_range.mpr (by omega))
      · simp only [ite_true] at hkcap ⊢
        refine le_trans ?_ (le_max_left _ _)
        exact Finset.le_sup (f := fun k => Fv N L α γ m (t + 1) (r + 1) (v + 1) k +
          Fv N L α γ m (t + 1) r v (c - k)) (Finset.mem_range.mpr (by omega))

/-- The explicit analyst for `N = 256`, `K = 7`, `α = 1/10`, `γ_t = 1/(t(t+1))` (231 nodes
including the leaves; extracted from the dynamic program of `solved/elond_reuse.py`). -/
def pol7 : Pol :=
    (Pol.node false 42 (Pol.node false 25 (Pol.node false 15 (Pol.node false 9 (Pol.node true 4
    (Pol.node true 3 (Pol.node true 3 Pol.leaf Pol.leaf) (Pol.node true 1 Pol.leaf Pol.leaf))
    (Pol.node true 3 (Pol.node true 2 Pol.leaf Pol.leaf) (Pol.node true 2 Pol.leaf Pol.leaf)))
    (Pol.node true 3 (Pol.node true 2 (Pol.node true 2 Pol.leaf Pol.leaf) (Pol.node true 1 Pol.leaf
    Pol.leaf)) (Pol.node true 2 (Pol.node true 2 Pol.leaf Pol.leaf) (Pol.node true 1 Pol.leaf
    Pol.leaf)))) (Pol.node false 6 (Pol.node true 3 (Pol.node true 2 (Pol.node true 2 Pol.leaf
    Pol.leaf) (Pol.node true 1 Pol.leaf Pol.leaf)) (Pol.node true 2 (Pol.node true 2 Pol.leaf
    Pol.leaf) (Pol.node true 1 Pol.leaf Pol.leaf))) (Pol.node true 2 (Pol.node true 2 (Pol.node true
    2 Pol.leaf Pol.leaf) Pol.leaf) (Pol.node true 1 (Pol.node true 1 Pol.leaf Pol.leaf) (Pol.node
    true 1 Pol.leaf Pol.leaf))))) (Pol.node false 10 (Pol.node false 6 (Pol.node true 3 (Pol.node
    true 2 (Pol.node true 2 Pol.leaf Pol.leaf) (Pol.node true 1 Pol.leaf Pol.leaf)) (Pol.node true 2
    (Pol.node true 2 Pol.leaf Pol.leaf) (Pol.node true 1 Pol.leaf Pol.leaf))) (Pol.node true 2
    (Pol.node true 2 (Pol.node true 2 Pol.leaf Pol.leaf) Pol.leaf) (Pol.node true 1 (Pol.node true 1
    Pol.leaf Pol.leaf) (Pol.node true 1 Pol.leaf Pol.leaf)))) (Pol.node false 4 (Pol.node true 2
    (Pol.node true 2 (Pol.node true 2 Pol.leaf Pol.leaf) Pol.leaf) (Pol.node true 1 (Pol.node true 1
    Pol.leaf Pol.leaf) (Pol.node true 1 Pol.leaf Pol.leaf))) (Pol.node false 2 (Pol.node true 1
    (Pol.node true 1 Pol.leaf Pol.leaf) (Pol.node true 1 Pol.leaf Pol.leaf)) (Pol.node true 1
    (Pol.node true 1 Pol.leaf Pol.leaf) Pol.leaf))))) (Pol.node false 17 (Pol.node false 10
    (Pol.node false 6 (Pol.node true 3 (Pol.node true 2 (Pol.node true 2 Pol.leaf Pol.leaf)
    (Pol.node true 1 Pol.leaf Pol.leaf)) (Pol.node true 2 (Pol.node true 2 Pol.leaf Pol.leaf)
    (Pol.node true 1 Pol.leaf Pol.leaf))) (Pol.node true 2 (Pol.node true 2 (Pol.node true 2
    Pol.leaf Pol.leaf) Pol.leaf) (Pol.node true 1 (Pol.node true 1 Pol.leaf Pol.leaf) (Pol.node true
    1 Pol.leaf Pol.leaf)))) (Pol.node false 4 (Pol.node true 2 (Pol.node true 2 (Pol.node true 2
    Pol.leaf Pol.leaf) Pol.leaf) (Pol.node true 1 (Pol.node true 1 Pol.leaf Pol.leaf) (Pol.node true
    1 Pol.leaf Pol.leaf))) (Pol.node false 2 (Pol.node true 1 (Pol.node true 1 Pol.leaf Pol.leaf)
    (Pol.node true 1 Pol.leaf Pol.leaf)) (Pol.node true 1 (Pol.node true 1 Pol.leaf Pol.leaf)
    Pol.leaf)))) (Pol.node false 7 (Pol.node false 4 (Pol.node true 2 (Pol.node true 2 (Pol.node
    true 2 Pol.leaf Pol.leaf) Pol.leaf) (Pol.node true 1 (Pol.node true 1 Pol.leaf Pol.leaf)
    (Pol.node true 1 Pol.leaf Pol.leaf))) (Pol.node false 2 (Pol.node true 1 (Pol.node true 1
    Pol.leaf Pol.leaf) (Pol.node true 1 Pol.leaf Pol.leaf)) (Pol.node true 1 (Pol.node true 1
    Pol.leaf Pol.leaf) Pol.leaf))) (Pol.node false 3 (Pol.node false 2 (Pol.node true 1 (Pol.node
    true 1 Pol.leaf Pol.leaf) (Pol.node true 1 Pol.leaf Pol.leaf)) (Pol.node true 1 (Pol.node true 1
    Pol.leaf Pol.leaf) Pol.leaf)) (Pol.node false 1 (Pol.node true 1 (Pol.node true 1 Pol.leaf
    Pol.leaf) Pol.leaf) (Pol.node true 0 Pol.leaf (Pol.node true 0 Pol.leaf Pol.leaf)))))))

set_option maxRecDepth 100000 in
lemma pol7_ok : polOk 256 (1 / 10) harmGamma pol7 7 0 0 256 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma pol7_value : pv 420 pol7 7 0 0 256 = 13252 := by decide +kernel

/-- **Result 3 (plain reuse fails; finite verification).** `α = 1/10`, `γ_t = 1/(t(t+1))`, a panel
of `2^8` equally likely outcomes and `K = 7` queries: the worst case over all analysts and valid
e-variables is at least `3313/26880 > 1/10`, attained by an explicit analyst
(`pol7`, replayed in the kernel). -/
theorem result3_K7_exceeds :
    ∃ x ∈ plainSet 256 7 (1 / 10) harmGamma, (3313 / 26880 : ℝ) ≤ x ∧ (1 / 10 : ℝ) < x := by
  have h := plain_worst_case 256 7 420 (by norm_num) (by norm_num) (1 / 10) harmGamma
    (by intro i h1 h2; interval_cases i <;> norm_num)
  obtain ⟨x, hx⟩ := h.1
  have hle : 13252 ≤ Fv 256 420 (1 / 10) harmGamma 7 0 0 0 256 := by
    have := pv_le_Fv 256 420 (1 / 10) harmGamma 7 pol7 0 0 0 256 pol7_ok
    rwa [pol7_value] at this
  have hle' : (13252 : ℝ) ≤ (Fv 256 420 (1 / 10) harmGamma 7 0 0 0 256 : ℝ) := by exact_mod_cast hle
  refine ⟨_, h.1, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [lt_div_iff₀ (by norm_num)]; linarith


/-- **Result 3 (finite verification, exact; the part checked by the kernel here).**
`α = 1/10`, `γ_t = 1/(t(t+1))`, a panel of `2^8` equally likely outcomes: the exact supremum of
the FDR over all analysts and all valid e-variables is `3/64, 1/16, 9/128, 19/256` for
`K = 1, …, 4` queries, and it is attained (all below `α = 1/10`). The values for `K = 5, …, 8`
(`79/1024, 231/2560, 3313/26880, 4177/21504`) need a dynamic-programming table larger than the
kernel's time and memory budget for this module (`K = 5` was checked locally, at about 3 GB and 25 s,
and left out of the module); `plain_worst_case` proves that they are the Bellman values for every
`K`, and `result3_K7_exceeds` verifies the lower bound `3313/26880 > 1/10` at `K = 7` with an
explicit analyst. -/
theorem result3_table :
    IsGreatest (plainSet 256 1 (1 / 10) harmGamma) (3 / 64) ∧
    IsGreatest (plainSet 256 2 (1 / 10) harmGamma) (1 / 16) ∧
    IsGreatest (plainSet 256 3 (1 / 10) harmGamma) (9 / 128) ∧
    IsGreatest (plainSet 256 4 (1 / 10) harmGamma) (19 / 256) := by
  have h1 := result3_of_tab 1 1 12 (by norm_num) (by intro i h1 h2; interval_cases i; norm_num)
    tab_K1
  have h2 := result3_of_tab 2 2 32 (by norm_num) (by intro i h1 h2; interval_cases i <;> norm_num)
    tab_K2
  have h3 := result3_of_tab 3 6 108 (by norm_num) (by intro i h1 h2; interval_cases i <;> norm_num)
    tab_K3
  have h4 := result3_of_tab 4 12 228 (by norm_num) (by intro i h1 h2; interval_cases i <;> norm_num)
    tab_K4
  norm_num at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩


/-! ### Corollary 1 re-derived from the existing e-LOND theorem (`elond_online_fdr_control`) -/

lemma run_hit' (cont c nl : List Bool → Bool)
    (hcont : ∀ u, cont u = true ↔ ∀ b ∈ u, b = false) (d v : ℕ)
    (hcd : c (List.replicate d false) = true) :
    ∀ fuel, 1 ≤ fuel →
      runFrom cont c nl fuel (List.replicate d false) v =
        (true :: List.replicate d false, v + if nl (List.replicate d false) = true then 1 else 0) := by
  intro fuel hf
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have h1 : cont (List.replicate d false) = true := (hcont _).mpr (by simp [List.mem_replicate])
  have hnc : ¬ cont (true :: List.replicate d false) = true := by
    rw [hcont]; intro h; exact absurd (h true (by simp)) (by simp)
  rw [runFrom, if_pos h1, hcd]
  cases f with
  | zero => simp [runFrom]
  | succ f => simp [runFrom, hnc]

lemma run_first_hit (cont c nl : List Bool → Bool)
    (hcont : ∀ u, cont u = true ↔ ∀ b ∈ u, b = false) :
    ∀ (j d v fuel : ℕ), j < fuel → c (List.replicate (d + j) false) = true →
      (∀ i < j, c (List.replicate (d + i) false) = false) →
      runFrom cont c nl fuel (List.replicate d false) v =
        (true :: List.replicate (d + j) false,
          v + if nl (List.replicate (d + j) false) = true then 1 else 0) := by
  intro j
  induction j with
  | zero =>
    intro d v fuel hf hc _
    exact run_hit' cont c nl hcont d v (by simpa using hc) fuel (by omega)
  | succ j ih =>
    intro d v fuel hf hc hbefore
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [run_miss cont c nl hcont d v (by simpa using hbefore 0 (by omega)) f]
    have := ih (d + 1) v f (by omega) (by rw [show d + 1 + j = d + (j + 1) by omega]; exact hc)
      (fun i hi => by
        rw [show d + 1 + i = d + (i + 1) by omega]; exact hbefore (i + 1) (by omega))
    rw [show d + 1 + j = d + (j + 1) by omega] at this
    exact this

lemma run_no_commit (cont c nl : List Bool → Bool)
    (hcont : ∀ u, cont u = true ↔ ∀ b ∈ u, b = false) :
    ∀ (fuel d v : ℕ), (∀ i < fuel, c (List.replicate (d + i) false) = false) →
      runFrom cont c nl fuel (List.replicate d false) v = (List.replicate (d + fuel) false, v) := by
  intro fuel
  induction fuel with
  | zero => intro d v _; simp [runFrom]
  | succ f ih =>
    intro d v hno
    rw [run_miss cont c nl hcont d v (by simpa using hno 0 (by omega)) f]
    have := ih (d + 1) v (fun i hi => by
      rw [show d + 1 + i = d + (i + 1) by omega]; exact hno (i + 1) (by omega))
    rw [show d + 1 + f = d + (f + 1) by omega] at this
    exact this

/-- **Corollary 1 via `Formal.Stats.OnlineELOND.elond_online_fdr_control`.** The retire-at-first-commit
rule on one panel is an online e-LOND stream (query `t` uses `γ_{t+1}`, level `min(1, α γ_{t+1})`
since `R = 0` at every query that is made), so the FDR bound is the existing theorem applied to the
stream of the queries `0^t`. -/
theorem fdr_retire_via_elond {Ω : Type*} [Fintype Ω] (K : ℕ) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {α : ℝ} (hα : 0 < α) (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t)
    (hγsum : ∑ t ∈ range K, γ (t + 1) ≤ 1)
    (nl : List Bool → Bool) (e : List Bool → Ω → ℝ) (he : ∀ u ω, 0 ≤ e u ω)
    (hnull : ∀ u, nl u = true → ∑ ω, p ω * e u ω ≤ 1) :
    ∑ ω, p ω * panelFdp α (fun u => if commits u = 0 then γ (u.length + 1) else 0) K
        (fun u => decide (commits u = 0)) nl e ω ≤ α * ∑ t ∈ range K, γ (t + 1) := by
  classical
  have hcont : ∀ u, (fun u : List Bool => decide (commits u = 0)) u = true ↔
      ∀ b ∈ u, b = false := by
    intro u
    show decide (commits u = 0) = true ↔ _
    rw [decide_eq_true_iff]
    unfold commits
    rw [List.count_eq_zero]
    constructor
    · intro h b hb; cases b
      · rfl
      · exact absurd hb h
    · intro h hb; exact absurd (h true hb) (by simp)
  -- the stream of the queries `0^t`
  let cm : Ω → ℕ → Bool := fun ω t =>
    commitB (lev α 0 (γ (t + 1))) (e (List.replicate t false) ω)
  let γ' : Fin K → ℝ := fun t => γ (t.val + 1)
  let E : Fin K → Ω → ℝ := fun t ω => e (List.replicate t.val false) ω
  let H0 : Finset (Fin K) := Finset.univ.filter (fun t => nl (List.replicate t.val false) = true)
  let rej : Ω → Fin K → Bool := fun ω t =>
    decide (cm ω t.val = true ∧ ∀ s : ℕ, s < t.val → cm ω s = false)
  have hsumγ' : ∑ t : Fin K, γ' t = ∑ t ∈ range K, γ (t + 1) :=
    Fin.sum_univ_eq_sum_range (fun t => γ (t + 1)) K
  have hel := Formal.Stats.OnlineELOND.elond_online_fdr_control K p hp H0 γ' (fun t => hγ _)
    (by rw [hsumγ']; exact hγsum) E (fun t ω => he _ ω)
    (fun t ht => hnull _ (Finset.mem_filter.mp ht).2) hα rej
    (by
      intro ω t ht
      have ht' := of_decide_eq_true ht
      have hcard : (Finset.univ.filter (fun s : Fin K => s.val < t.val ∧ rej ω s = true)).card
          = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _ ⟨hs, hrs⟩
        have hrs' := of_decide_eq_true hrs
        have := ht'.2 s.val hs
        rw [hrs'.1] at this
        exact absurd this (by simp)
      rw [hcard]
      have := commit_bound (α := α) hα.le (R := 0) (φ := γ (t.val + 1)) (x := γ' t)
        (he _ ω) le_rfl ht'.1
      simpa using this)
  refine le_trans (le_of_eq ?_) (le_trans hel.1 ?_)
  · -- the realised FDP is the e-LOND FDP
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    have hc : ∀ d, commitB (lev α (commits (List.replicate d false))
        (if commits (List.replicate d false) = 0 then γ ((List.replicate d false).length + 1)
          else 0)) (e (List.replicate d false) ω) = cm ω d := by
      intro d
      simp [commits_replicate_false, cm]
    unfold panelFdp panelRun
    beta_reduce
    by_cases hex : ∃ t, t < K ∧ cm ω t = true
    · let t0 := Nat.find hex
      have ht0 : t0 < K ∧ cm ω t0 = true := Nat.find_spec hex
      have hmin : ∀ s, s < t0 → cm ω s = false := by
        intro s hs
        have := Nat.find_min hex hs
        by_contra hne
        exact this ⟨by omega, by simpa using hne⟩
      have hrun := run_first_hit (fun u => decide (commits u = 0))
        (fun u => commitB (lev α (commits u)
          (if commits u = 0 then γ (u.length + 1) else 0)) (e u ω)) nl hcont t0 0 0 K ht0.1
        (by simpa [commits_replicate_false, cm] using ht0.2)
        (fun i hi => by simpa [commits_replicate_false, cm] using hmin i hi)
      simp only [List.replicate_zero, zero_add] at hrun
      rw [hrun]
      have hRset : Finset.univ.filter (fun t : Fin K => rej ω t = true) = {⟨t0, ht0.1⟩} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, rej,
          decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩
          apply Fin.ext
          show t.val = t0
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [hmin t.val hlt] at h1; exact absurd h1 (by simp)
          · have := h2 t0 hgt; rw [ht0.2] at this; exact absurd this (by simp)
        · rintro rfl
          exact ⟨ht0.2, fun s hs => hmin s hs⟩
      simp only [hRset, Finset.card_singleton, Nat.zero_add, commits_cons, commits_replicate_false,
        ite_true, Nat.cast_one, max_self, div_one]
      by_cases hn : nl (List.replicate t0 false) = true
      · have : ({(⟨t0, ht0.1⟩ : Fin K)} ∩ H0).card = 1 := by
          have : ({(⟨t0, ht0.1⟩ : Fin K)} ∩ H0) = {⟨t0, ht0.1⟩} := by
            ext t; simp only [Finset.mem_inter, Finset.mem_singleton, H0, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · exact fun h => h.1
            · rintro rfl; exact ⟨rfl, hn⟩
          rw [this]; simp
        simp [hn, this]
      · have : ({(⟨t0, ht0.1⟩ : Fin K)} ∩ H0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro t ht
          simp only [Finset.mem_inter, Finset.mem_singleton, H0, Finset.mem_filter,
            Finset.mem_univ, true_and] at ht
          obtain ⟨rfl, h2⟩ := ht
          exact hn h2
        simp [hn, this]
    · have hno : ∀ i < K, cm ω i = false := by
        intro i hi
        by_contra hne
        exact hex ⟨i, hi, by simpa using hne⟩
      have hrun := run_no_commit (fun u => decide (commits u = 0))
        (fun u => commitB (lev α (commits u)
          (if commits u = 0 then γ (u.length + 1) else 0)) (e u ω)) nl hcont K 0 0
        (fun i hi => by simpa [commits_replicate_false, cm] using hno i hi)
      simp only [List.replicate_zero, zero_add] at hrun
      rw [hrun]
      have hRset : Finset.univ.filter (fun t : Fin K => rej ω t = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t _ ht
        have := (of_decide_eq_true ht).1
        rw [hno t.val t.2] at this
        exact absurd this (by simp)
      simp [hRset, commits_replicate_false]
  · rw [← hsumγ']
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun t _ _ => hγ _)) hα.le

end Formal.Stats.ELONDReuse
