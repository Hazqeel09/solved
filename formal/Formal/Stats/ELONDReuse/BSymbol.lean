import Formal.Stats.ELONDReuse

/-!
# e-LOND with reused panels and `B`-symbol commit feedback

`Formal.Stats.ELONDReuse` proves Theorems 1, 2 and D (PROOF.md of `elond-adaptive-reuse`) for
binary commit feedback. Here the analyst receives, for each query, a symbol in `Fin B`
(`B ≥ 2`): symbol `0` means no commit and every non-zero symbol is a commit. A query commits iff
its e-value reaches the reciprocal of its e-LOND level (as in the binary development); on a commit
the analyst chooses *which* non-zero symbol it emits, arbitrarily and as a function of the sample
(`sym`); the node it visits next is indexed by the symbol transcript.

The level at a query uses the global commit count `R` and the weight `h(u)` of the node `u`
(a transcript in `List (Fin B)`, most recent symbol first) with `r(u)` the number of non-zero
symbols, `h(u) = γ_{|u|+1} w(r)/(C(|u|, r) (B-1)^r)`, times the epoch budget `G_j` (Theorem D).

Main results (namespace `Formal.Stats.ELONDReuse.BSymbol`):

* `fdr_single_panel_B`: one panel, arbitrary tree weight `g` (Theorem 1 for `B` symbols).
* `fdr_single_panel_count_code_B`: one panel with the `B`-symbol count code.
* `fdr_control_panels_B`: several panels, arbitrary history-dependent budget `G` and tree
  weight `h` (Theorem 2 for `B` symbols).
* `fdr_epoch_count_code_B`: Theorem D for `B` symbols.
* `fdr_epoch_count_code_two`: for `B = 2` the statement is the binary `fdr_epoch_count_code`
  (derived from it by transporting the analyst along `Bool ≃ Fin 2`).
-/

open scoped BigOperators
open Finset

namespace Formal.Stats.ELONDReuse.BSymbol

/-! ### Symbol transcripts -/

/-- Number of non-zero symbols (commits) of a `B`-symbol transcript. -/
def nzc {B : ℕ} (u : List (Fin B)) : ℕ := u.countP (fun a => decide (a.val ≠ 0))

@[simp] lemma nzc_nil {B : ℕ} : nzc ([] : List (Fin B)) = 0 := rfl

lemma nzc_cons {B : ℕ} (a : Fin B) (u : List (Fin B)) :
    nzc (a :: u) = nzc u + if a.val ≠ 0 then 1 else 0 := by
  unfold nzc
  rw [List.countP_cons]
  simp

/-- All `B`-symbol transcripts of length `t`. -/
def strsB (B t : ℕ) : Finset (List (Fin B)) :=
  (Finset.univ : Finset (Fin t → Fin B)).image List.ofFn

lemma mem_strsB {B t : ℕ} {u : List (Fin B)} : u ∈ strsB B t ↔ u.length = t := by
  unfold strsB
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, _, rfl⟩
    simp
  · intro h
    subst h
    exact ⟨u.get, Finset.mem_univ _, List.ofFn_get u⟩

lemma nzc_ofFn {B : ℕ} : ∀ (t : ℕ) (x : Fin t → Fin B), nzc (List.ofFn x) = nonzeroCount x := by
  intro t
  induction t with
  | zero => intro x; simp [nonzeroCount]
  | succ t ih =>
    intro x
    rw [List.ofFn_succ, nzc_cons, ih]
    unfold nonzeroCount
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp only [add_comm]

/-- Exact depth sum of the `B`-symbol count code over the list transcripts of length `t`. -/
lemma sum_strsB_code (B : ℕ) (hB : 2 ≤ B) (t : ℕ) :
    ∑ u ∈ strsB B t, bSymbolCountCode B t (nzc u) = 1 - 1 / ((t : ℝ) + 2) := by
  unfold strsB
  rw [Finset.sum_image (fun x _ y _ h => List.ofFn_injective h)]
  simp_rw [nzc_ofFn]
  exact bSymbolCountCode_depth_sum B hB t

/-- Tree weight `h(u) = γ_{|u|+1} w(r)/(C(|u|, r) (B-1)^r)`, `r` the number of non-zero symbols. -/
noncomputable def countHB (B : ℕ) (γ : ℕ → ℝ) (u : List (Fin B)) : ℝ :=
  γ (u.length + 1) * bSymbolCountCode B u.length (nzc u)

lemma bSymbolCountCode_nonneg (B d r : ℕ) : 0 ≤ bSymbolCountCode B d r := by
  unfold bSymbolCountCode; positivity

/-- The `B`-symbol count-code tree sum over depths `< K` is at most `∑_{t ≤ K} γ_t`. -/
theorem count_code_tree_sum_le_B (B : ℕ) (hB : 2 ≤ B) (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (K : ℕ) :
    ∑ t ∈ range K, ∑ u ∈ strsB B t, countHB B γ u ≤ ∑ t ∈ range K, γ (t + 1) := by
  refine Finset.sum_le_sum fun t _ => ?_
  have : ∑ u ∈ strsB B t, countHB B γ u = γ (t + 1) * (1 - 1 / ((t : ℝ) + 2)) := by
    rw [← sum_strsB_code B hB t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    unfold countHB
    rw [mem_strsB.mp hu]
  rw [this]
  have : 0 ≤ 1 / ((t : ℝ) + 2) := by positivity
  nlinarith [hγ (t + 1)]

lemma sum_strsB_nonneg {B : ℕ} {f : List (Fin B) → ℝ} (hf : ∀ w, 0 ≤ f w) (T : Finset ℕ) :
    0 ≤ ∑ t ∈ T, ∑ w ∈ strsB B t, f w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun w _ => hf w

/-! ### The within-panel run with emitted symbols -/

/-- Within-panel run. `s u` is the symbol emitted at node `u` (non-zero iff the query commits),
`cont u` the decision to keep querying, `nl u` whether node `u` is null, at most `m` queries.
State: transcript `u` (most recent symbol first) and the number `v` of commits at null nodes. -/
def runFromB {B : ℕ} (cont nl : List (Fin B) → Bool) (s : List (Fin B) → Fin B) :
    ℕ → List (Fin B) → ℕ → List (Fin B) × ℕ
  | 0, u, v => (u, v)
  | m + 1, u, v =>
    if cont u = true then
      runFromB cont nl s m (s u :: u) (v + if ((s u).val ≠ 0 ∧ nl u = true) then 1 else 0)
    else (u, v)

lemma runFromB_nzc_ge {B : ℕ} (cont nl : List (Fin B) → Bool) (s : List (Fin B) → Fin B) :
    ∀ (m : ℕ) (u : List (Fin B)) (v : ℕ), nzc u ≤ nzc (runFromB cont nl s m u v).1 := by
  intro m
  induction m with
  | zero => intro u v; simp [runFromB]
  | succ m ih =>
    intro u v
    by_cases hcont : cont u = true
    · have hrun : runFromB cont nl s (m + 1) u v =
          runFromB cont nl s m (s u :: u) (v + if ((s u).val ≠ 0 ∧ nl u = true) then 1 else 0) := by
        simp [runFromB, hcont]
      rw [hrun]
      refine le_trans ?_ (ih _ _)
      rw [nzc_cons]; omega
    · have hrun : runFromB cont nl s (m + 1) u v = (u, v) := by simp [runFromB, hcont]
      rw [hrun]

/-- **Panel lemma for `B` symbols** (Markov step with the cancellation of `r + 1`): along a run the
number of null commits is at most `(R₀ + r_final)` times the sum of node weights `d` over the null
nodes, whenever a null commit at `u` forces `1 ≤ (R₀ + r(u) + 1) d(u)`. -/
theorem runFromB_bound {B : ℕ} (cont nl : List (Fin B) → Bool) (s : List (Fin B) → Fin B)
    (R0 : ℝ) (hR0 : 0 ≤ R0) (d : List (Fin B) → ℝ) (hd : ∀ u, 0 ≤ d u)
    (hc : ∀ u, (s u).val ≠ 0 → nl u = true → 1 ≤ (R0 + (nzc u : ℝ) + 1) * d u) :
    ∀ (m : ℕ) (u : List (Fin B)) (v : ℕ),
      ((runFromB cont nl s m u v).2 : ℝ) ≤ v +
        (R0 + (nzc (runFromB cont nl s m u v).1 : ℝ)) *
          ∑ t ∈ Ico u.length (u.length + m), ∑ w ∈ strsB B t, (if nl w = true then d w else 0) := by
  have hdn : ∀ w, 0 ≤ (if nl w = true then d w else 0) := fun w => by
    split_ifs
    · exact hd w
    · exact le_rfl
  intro m
  induction m with
  | zero => intro u v; simp [runFromB]
  | succ m ih =>
    intro u v
    by_cases hcont : cont u = true
    · have hrun : runFromB cont nl s (m + 1) u v =
          runFromB cont nl s m (s u :: u) (v + if ((s u).val ≠ 0 ∧ nl u = true) then 1 else 0) := by
        simp [runFromB, hcont]
      rw [hrun]
      have h1 := ih (s u :: u) (v + if ((s u).val ≠ 0 ∧ nl u = true) then 1 else 0)
      set res := runFromB cont nl s m (s u :: u)
        (v + if ((s u).val ≠ 0 ∧ nl u = true) then 1 else 0) with hres
      have hge : nzc (s u :: u) ≤ nzc res.1 := runFromB_nzc_ge cont nl s m _ _
      simp only [List.length_cons] at h1
      have hsplit : ∑ t ∈ Ico u.length (u.length + (m + 1)), ∑ w ∈ strsB B t,
            (if nl w = true then d w else 0) =
          (∑ w ∈ strsB B u.length, (if nl w = true then d w else 0)) +
            ∑ t ∈ Ico (u.length + 1) (u.length + 1 + m), ∑ w ∈ strsB B t,
              (if nl w = true then d w else 0) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega),
          show u.length + (m + 1) = u.length + 1 + m by omega]
      rw [hsplit]
      set S' := ∑ t ∈ Ico (u.length + 1) (u.length + 1 + m), ∑ w ∈ strsB B t,
              (if nl w = true then d w else 0) with hS'
      have hS'0 : 0 ≤ S' := sum_strsB_nonneg hdn _
      set D := ∑ w ∈ strsB B u.length, (if nl w = true then d w else 0) with hD
      have hD0 : 0 ≤ D := Finset.sum_nonneg fun w _ => hdn w
      have hX : 0 ≤ R0 + (nzc res.1 : ℝ) := by positivity
      by_cases hb : (s u).val ≠ 0 ∧ nl u = true
      · obtain ⟨hnz, hnu⟩ := hb
        simp only [hnz, hnu, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at h1
        have hge' : nzc u + 1 ≤ nzc res.1 := by
          have := hge; rw [nzc_cons] at this; simpa [hnz] using this
        have hgeR : R0 + (nzc u : ℝ) + 1 ≤ R0 + (nzc res.1 : ℝ) := by
          have : ((nzc u + 1 : ℕ) : ℝ) ≤ (nzc res.1 : ℝ) := by exact_mod_cast hge'
          push_cast at this; linarith
        have hdu : d u ≤ D := by
          have hmem : u ∈ strsB B u.length := mem_strsB.mpr rfl
          calc d u = (if nl u = true then d u else 0) := by simp [hnu]
            _ ≤ D := Finset.single_le_sum (f := fun w => if nl w = true then d w else 0)
                (fun w _ => hdn w) hmem
        have h1d := hc u hnz hnu
        have : 1 ≤ (R0 + (nzc res.1 : ℝ)) * D := by
          calc (1 : ℝ) ≤ (R0 + (nzc u : ℝ) + 1) * d u := h1d
            _ ≤ (R0 + (nzc res.1 : ℝ)) * D :=
                mul_le_mul hgeR hdu (hd u) hX
        push_cast at h1 ⊢
        nlinarith
      · have h0 : (if ((s u).val ≠ 0 ∧ nl u = true) then 1 else 0) = 0 := by simp [hb]
        rw [h0] at h1
        simp only [add_zero] at h1
        have : 0 ≤ (R0 + (nzc res.1 : ℝ)) * D := mul_nonneg hX hD0
        nlinarith
    · have hrun : runFromB cont nl s (m + 1) u v = (u, v) := by simp [runFromB, hcont]
      rw [hrun]
      simp only
      have : 0 ≤ (R0 + (nzc u : ℝ)) *
          ∑ t ∈ Ico u.length (u.length + (m + 1)), ∑ w ∈ strsB B t,
            (if nl w = true then d w else 0) :=
        mul_nonneg (by positivity) (sum_strsB_nonneg hdn _)
      linarith

lemma sum_swap_treeB {B : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (T : Finset ℕ)
    (F : List (Fin B) → Ω → ℝ) :
    ∑ ω, p ω * ∑ t ∈ T, ∑ w ∈ strsB B t, F w ω = ∑ t ∈ T, ∑ w ∈ strsB B t, ∑ ω, p ω * F w ω := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]

/-- The symbol emitted at a query with level `a` and e-value `e`: zero (no commit) unless the
level test `commitB a e` passes, in which case the analyst's chosen non-zero symbol `σ`. -/
noncomputable def emitSym {B : ℕ} [NeZero B] (a e : ℝ) (σ : {x : Fin B // x ≠ 0}) : Fin B :=
  if commitB a e = true then σ.1 else 0

lemma emitSym_commit {B : ℕ} [NeZero B] {a e : ℝ} {σ : {x : Fin B // x ≠ 0}}
    (h : (emitSym a e σ).val ≠ 0) : commitB a e = true := by
  unfold emitSym at h
  by_contra hn
  simp only [hn, ↓reduceIte] at h
  exact h rfl

/-! ### Theorem 1 for `B` symbols: one panel -/

/-- One panel with `B`-symbol feedback: level `min(1, α (r(u) + 1) g(u))` at node `u`, the analyst's
symbol choice `sym`, at most `K` queries. Returns the final transcript and the null commits. -/
noncomputable def panelRunB {B : ℕ} [NeZero B] {Ω : Type*} (α : ℝ) (g : List (Fin B) → ℝ)
    (K : ℕ) (cont nl : List (Fin B) → Bool) (e : List (Fin B) → Ω → ℝ)
    (sym : List (Fin B) → Ω → {x : Fin B // x ≠ 0}) (ω : Ω) : List (Fin B) × ℕ :=
  runFromB cont nl (fun u => emitSym (lev α (nzc u) (g u)) (e u ω) (sym u ω)) K [] 0

/-- Realised false discovery proportion `V / max(R_T, 1)` of `panelRunB`. -/
noncomputable def panelFdpB {B : ℕ} [NeZero B] {Ω : Type*} (α : ℝ) (g : List (Fin B) → ℝ)
    (K : ℕ) (cont nl : List (Fin B) → Bool) (e : List (Fin B) → Ω → ℝ)
    (sym : List (Fin B) → Ω → {x : Fin B // x ≠ 0}) (ω : Ω) : ℝ :=
  ((panelRunB α g K cont nl e sym ω).2 : ℝ) /
    max ((nzc (panelRunB α g K cont nl e sym ω).1 : ℝ)) 1

/-- Pointwise bound: `FDP ≤ α ∑_{u null} g(u) e_u(ω)` over the whole `B`-ary tree. -/
theorem panelFdpB_le {B : ℕ} [NeZero B] {Ω : Type*} {α : ℝ} (hα : 0 < α)
    (g : List (Fin B) → ℝ) (hg : ∀ u, 0 ≤ g u) (K : ℕ) (cont nl : List (Fin B) → Bool)
    (e : List (Fin B) → Ω → ℝ) (he : ∀ u ω, 0 ≤ e u ω)
    (sym : List (Fin B) → Ω → {x : Fin B // x ≠ 0}) (ω : Ω) :
    panelFdpB α g K cont nl e sym ω ≤
      α * ∑ t ∈ range K, ∑ w ∈ strsB B t, (if nl w = true then g w * e w ω else 0) := by
  have hb := runFromB_bound cont nl
    (fun u => emitSym (lev α (nzc u) (g u)) (e u ω) (sym u ω)) 0 le_rfl
    (fun w => α * g w * e w ω) (fun w => mul_nonneg (mul_nonneg hα.le (hg w)) (he w ω))
    (fun u hnz _ => by
      have hcu := emitSym_commit hnz
      have := commit_bound (α := α) hα.le (R := nzc u) (φ := g u) (x := g u) (he u ω) le_rfl hcu
      simpa using this) K [] 0
  unfold panelFdpB panelRunB
  simp only [List.length_nil, zero_add, Nat.cast_zero] at hb ⊢
  rw [← Finset.range_eq_Ico] at hb
  set res := runFromB cont nl (fun u => emitSym (lev α (nzc u) (g u)) (e u ω) (sym u ω)) K [] 0
  have hsum : ∑ t ∈ range K, ∑ w ∈ strsB B t,
        (if nl w = true then α * g w * e w ω else 0) =
      α * ∑ t ∈ range K, ∑ w ∈ strsB B t, (if nl w = true then g w * e w ω else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  rw [hsum] at hb
  have hS : 0 ≤ α * ∑ t ∈ range K, ∑ w ∈ strsB B t, (if nl w = true then g w * e w ω else 0) := by
    refine mul_nonneg hα.le (sum_strsB_nonneg (fun w => ?_) _)
    split_ifs
    · exact mul_nonneg (hg w) (he w ω)
    · exact le_rfl
  rw [div_le_iff₀ (lt_max_of_lt_right one_pos)]
  calc (res.2 : ℝ) ≤ (nzc res.1 : ℝ) *
        (α * ∑ t ∈ range K, ∑ w ∈ strsB B t, (if nl w = true then g w * e w ω else 0)) := hb
    _ = _ := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hS

/-- **Theorem 1 for `B`-symbol feedback (one panel).** On a finite space `(Ω, p)` (`p ≥ 0`), any
weight `g ≥ 0` on symbol transcripts with `∑_{|u| < K} g(u) ≤ 1`, `α > 0`, and an arbitrary
deterministic analyst (e-variables `e u ≥ 0` with `∑ p e_u ≤ 1` at null nodes, stopping rule
`cont`, null flags `nl`, and a non-zero symbol choice `sym u ω` that may depend on the sample),
levels `min(1, α (r(u) + 1) g(u))` give `FDR ≤ α ∑ g ≤ α`. -/
theorem fdr_single_panel_B {B : ℕ} [NeZero B] {Ω : Type*} [Fintype Ω] (K : ℕ) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) {α : ℝ} (hα : 0 < α) (g : List (Fin B) → ℝ) (hg : ∀ u, 0 ≤ g u)
    (hgsum : ∑ t ∈ range K, ∑ u ∈ strsB B t, g u ≤ 1)
    (cont nl : List (Fin B) → Bool) (e : List (Fin B) → Ω → ℝ) (he : ∀ u ω, 0 ≤ e u ω)
    (hnull : ∀ u, nl u = true → ∑ ω, p ω * e u ω ≤ 1)
    (sym : List (Fin B) → Ω → {x : Fin B // x ≠ 0}) :
    ∑ ω, p ω * panelFdpB α g K cont nl e sym ω ≤ α * ∑ t ∈ range K, ∑ u ∈ strsB B t, g u ∧
      α * ∑ t ∈ range K, ∑ u ∈ strsB B t, g u ≤ α := by
  constructor
  · calc ∑ ω, p ω * panelFdpB α g K cont nl e sym ω
        ≤ ∑ ω, p ω * (α * ∑ t ∈ range K, ∑ w ∈ strsB B t,
            (if nl w = true then g w * e w ω else 0)) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (panelFdpB_le hα g hg K cont nl e he sym ω) (hp ω)
      _ = α * ∑ t ∈ range K, ∑ w ∈ strsB B t, ∑ ω, p ω *
            (if nl w = true then g w * e w ω else 0) := by
          rw [← sum_swap_treeB p (range K) (fun w ω => if nl w = true then g w * e w ω else 0),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ α * ∑ t ∈ range K, ∑ u ∈ strsB B t, g u := by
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

/-- **One panel with the `B`-symbol count code.** With `g(u) = γ_{|u|+1} w(r)/(C(|u|, r) (B-1)^r)`,
`r` the number of non-zero symbols, `γ ≥ 0`, `∑_{t<K} γ_{t+1} ≤ 1` and `B ≥ 2`: `FDR ≤ α`. -/
theorem fdr_single_panel_count_code_B {B : ℕ} [NeZero B] (hB : 2 ≤ B) {Ω : Type*} [Fintype Ω]
    (K : ℕ) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) {α : ℝ} (hα : 0 < α) (γ : ℕ → ℝ)
    (hγ : ∀ t, 0 ≤ γ t) (hγsum : ∑ t ∈ range K, γ (t + 1) ≤ 1)
    (cont nl : List (Fin B) → Bool) (e : List (Fin B) → Ω → ℝ) (he : ∀ u ω, 0 ≤ e u ω)
    (hnull : ∀ u, nl u = true → ∑ ω, p ω * e u ω ≤ 1)
    (sym : List (Fin B) → Ω → {x : Fin B // x ≠ 0}) :
    ∑ ω, p ω * panelFdpB α (countHB B γ) K cont nl e sym ω ≤ α := by
  have h := fdr_single_panel_B K p hp hα (countHB B γ)
    (fun u => mul_nonneg (hγ _) (bSymbolCountCode_nonneg _ _ _))
    ((count_code_tree_sum_le_B B hB γ hγ K).trans hγsum) cont nl e he hnull sym
  refine h.1.trans ?_
  calc α * ∑ t ∈ range K, ∑ u ∈ strsB B t, countHB B γ u
      ≤ α * ∑ t ∈ range K, γ (t + 1) :=
        mul_le_mul_of_nonneg_left (count_code_tree_sum_le_B B hB γ hγ K) hα.le
    _ ≤ α * 1 := mul_le_mul_of_nonneg_left hγsum hα.le
    _ = α := mul_one α

/-! ### Theorem 2 and Theorem D for `B` symbols: several panels -/

/-- A deterministic analyst facing a sequence of panels with `B`-symbol feedback. After the
history `H` of earlier panels, at the node with within-panel symbol transcript `u`, its candidate
has e-variable `e H u`, node `u` is null iff `nul H u`, it keeps querying this panel iff
`cont H u`, and on a commit it emits the non-zero symbol `sym H u ω`, which may depend on the
current sample `ω` (all of `e`, `nul`, `cont` may not). -/
structure AnalystB (B : ℕ) [NeZero B] (Ω : Type*) where
  /-- the e-variable of the candidate at node `u` of the panel that follows the history `H` -/
  e : List Ω → List (Fin B) → Ω → ℝ
  /-- whether the node is null -/
  nul : List Ω → List (Fin B) → Bool
  /-- whether the analyst keeps querying the current panel at transcript `u` -/
  cont : List Ω → List (Fin B) → Bool
  /-- the non-zero symbol emitted when the query commits -/
  sym : List Ω → List (Fin B) → Ω → {x : Fin B // x ≠ 0}

section Panels

variable {B : ℕ} [NeZero B] {Ω : Type*}

/-- The run on one panel: history `H`, sample `ω`, `R0` commits and `T0` queries so far in the
whole run. The query at node `u` has level `min(1, α (R0 + r(u) + 1) φ H u (T0 + |u|))`. Returns the
final transcript and the number of commits at null nodes. -/
noncomputable def panelOutB (A : AnalystB B Ω) (α : ℝ) (K : ℕ)
    (φ : List Ω → List (Fin B) → ℕ → ℝ) (H : List Ω) (ω : Ω) (R0 T0 : ℕ) :
    List (Fin B) × ℕ :=
  runFromB (A.cont H) (A.nul H)
    (fun u => emitSym (lev α (R0 + nzc u) (φ H u (T0 + u.length))) (A.e H u ω) (A.sym H u ω))
    K [] 0

/-- The whole run on the panel samples `rest` after history `H`, with `R` commits, `V` null commits
and `T` queries so far; returns the final `(R_T, V)`. -/
noncomputable def procB (A : AnalystB B Ω) (α : ℝ) (K : ℕ)
    (φ : List Ω → List (Fin B) → ℕ → ℝ) : List Ω → List Ω → ℕ → ℕ → ℕ → ℕ × ℕ
  | _, [], R, V, _ => (R, V)
  | H, ω :: rest, R, V, T =>
    procB A α K φ (H ++ [ω]) rest (R + nzc (panelOutB A α K φ H ω R T).1)
      (V + (panelOutB A α K φ H ω R T).2) (T + (panelOutB A α K φ H ω R T).1.length)

/-- Realised false discovery proportion `V / max(R_T, 1)` over all panels `L`. -/
noncomputable def fdpB (A : AnalystB B Ω) (α : ℝ) (K : ℕ)
    (φ : List Ω → List (Fin B) → ℕ → ℝ) (L : List Ω) : ℝ :=
  ((procB A α K φ [] L 0 0 0).2 : ℝ) / max ((procB A α K φ [] L 0 0 0).1 : ℝ) 1

lemma procB_fst_ge (A : AnalystB B Ω) (α : ℝ) (K : ℕ)
    (φ : List Ω → List (Fin B) → ℕ → ℝ) :
    ∀ (rest H : List Ω) (R V T : ℕ), R ≤ (procB A α K φ H rest R V T).1 := by
  intro rest
  induction rest with
  | nil => intro H R V T; simp [procB]
  | cons ω rest ih =>
    intro H R V T
    rw [procB]
    exact le_trans (Nat.le_add_right _ _) (ih _ _ _ _)

/-- `∑_{t<K} ∑_{|u|=t} 1{u null after H} h(u) e_{H,u}(ω)`. -/
noncomputable def nullSumB (A : AnalystB B Ω) (h : List (Fin B) → ℝ) (K : ℕ) (H : List Ω)
    (ω : Ω) : ℝ :=
  ∑ t ∈ range K, ∑ u ∈ strsB B t, if A.nul H u = true then h u * A.e H u ω else 0

lemma nullSumB_nonneg (A : AnalystB B Ω) {h : List (Fin B) → ℝ} (hh : ∀ u, 0 ≤ h u)
    (he : ∀ H u ω, 0 ≤ A.e H u ω) (K : ℕ) (H : List Ω) (ω : Ω) : 0 ≤ nullSumB A h K H ω :=
  sum_strsB_nonneg (fun w => by
    split_ifs
    · exact mul_nonneg (hh w) (he H w ω)
    · exact le_rfl) _

/-- One panel: null commits are at most `(R + r_panel) · α G(H) · nullSumB`. -/
theorem panelOutB_bound (A : AnalystB B Ω) {α : ℝ} (hα : 0 < α) (K : ℕ)
    (φ : List Ω → List (Fin B) → ℕ → ℝ) (G : List Ω → ℝ) (h : List (Fin B) → ℝ)
    (hG : ∀ H, 0 ≤ G H) (hh : ∀ u, 0 ≤ h u) (hφ : ∀ H u T, φ H u T ≤ G H * h u)
    (he : ∀ H u ω, 0 ≤ A.e H u ω) (H : List Ω) (ω : Ω) (R T : ℕ) :
    ((panelOutB A α K φ H ω R T).2 : ℝ) ≤
      ((R : ℝ) + (nzc (panelOutB A α K φ H ω R T).1 : ℝ)) * (α * G H * nullSumB A h K H ω) := by
  have hb := runFromB_bound (A.cont H) (A.nul H)
    (fun u => emitSym (lev α (R + nzc u) (φ H u (T + u.length))) (A.e H u ω) (A.sym H u ω))
    (R : ℝ) (Nat.cast_nonneg R) (fun w => α * (G H * h w) * A.e H w ω)
    (fun w => mul_nonneg (mul_nonneg hα.le (mul_nonneg (hG H) (hh w))) (he H w ω))
    (fun u hnz _ => by
      have hcu := emitSym_commit hnz
      have := commit_bound (α := α) hα.le (R := R + nzc u) (φ := φ H u (T + u.length))
        (x := G H * h u) (he H u ω) (hφ H u _) hcu
      push_cast at this
      linarith) K [] 0
  unfold panelOutB
  simp only [List.length_nil, zero_add, Nat.cast_zero] at hb ⊢
  rw [← Finset.range_eq_Ico] at hb
  have hsum : ∑ t ∈ range K, ∑ w ∈ strsB B t,
        (if A.nul H w = true then α * (G H * h w) * A.e H w ω else 0) =
      α * G H * nullSumB A h K H ω := by
    unfold nullSumB
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  rw [hsum] at hb
  simpa using hb

theorem procB_bound (A : AnalystB B Ω) {α : ℝ} (hα : 0 < α) (K : ℕ)
    (φ : List Ω → List (Fin B) → ℕ → ℝ) (G : List Ω → ℝ) (h : List (Fin B) → ℝ)
    (hG : ∀ H, 0 ≤ G H) (hh : ∀ u, 0 ≤ h u) (hφ : ∀ H u T, φ H u T ≤ G H * h u)
    (he : ∀ H u ω, 0 ≤ A.e H u ω) :
    ∀ (rest H : List Ω) (R V T : ℕ),
      ((procB A α K φ H rest R V T).2 : ℝ) ≤
        V + ((procB A α K φ H rest R V T).1 : ℝ) * (α * bd G (nullSumB A h K) H rest) := by
  intro rest
  induction rest with
  | nil => intro H R V T; simp [procB, bd]
  | cons ω rest ih =>
    intro H R V T
    rw [procB]
    have h1 := ih (H ++ [ω]) (R + nzc (panelOutB A α K φ H ω R T).1)
      (V + (panelOutB A α K φ H ω R T).2) (T + (panelOutB A α K φ H ω R T).1.length)
    have hge := procB_fst_ge A α K φ rest (H ++ [ω]) (R + nzc (panelOutB A α K φ H ω R T).1)
      (V + (panelOutB A α K φ H ω R T).2) (T + (panelOutB A α K φ H ω R T).1.length)
    have hp := panelOutB_bound A hα K φ G h hG hh hφ he H ω R T
    set fin := procB A α K φ (H ++ [ω]) rest (R + nzc (panelOutB A α K φ H ω R T).1)
      (V + (panelOutB A α K φ H ω R T).2) (T + (panelOutB A α K φ H ω R T).1.length)
    have hgeR : (R : ℝ) + (nzc (panelOutB A α K φ H ω R T).1 : ℝ) ≤ (fin.1 : ℝ) := by
      exact_mod_cast hge
    have hnn : 0 ≤ α * G H * nullSumB A h K H ω :=
      mul_nonneg (mul_nonneg hα.le (hG H)) (nullSumB_nonneg A hh he K H ω)
    have h2 : ((panelOutB A α K φ H ω R T).2 : ℝ) ≤
        (fin.1 : ℝ) * (α * G H * nullSumB A h K H ω) :=
      hp.trans (mul_le_mul_of_nonneg_right hgeR hnn)
    have : (fin.2 : ℝ) ≤ V + (fin.1 : ℝ) * (α * G H * nullSumB A h K H ω) +
        (fin.1 : ℝ) * (α * bd G (nullSumB A h K) (H ++ [ω]) rest) := by
      push_cast at h1
      linarith
    simp only [bd]
    nlinarith

/-- Pointwise FDP bound: `FDP ≤ α ∑_j G_j · nullSumB_j`. -/
theorem fdpB_le (A : AnalystB B Ω) {α : ℝ} (hα : 0 < α) (K : ℕ)
    (φ : List Ω → List (Fin B) → ℕ → ℝ) (G : List Ω → ℝ) (h : List (Fin B) → ℝ)
    (hG : ∀ H, 0 ≤ G H) (hh : ∀ u, 0 ≤ h u) (hφ : ∀ H u T, φ H u T ≤ G H * h u)
    (he : ∀ H u ω, 0 ≤ A.e H u ω) (L : List Ω) :
    fdpB A α K φ L ≤ α * bd G (nullSumB A h K) [] L := by
  have hbd : 0 ≤ bd G (nullSumB A h K) [] L := by
    have : ∀ (rest H : List Ω), 0 ≤ bd G (nullSumB A h K) H rest := by
      intro rest
      induction rest with
      | nil => intro H; simp [bd]
      | cons ω rest ih =>
        intro H
        simp only [bd]
        exact add_nonneg (mul_nonneg (hG H) (nullSumB_nonneg A hh he K H ω)) (ih _)
    exact this L []
  have hb := procB_bound A hα K φ G h hG hh hφ he L [] 0 0 0
  unfold fdpB
  rw [div_le_iff₀ (lt_max_of_lt_right one_pos)]
  have hS : 0 ≤ α * bd G (nullSumB A h K) [] L := mul_nonneg hα.le hbd
  calc _ ≤ _ := by simpa using hb
    _ = _ := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hS

end Panels

/-- **Theorem 2 for `B`-symbol feedback (several panels, per-panel budgets).** Panels are
independent: sample space `Fin J → Ω`, weights `∏ P j (x j)` (probability vectors). The analyst
(`AnalystB`) is arbitrary and deterministic; the e-variable, nullness and stopping rule at a node
depend on the earlier panels `H` and the within-panel symbol transcript `u` but not on the current
panel, and null nodes have `∑ P_j e_{H,u} ≤ 1`; the emitted non-zero symbol may depend on the
current sample. The level at a query with `R` commits so far is `min(1, α (R + 1) φ)`, any
`φ H u T ≤ G(H) h(u)`, with `G ≥ 0`, `∑_j G(H_j) ≤ 1` on every path, `h ≥ 0`,
`∑_{|u|<K} h(u) ≤ 1` over `B`-ary transcripts. Then `FDR ≤ α`, for all `J`, `K`, `B`. -/
theorem fdr_control_panels_B {B : ℕ} [NeZero B] {Ω : Type*} [Fintype Ω] (J K : ℕ)
    (P : ℕ → Ω → ℝ) (hP0 : ∀ j ω, 0 ≤ P j ω) (hP1 : ∀ j, ∑ ω, P j ω = 1)
    (A : AnalystB B Ω) (he : ∀ H u ω, 0 ≤ A.e H u ω)
    (hnull : ∀ H : List Ω, H.length < J → ∀ u, A.nul H u = true →
      ∑ ω, P H.length ω * A.e H u ω ≤ 1)
    (G : List Ω → ℝ) (hG0 : ∀ H, 0 ≤ G H)
    (hGsum : ∀ L : List Ω, L.length = J → ∑ j ∈ range J, G (L.take j) ≤ 1)
    (h : List (Fin B) → ℝ) (hh0 : ∀ u, 0 ≤ h u)
    (hhsum : ∑ t ∈ range K, ∑ u ∈ strsB B t, h u ≤ 1)
    (φ : List Ω → List (Fin B) → ℕ → ℝ) (hφ : ∀ H u T, φ H u T ≤ G H * h u)
    {α : ℝ} (hα : 0 < α) :
    ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) * fdpB A α K φ (List.ofFn x) ≤ α := by
  have hD : ∀ H : List Ω, H.length < J →
      ∑ ω, P H.length ω * nullSumB A h K H ω ≤ 1 := by
    intro H hH
    unfold nullSumB
    rw [sum_swap_treeB (P H.length) (range K)
      (fun w ω => if A.nul H w = true then h w * A.e H w ω else 0)]
    refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun w _ => ?_) hhsum
    by_cases hw : A.nul H w = true
    · simp only [hw, ↓reduceIte]
      calc ∑ ω, P H.length ω * (h w * A.e H w ω) = h w * ∑ ω, P H.length ω * A.e H w ω := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
        _ ≤ h w * 1 := mul_le_mul_of_nonneg_left (hnull H hH w hw) (hh0 w)
        _ = h w := mul_one _
    · simp [hw, hh0 w]
  have hclaim := exS_bd_le P hP0 hP1 J G hG0 (nullSumB A h K) hD J [] (by simp)
  have hmain : ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) * fdpB A α K φ (List.ofFn x) ≤
      ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) *
        (α * bd G (nullSumB A h K) [] (List.ofFn x)) := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (fdpB_le A hα K φ G h hG0 hh0 hφ he _) (Finset.prod_nonneg fun j _ => hP0 _ _)
  refine hmain.trans ?_
  have hpi : ∀ F : List Ω → ℝ, ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) * F (List.ofFn x) =
      ExS P J [] F := fun F => by
    have := sum_pi_eq_exS P J [] F
    simpa using this
  have e1 : ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) *
        (α * bd G (nullSumB A h K) [] (List.ofFn x)) =
      α * ExS P J [] (bd G (nullSumB A h K) []) := by
    rw [← hpi (bd G (nullSumB A h K) []), Finset.mul_sum]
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

/-- The Theorem D level factor for `B` symbols: `epochBudget |H| * countHB B γ u`, i.e.
`G_j γ_s w(r)/(C(s-1, r) (B-1)^r)` with `j = |H| + 1`, `s = |u| + 1`, `r` the number of non-zero
symbols of `u`, `G_j = 1/(j(j+1))`, `w(r) = 1/((r+1)(r+2))`. -/
lemma epoch_level_formula_B (B : ℕ) (γ : ℕ → ℝ) {Ω : Type*} (H : List Ω) (u : List (Fin B)) :
    epochBudget H.length * countHB B γ u =
      (1 / (((H.length + 1 : ℕ) : ℝ) * (((H.length + 1 : ℕ) : ℝ) + 1))) * γ (u.length + 1) *
        (1 / (((nzc u : ℝ) + 1) * ((nzc u : ℝ) + 2))) /
          ((u.length.choose (nzc u) : ℝ) * (((B - 1 : ℕ) : ℝ) ^ nzc u)) := by
  unfold epochBudget countHB bSymbolCountCode
  push_cast
  field_simp
  ring

/-- **Theorem D for `B`-symbol feedback.** Panel epoch `j` (1-based) has budget `G_j = 1/(j(j+1))`;
at the query with 1-based index `s` on the current panel, `r` non-zero symbols (commits) on this
panel and `R` online rejections in the whole run, the level is
`min(1, α (R+1) G_j γ_s w(r) / (C(s-1, r) (B-1)^r))` (`epoch_level_formula_B`), `B ≥ 2`. For
`γ ≥ 0` with `∑_{t ≤ K} γ_t ≤ 1`, every adaptive analyst, any number `J` of panels and any `K`,
the FDR over online rejections is at most `α`. -/
theorem fdr_epoch_count_code_B {B : ℕ} [NeZero B] (hB : 2 ≤ B) {Ω : Type*} [Fintype Ω]
    (J K : ℕ) (P : ℕ → Ω → ℝ) (hP0 : ∀ j ω, 0 ≤ P j ω) (hP1 : ∀ j, ∑ ω, P j ω = 1)
    (A : AnalystB B Ω) (he : ∀ H u ω, 0 ≤ A.e H u ω)
    (hnull : ∀ H : List Ω, H.length < J → ∀ u, A.nul H u = true →
      ∑ ω, P H.length ω * A.e H u ω ≤ 1)
    (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (hγsum : ∑ t ∈ range K, γ (t + 1) ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) *
      fdpB A α K (fun H u _ => epochBudget H.length * countHB B γ u) (List.ofFn x) ≤ α := by
  refine fdr_control_panels_B J K P hP0 hP1 A he hnull (fun H => epochBudget H.length)
    (fun H => ?_) ?_ (countHB B γ) (fun u => ?_) ?_ _ (fun H u T => le_rfl) hα
  · unfold epochBudget; positivity
  · intro L hL
    have : ∑ j ∈ range J, epochBudget (L.take j).length = ∑ j ∈ range J, epochBudget j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [List.length_take, hL, min_eq_left (Finset.mem_range.mp hj).le]
    rw [this, epoch_budget_sum J]
    have : 0 ≤ 1 / ((J : ℝ) + 1) := by positivity
    linarith
  · unfold countHB; exact mul_nonneg (hγ _) (bSymbolCountCode_nonneg _ _ _)
  · exact (count_code_tree_sum_le_B B hB γ hγ K).trans hγsum

/-! ### The case `B = 2` is the binary theorem

For `B = 2` the only non-zero symbol is `1`, so a `2`-symbol feedback is a commit bit. The
following transports an `AnalystB 2` along `Bool ≃ Fin 2` to a binary `Analyst`, shows the two runs
coincide, and derives the `B = 2` case of Theorem D from `Formal.Stats.ELONDReuse.fdr_epoch_count_code`. -/

/-- The embedding `Bool → Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def bitSym (b : Bool) : Fin 2 := if b then 1 else 0

lemma bitSym_decide (a : Fin 2) : bitSym (decide (a.val ≠ 0)) = a := by
  fin_cases a <;> simp [bitSym]

lemma nzc_map_bitSym (w : List Bool) : nzc (w.map bitSym) = commits w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons, nzc_cons, ih, commits_cons]
    cases b <;> simp [bitSym]

lemma emitSym_val_ne_iff {B : ℕ} [NeZero B] (a e : ℝ) (σ : {x : Fin B // x ≠ 0}) :
    (emitSym a e σ).val ≠ 0 ↔ commitB a e = true := by
  constructor
  · exact emitSym_commit
  · intro h
    unfold emitSym
    simp only [h, ↓reduceIte]
    intro h0
    exact σ.2 (Fin.ext (by simpa using h0))

/-- Run correspondence: the binary run with decisions pulled back along `bitSym` is the image of
the `2`-symbol run. -/
lemma runFrom_map_bitSym (cont nl : List (Fin 2) → Bool) (s : List (Fin 2) → Fin 2)
    (cont' nl' c' : List Bool → Bool) (hcont : ∀ w, cont' w = cont (w.map bitSym))
    (hnl : ∀ w, nl' w = nl (w.map bitSym))
    (hc : ∀ w, c' w = decide ((s (w.map bitSym)).val ≠ 0)) :
    ∀ (m : ℕ) (w : List Bool) (v : ℕ),
      (runFrom cont' c' nl' m w v).1.map bitSym = (runFromB cont nl s m (w.map bitSym) v).1 ∧
        (runFrom cont' c' nl' m w v).2 = (runFromB cont nl s m (w.map bitSym) v).2 := by
  intro m
  induction m with
  | zero => intro w v; simp [runFrom, runFromB]
  | succ m ih =>
    intro w v
    by_cases hct : cont (w.map bitSym) = true
    · have hct' : cont' w = true := by rw [hcont]; exact hct
      have h1 : runFrom cont' c' nl' (m + 1) w v =
          runFrom cont' c' nl' m (c' w :: w) (v + if (c' w && nl' w) = true then 1 else 0) := by
        simp [runFrom, hct']
      have h2 : runFromB cont nl s (m + 1) (w.map bitSym) v =
          runFromB cont nl s m (s (w.map bitSym) :: w.map bitSym)
            (v + if ((s (w.map bitSym)).val ≠ 0 ∧ nl (w.map bitSym) = true) then 1 else 0) := by
        simp [runFromB, hct]
      rw [h1, h2]
      have hmap : (c' w :: w).map bitSym = s (w.map bitSym) :: w.map bitSym := by
        rw [List.map_cons, hc, bitSym_decide]
      have hif : (if (c' w && nl' w) = true then 1 else 0) =
          if ((s (w.map bitSym)).val ≠ 0 ∧ nl (w.map bitSym) = true) then 1 else 0 := by
        simp [hc, hnl]
      rw [hif]
      have := ih (c' w :: w) (v + if ((s (w.map bitSym)).val ≠ 0 ∧ nl (w.map bitSym) = true)
        then 1 else 0)
      rw [hmap] at this
      exact this
    · have hct' : cont' w ≠ true := by rw [hcont]; exact hct
      have h1 : runFrom cont' c' nl' (m + 1) w v = (w, v) := by simp [runFrom, hct']
      have h2 : runFromB cont nl s (m + 1) (w.map bitSym) v = (w.map bitSym, v) := by
        simp [runFromB, hct]
      rw [h1, h2]
      exact ⟨rfl, rfl⟩

lemma bSymbolCountCode_two (d r : ℕ) : bSymbolCountCode 2 d r = countCode d r := by
  unfold bSymbolCountCode countCode
  simp

lemma countHB_two_map (γ : ℕ → ℝ) (w : List Bool) :
    countHB 2 γ (w.map bitSym) = countH γ w := by
  unfold countHB countH
  rw [List.length_map, nzc_map_bitSym, bSymbolCountCode_two]

/-- The binary analyst obtained from a `2`-symbol analyst. -/
def toBinary {Ω : Type*} (A : AnalystB 2 Ω) : Analyst Ω where
  e H w ω := A.e H (w.map bitSym) ω
  nul H w := A.nul H (w.map bitSym)
  cont H w := A.cont H (w.map bitSym)

lemma panelOut_toBinary {Ω : Type*} (A : AnalystB 2 Ω) (α : ℝ) (K : ℕ)
    (φ : List Ω → List (Fin 2) → ℕ → ℝ) (φ' : List Ω → List Bool → ℕ → ℝ)
    (hφ : ∀ H w T, φ' H w T = φ H (w.map bitSym) T) (H : List Ω) (ω : Ω) (R T : ℕ) :
    (panelOut (toBinary A) α K φ' H ω R T).1.map bitSym = (panelOutB A α K φ H ω R T).1 ∧
      (panelOut (toBinary A) α K φ' H ω R T).2 = (panelOutB A α K φ H ω R T).2 := by
  unfold panelOut panelOutB
  have := runFrom_map_bitSym ((A.cont H)) (A.nul H)
    (fun u => emitSym (lev α (R + nzc u) (φ H u (T + u.length))) (A.e H u ω) (A.sym H u ω))
    ((toBinary A).cont H) ((toBinary A).nul H)
    (fun u => commitB (lev α (R + commits u) (φ' H u (T + u.length))) ((toBinary A).e H u ω))
    (fun w => rfl) (fun w => rfl)
    (fun w => by
      simp only [toBinary, hφ, nzc_map_bitSym, List.length_map]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, emitSym_val_ne_iff]) K [] 0
  simpa using this

lemma proc_toBinary {Ω : Type*} (A : AnalystB 2 Ω) (α : ℝ) (K : ℕ)
    (φ : List Ω → List (Fin 2) → ℕ → ℝ) (φ' : List Ω → List Bool → ℕ → ℝ)
    (hφ : ∀ H w T, φ' H w T = φ H (w.map bitSym) T) :
    ∀ (rest H : List Ω) (R V T : ℕ),
      proc (toBinary A) α K φ' H rest R V T = procB A α K φ H rest R V T := by
  intro rest
  induction rest with
  | nil => intro H R V T; simp [proc, procB]
  | cons ω rest ih =>
    intro H R V T
    rw [proc, procB]
    obtain ⟨h1, h2⟩ := panelOut_toBinary A α K φ φ' hφ H ω R T
    have hc : nzc (panelOutB A α K φ H ω R T).1 = commits (panelOut (toBinary A) α K φ' H ω R T).1 := by
      rw [← h1, nzc_map_bitSym]
    have hl : (panelOutB A α K φ H ω R T).1.length =
        (panelOut (toBinary A) α K φ' H ω R T).1.length := by
      rw [← h1, List.length_map]
    rw [hc, hl, ← h2]
    exact ih _ _ _ _

lemma fdp_toBinary {Ω : Type*} (A : AnalystB 2 Ω) (α : ℝ) (K : ℕ)
    (φ : List Ω → List (Fin 2) → ℕ → ℝ) (φ' : List Ω → List Bool → ℕ → ℝ)
    (hφ : ∀ H w T, φ' H w T = φ H (w.map bitSym) T) (L : List Ω) :
    fdp (toBinary A) α K φ' L = fdpB A α K φ L := by
  unfold fdp fdpB
  rw [proc_toBinary A α K φ φ' hφ]

/-- **Theorem D for `B = 2`, from the binary theorem.** The `2`-symbol statement
`fdr_epoch_count_code_B` at `B = 2` is `Formal.Stats.ELONDReuse.fdr_epoch_count_code` applied to
the transported analyst `toBinary A` (the weight `w(r)/(C(d, r) 1^r)` is the binary count code). -/
theorem fdr_epoch_count_code_two {Ω : Type*} [Fintype Ω] (J K : ℕ) (P : ℕ → Ω → ℝ)
    (hP0 : ∀ j ω, 0 ≤ P j ω) (hP1 : ∀ j, ∑ ω, P j ω = 1)
    (A : AnalystB 2 Ω) (he : ∀ H u ω, 0 ≤ A.e H u ω)
    (hnull : ∀ H : List Ω, H.length < J → ∀ u, A.nul H u = true →
      ∑ ω, P H.length ω * A.e H u ω ≤ 1)
    (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (hγsum : ∑ t ∈ range K, γ (t + 1) ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    ∑ x : Fin J → Ω, (∏ j : Fin J, P j (x j)) *
      fdpB A α K (fun H u _ => epochBudget H.length * countHB 2 γ u) (List.ofFn x) ≤ α := by
  have h := fdr_epoch_count_code J K P hP0 hP1 (toBinary A) (fun H w ω => he H _ ω)
    (fun H hH w hw => hnull H hH _ hw) γ hγ hγsum hα
  convert h using 3 with x _
  exact (fdp_toBinary A α K _ _ (fun H w T => by simp [countHB_two_map]) _).symm

end Formal.Stats.ELONDReuse.BSymbol
