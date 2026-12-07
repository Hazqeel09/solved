import Mathlib
import Formal.Stats.ELONDReuse

/-!
# e-LOND on reused panels over arbitrary probability spaces: the run and its pointwise bound

Companion of `Formal.Stats.ELONDReuse` (finite spaces) for arbitrary measurable spaces. This file
defines the whole run (all panels, all queries) as a function of the sample point and proves the
deterministic inequality behind Theorems 1, 2 and D:

`V / max(R, 1) ≤ α ∑_j G_j ∑_{u null} h(u) e_{j,u}`,

which uses nothing about the probability space, nothing about how the stopping/activity rule
depends on the sample, and it computes the final commit count `R` from the run instead of
assuming an inequality for it.

The proof idea (a pointwise Markov step with the cancellation of the factor `R + 1`, summing the
per-node bound over the transcript tree) is the one used in `Arah.GateReuse`
(`panel_fdp_pointwise_bound`, `/home/.../arah/lean/Arah/GateReuse.lean`); this version defines the
run itself (the recursion for `R`, `V` and the query counter across panels) instead of assuming
`R0 j ω + (panel commits) ≤ R_tot ω`.
-/

open Finset

namespace Formal.Stats.ELONDReuse.General

variable {Ω : Type*}

/-- An analyst facing panels `j = 0, 1, …`, each queried along a binary transcript tree.
Everything is a function of the sample point `ω : Ω` (of the whole experiment), so the e-variable,
the nullness flag, the activity rule and the level factor of the query at node `u` of panel `j`
may depend on everything; which dependence is *valid* is decided by the hypotheses of the
theorems, not by the shape of this structure. -/
structure Strategy (Ω : Type*) where
  /-- e-variable of the candidate queried at node `u` of panel `j` -/
  ev : ℕ → List Bool → Ω → ℝ
  /-- nullness flag of the node -/
  nl : ℕ → List Bool → Ω → Bool
  /-- whether a query is made at the node (otherwise the bit is `false` and no query is made) -/
  act : ℕ → List Bool → Ω → Bool
  /-- level factor at node `u` of panel `j` after `T` earlier queries in the whole run -/
  φ : ℕ → List Bool → ℕ → Ω → ℝ

/-- State of one panel after some steps: transcript (most recent bit first), number of queries
made, number of commits at null nodes. -/
structure PState where
  u : List Bool
  q : ℕ
  v : ℕ

/-- Commit bit of the query at the current node of panel `j`, started with `R0` commits and `T0`
queries in the whole run: the level is `min 1 (α (R0 + r(u) + 1) φ)`. -/
noncomputable def bitAt (S : Strategy Ω) (α : ℝ) (j R0 T0 : ℕ) (ω : Ω) (s : PState) : Bool :=
  S.act j s.u ω &&
    commitB (lev α (R0 + commits s.u) (S.φ j s.u (T0 + s.q) ω)) (S.ev j s.u ω)

/-- One step of the run on panel `j`. -/
noncomputable def stepP (S : Strategy Ω) (α : ℝ) (j R0 T0 : ℕ) (ω : Ω) (s : PState) : PState :=
  ⟨bitAt S α j R0 T0 ω s :: s.u, s.q + (if S.act j s.u ω = true then 1 else 0),
    s.v + (if (bitAt S α j R0 T0 ω s && S.nl j s.u ω) = true then 1 else 0)⟩

/-- State of panel `j` after `n` steps. -/
noncomputable def panelState (S : Strategy Ω) (α : ℝ) (j R0 T0 : ℕ) (ω : Ω) (n : ℕ) : PState :=
  (stepP S α j R0 T0 ω)^[n] ⟨[], 0, 0⟩

/-- Running totals of the whole run: commits `R`, commits at null nodes `V`, queries `T`. -/
structure Tot where
  R : ℕ
  V : ℕ
  T : ℕ

/-- Totals after the panels `0, …, j - 1`, each queried `K` times; the starting commit and query
counts of panel `j` are computed from the earlier panels. -/
noncomputable def tot (S : Strategy Ω) (α : ℝ) (K : ℕ) (ω : Ω) : ℕ → Tot
  | 0 => ⟨0, 0, 0⟩
  | j + 1 =>
    let t := tot S α K ω j
    let s := panelState S α j t.R t.T ω K
    ⟨t.R + commits s.u, t.V + s.v, t.T + s.q⟩

/-- Realised false discovery proportion `V / max(R, 1)` after `P` panels. -/
noncomputable def fdp (S : Strategy Ω) (α : ℝ) (K P : ℕ) (ω : Ω) : ℝ :=
  ((tot S α K ω P).V : ℝ) / max ((tot S α K ω P).R : ℝ) 1

section Run

variable (S : Strategy Ω) (α : ℝ) (j R0 T0 : ℕ) (ω : Ω)

lemma panelState_succ (n : ℕ) :
    panelState S α j R0 T0 ω (n + 1) = stepP S α j R0 T0 ω (panelState S α j R0 T0 ω n) := by
  unfold panelState
  rw [Function.iterate_succ_apply']

lemma panelState_zero : panelState S α j R0 T0 ω 0 = ⟨[], 0, 0⟩ := rfl

lemma panelState_length (n : ℕ) : (panelState S α j R0 T0 ω n).u.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [panelState_succ]; simp [stepP, ih]

lemma panelState_commits_succ (n : ℕ) :
    commits (panelState S α j R0 T0 ω (n + 1)).u =
      commits (panelState S α j R0 T0 ω n).u +
        if bitAt S α j R0 T0 ω (panelState S α j R0 T0 ω n) = true then 1 else 0 := by
  rw [panelState_succ]
  simp only [stepP]
  exact commits_cons _ _

lemma panelState_commits_mono {n m : ℕ} (h : n ≤ m) :
    commits (panelState S α j R0 T0 ω n).u ≤ commits (panelState S α j R0 T0 ω m).u := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    rw [panelState_commits_succ]; omega

lemma panelState_v (n : ℕ) :
    (panelState S α j R0 T0 ω n).v =
      ∑ k ∈ range n, if (bitAt S α j R0 T0 ω (panelState S α j R0 T0 ω k) &&
        S.nl j (panelState S α j R0 T0 ω k).u ω) = true then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [panelState_succ, Finset.sum_range_succ, ← ih]; rfl

/-- **Panel lemma.** On the sample `ω`, the number of commits at null nodes on panel `j` is at most
`R_f α G_j ∑_{null nodes} h e` for any upper bound `R_f` of the global commit count after panel
`j`, provided the level factors are at most `G_j h(u)`. No assumption on the activity rule, on
the e-variables beyond `e ≥ 0` or on the probability space. -/
theorem panel_bound {α : ℝ} (hα : 0 ≤ α) {G : ℝ} (hG : 0 ≤ G) (K : ℕ) (h : List Bool → ℝ)
    (hh : ∀ u, 0 ≤ h u) (he : ∀ u, u.length < K → 0 ≤ S.ev j u ω)
    (hφ : ∀ u, u.length < K → ∀ T, S.φ j u T ω ≤ G * h u) (Rf : ℕ)
    (hRf : R0 + commits (panelState S α j R0 T0 ω K).u ≤ Rf) :
    ((panelState S α j R0 T0 ω K).v : ℝ) ≤
      (Rf : ℝ) * (α * G * ∑ t ∈ range K, ∑ u ∈ strs t,
        if S.nl j u ω = true then h u * S.ev j u ω else 0) := by
  rw [panelState_v]
  push_cast
  have hF : ∀ u, u.length < K → 0 ≤ (if S.nl j u ω = true then h u * S.ev j u ω else 0) := by
    intro u hu
    split_ifs
    · exact mul_nonneg (hh u) (he u hu)
    · exact le_rfl
  have hX : ∀ t, t < K → 0 ≤ ∑ u ∈ strs t,
      (if S.nl j u ω = true then h u * S.ev j u ω else 0) := fun t ht =>
    Finset.sum_nonneg fun u hu => hF u (by rw [mem_strs.mp hu]; exact ht)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkK : k < K := Finset.mem_range.mp hk
  set s := panelState S α j R0 T0 ω k with hs
  have hslen : s.u.length = k := panelState_length S α j R0 T0 ω k
  have hnn : 0 ≤ (Rf : ℝ) * (α * G * ∑ u ∈ strs k,
      (if S.nl j u ω = true then h u * S.ev j u ω else 0)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hα hG) (hX k hkK))
  by_cases hc : (bitAt S α j R0 T0 ω s && S.nl j s.u ω) = true
  · rw [if_pos hc]
    have hb : bitAt S α j R0 T0 ω s = true := (Bool.and_eq_true_iff.mp hc).1
    have hnull : S.nl j s.u ω = true := (Bool.and_eq_true_iff.mp hc).2
    have hcm : commitB (lev α (R0 + commits s.u) (S.φ j s.u (T0 + s.q) ω))
        (S.ev j s.u ω) = true := by
      unfold bitAt at hb
      exact (Bool.and_eq_true_iff.mp hb).2
    have hbound := commit_bound (α := α) hα (R := R0 + commits s.u)
      (φ := S.φ j s.u (T0 + s.q) ω) (x := G * h s.u) (e := S.ev j s.u ω)
      (he s.u (by rw [hslen]; exact hkK)) (hφ s.u (by rw [hslen]; exact hkK) _) hcm
    have hRle : ((R0 + commits s.u + 1 : ℕ) : ℝ) ≤ (Rf : ℝ) := by
      refine Nat.cast_le.mpr ?_
      have h1 := panelState_commits_succ S α j R0 T0 ω k
      have h2 := panelState_commits_mono S α j R0 T0 ω (show k + 1 ≤ K from hkK)
      rw [if_pos hb, ← hs] at h1
      omega
    have hXnn : 0 ≤ α * (G * h s.u) * S.ev j s.u ω :=
      mul_nonneg (mul_nonneg hα (mul_nonneg hG (hh _))) (he s.u (by rw [hslen]; exact hkK))
    have h1 : (1 : ℝ) ≤ (Rf : ℝ) * (α * (G * h s.u) * S.ev j s.u ω) := by
      calc (1 : ℝ) ≤ (((R0 + commits s.u : ℕ) : ℝ) + 1) * (α * (G * h s.u) * S.ev j s.u ω) :=
            hbound
        _ = ((R0 + commits s.u + 1 : ℕ) : ℝ) * (α * (G * h s.u) * S.ev j s.u ω) := by
            push_cast; ring
        _ ≤ (Rf : ℝ) * (α * (G * h s.u) * S.ev j s.u ω) :=
            mul_le_mul_of_nonneg_right hRle hXnn
    have hmem : s.u ∈ strs k := mem_strs.mpr hslen
    have hsingle : h s.u * S.ev j s.u ω ≤ ∑ u ∈ strs k,
        (if S.nl j u ω = true then h u * S.ev j u ω else 0) := by
      have := Finset.single_le_sum (f := fun u => if S.nl j u ω = true then h u * S.ev j u ω else 0)
        (fun u hu => hF u (by rw [mem_strs.mp hu]; exact hkK)) hmem
      simpa [hnull] using this
    calc (1 : ℝ) ≤ (Rf : ℝ) * (α * (G * h s.u) * S.ev j s.u ω) := h1
      _ = (Rf : ℝ) * (α * G * (h s.u * S.ev j s.u ω)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hsingle (mul_nonneg hα hG)
  · rw [if_neg hc]; exact hnn

lemma tot_R_mono (K : ℕ) : ∀ {a b : ℕ}, a ≤ b → (tot S α K ω a).R ≤ (tot S α K ω b).R := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp [tot])

lemma tot_V (K : ℕ) (P : ℕ) :
    (tot S α K ω P).V = ∑ j ∈ range P,
      (panelState S α j (tot S α K ω j).R (tot S α K ω j).T ω K).v := by
  induction P with
  | zero => rfl
  | succ P ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- **Pointwise bound** (the deterministic core of Theorems 1, 2, D). For every sample point
`ω`, every activity rule and every analyst whose level factors satisfy `φ_j(u) ≤ G_j(ω) h(u)`:
`V / max(R, 1) ≤ α ∑_{j<P} G_j(ω) ∑_{|u|<K, u null} h(u) e_{j,u}(ω)`. -/
theorem fdp_le {α : ℝ} (hα : 0 ≤ α) (K P : ℕ) (G : ℕ → ℝ) (hG : ∀ j < P, 0 ≤ G j)
    (h : List Bool → ℝ) (hh : ∀ u, 0 ≤ h u)
    (he : ∀ j < P, ∀ u, u.length < K → 0 ≤ S.ev j u ω)
    (hφ : ∀ j < P, ∀ u, u.length < K → ∀ T, S.φ j u T ω ≤ G j * h u) :
    fdp S α K P ω ≤ α * ∑ j ∈ range P, G j * ∑ t ∈ range K, ∑ u ∈ strs t,
      if S.nl j u ω = true then h u * S.ev j u ω else 0 := by
  set X : ℕ → ℝ := fun j => ∑ t ∈ range K, ∑ u ∈ strs t,
      (if S.nl j u ω = true then h u * S.ev j u ω else 0) with hXdef
  have hXnn : ∀ j < P, 0 ≤ X j := fun j hj =>
    Finset.sum_nonneg fun t ht => Finset.sum_nonneg fun u hu => by
      split_ifs
      · exact mul_nonneg (hh u) (he j hj u (by rw [mem_strs.mp hu]; exact Finset.mem_range.mp ht))
      · exact le_rfl
  have hS : 0 ≤ α * ∑ j ∈ range P, G j * X j :=
    mul_nonneg hα (Finset.sum_nonneg fun j hj =>
      mul_nonneg (hG j (Finset.mem_range.mp hj)) (hXnn j (Finset.mem_range.mp hj)))
  set Rf := (tot S α K ω P).R with hRf
  have hper : ∀ j ∈ range P,
      ((panelState S α j (tot S α K ω j).R (tot S α K ω j).T ω K).v : ℝ) ≤
        (Rf : ℝ) * (α * (G j * X j)) := by
    intro j hj
    have hjP := Finset.mem_range.mp hj
    have := panel_bound S j (tot S α K ω j).R (tot S α K ω j).T ω hα (hG j hjP) K h hh
      (he j hjP) (hφ j hjP) Rf (by
        have h1 : (tot S α K ω (j + 1)).R = (tot S α K ω j).R +
            commits (panelState S α j (tot S α K ω j).R (tot S α K ω j).T ω K).u := rfl
        rw [← h1]
        exact tot_R_mono S α ω K (Nat.succ_le_of_lt hjP))
    calc _ ≤ _ := this
      _ = _ := by simp only [hXdef]; ring
  have hV : ((tot S α K ω P).V : ℝ) ≤ (Rf : ℝ) * (α * ∑ j ∈ range P, G j * X j) := by
    rw [tot_V]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hper
  unfold fdp
  rw [div_le_iff₀ (lt_max_of_lt_right one_pos)]
  calc ((tot S α K ω P).V : ℝ) ≤ (Rf : ℝ) * (α * ∑ j ∈ range P, G j * X j) := hV
    _ ≤ max (Rf : ℝ) 1 * (α * ∑ j ∈ range P, G j * X j) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hS
    _ = _ := by rw [mul_comm]

end Run

end Formal.Stats.ELONDReuse.General
