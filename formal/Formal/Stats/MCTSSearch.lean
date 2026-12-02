import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# UCB1 / UCT Pull Ceilings, Regret Decomposition, Alpha–Beta Soundness, and Verifier Bayes Lift

Five exact tree-search, bandit-exploration, and verifier-reranking theorems:
1. `ucb_subopt_pull_cap`: Exact UCB1 deterministic pull ceiling: whenever empirical means stay
   within `c √(L / n_i)` of true means and arm `i` has gap `Δ = μ* - μ_i > 0`, arm `i` cannot
   attain a UCB index `≥` the optimal arm's UCB index once `4 c^2 L / Δ^2 < n_i`.
2. `ucb_regret_decomp`: Exact pseudo-regret identity `T * μ* - ∑_i n_i * μ_i = ∑_i n_i * (μ* - μ_i)`
   for `∑ n_i = T`, nonnegative whenever every `μ_i ≤ μ*`.
3. `alpha_beta_pruning_ok`: Exact alpha–beta pruning soundness on a minimizing (and maximizing)
   node: if any single child `j` satisfies `v j ≤ α`, then `min_i v_i ≤ α` unconditionally
   (zero loss in minimax value from pruning remaining children).
4. `rollout_discount_tail`: Truncating a `γ`-discounted reward stream (`0 ≤ γ < 1`, `|r_t| ≤ R`)
   after depth `H` incurs finite-horizon tail error `≤ R * γ^H * (1 - γ^K) / (1 - γ) ≤ R * γ^H / (1 - γ)`.
5. `verifier_bayes_lift`: Accepting rollouts with an imperfect verifier of TPR `α` and FPR `β`
   yields posterior precision `p α / (p α + (1 - p) β)`, strictly beating base rate `p ∈ (0, 1)`
   if and only if `β < α`.
-/

namespace Formal.Stats.MCTSSearch

open scoped BigOperators

/-- **Theorem 1 (UCB1 / UCT Suboptimal-Arm Deterministic Pull Ceiling).**
Under good confidence events `μ* ≤ μ̂* + rad*` and `μ̂_i ≤ μ_i + c √(L / n_i)` (`c > 0`, `L ≥ 0`,
`n_i > 0`, `rad* ≥ 0`) for a suboptimal arm with gap `Δ = μ* - μ_i > 0`:
once `4 * c^2 * L / Δ^2 < n_i`, arm `i`'s UCB index is strictly below the optimal arm's UCB index
(`μ̂_i + c √(L / n_i) < μ̂* + rad*`). -/
theorem ucb_subopt_pull_cap {μstar μi μhatStar μhati radStar c L ni : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hni : 0 < ni)
    (hgap : 0 < μstar - μi)
    (hopt : μstar ≤ μhatStar + radStar)
    (hsub : μhati ≤ μi + c * Real.sqrt (L / ni))
    (hpull : 4 * c ^ 2 * L / (μstar - μi) ^ 2 < ni) :
    μhati + c * Real.sqrt (L / ni) < μhatStar + radStar := by
  set Δ : ℝ := μstar - μi
  have hΔ2 : 0 < Δ ^ 2 := pow_pos hgap 2
  have hrad_lt : 2 * c * Real.sqrt (L / ni) < Δ := by
    have hmul : 4 * c ^ 2 * L < ni * Δ ^ 2 := by
      have h1 := (div_lt_iff₀ hΔ2).mp hpull
      linarith
    have hdiv : 4 * c ^ 2 * (L / ni) < Δ ^ 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hni]
      linarith
    have hsq_eq : (2 * c * Real.sqrt (L / ni)) ^ 2 = 4 * c ^ 2 * (L / ni) := by
      have hnn : 0 ≤ L / ni := div_nonneg hL (le_of_lt hni)
      calc (2 * c * Real.sqrt (L / ni)) ^ 2 = 4 * c ^ 2 * Real.sqrt (L / ni) ^ 2 := by ring
        _ = 4 * c ^ 2 * (L / ni) := by rw [Real.sq_sqrt hnn]
    have hnn_lhs : 0 ≤ 2 * c * Real.sqrt (L / ni) := by positivity
    nlinarith
  linarith

/-- **Theorem 2 (Exact Bandit Pseudo-Regret Decomposition).**
For `K` arms with pull counts `n : Fin K → ℝ` (`0 ≤ n i`, `∑ n i = T`), true means `μ : Fin K → ℝ`,
and optimal mean `μstar` (`∀ i, μ i ≤ μstar`):
`T * μstar - ∑ i, n i * μ i = ∑ i, n i * (μstar - μ i) ≥ 0`. -/
theorem ucb_regret_decomp {K : ℕ} (n μ : Fin K → ℝ) {T μstar : ℝ}
    (hn : ∀ i : Fin K, 0 ≤ n i) (hsum : ∑ i : Fin K, n i = T)
    (hopt : ∀ i : Fin K, μ i ≤ μstar) :
    T * μstar - (∑ i : Fin K, n i * μ i) = ∑ i : Fin K, n i * (μstar - μ i) ∧
      0 ≤ ∑ i : Fin K, n i * (μstar - μ i) := by
  have hid : T * μstar - (∑ i : Fin K, n i * μ i) = ∑ i : Fin K, n i * (μstar - μ i) := by
    rw [← hsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hnn : 0 ≤ ∑ i : Fin K, n i * (μstar - μ i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (sub_nonneg.mpr (hopt i))
  exact ⟨hid, hnn⟩

/-- **Theorem 3 (Alpha–Beta Pruning Exact Minimax Soundness).**
For any non-empty finite child set `v : Fin m → ℝ` (`0 < m`):
(a) Beta/alpha cutoff at a MIN node: if any child `j` has `v j ≤ α`, then `Finset.inf' ... v ≤ α`;
(b) Alpha/beta cutoff at a MAX node: if any child `j` has `β ≤ v j`, then `β ≤ Finset.sup' ... v`. -/
theorem alpha_beta_pruning_ok {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (α β : ℝ) :
    let ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    ((∃ j : Fin m, v j ≤ α) → Finset.univ.inf' ne v ≤ α) ∧
    ((∃ j : Fin m, β ≤ v j) → β ≤ Finset.univ.sup' ne v) := by
  intro ne
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    exact le_trans (Finset.inf'_le v (Finset.mem_univ j)) hj
  · rintro ⟨j, hj⟩
    exact le_trans hj (Finset.le_sup' v (Finset.mem_univ j))

/-- **Theorem 4 (Discounted Rollout Depth-`H` Truncation Tail Error Bound).**
For discount factor `γ ∈ [0, 1)`, bounded rewards `|r t| ≤ R` (`0 ≤ R`), truncation depth `H : ℕ`,
and any finite horizon extension `K : ℕ`:
`|∑ k ∈ Finset.range K, γ ^ (H + k) * r (H + k)| ≤ R * γ^H * (1 - γ^K) / (1 - γ) ≤ R * γ^H / (1 - γ)`. -/
theorem rollout_discount_tail (r : ℕ → ℝ) {γ R : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : 0 ≤ R) (hr : ∀ t : ℕ, |r t| ≤ R) (H K : ℕ) :
    |∑ k ∈ Finset.range K, γ ^ (H + k) * r (H + k)| ≤ R * γ ^ H * (1 - γ ^ K) / (1 - γ) ∧
      R * γ ^ H * (1 - γ ^ K) / (1 - γ) ≤ R * γ ^ H / (1 - γ) := by
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have hgeom : (∑ k ∈ Finset.range K, γ ^ k) = (1 - γ ^ K) / (1 - γ) := by
    have h1 : (∑ k ∈ Finset.range K, γ ^ k) * (1 - γ) = 1 - γ ^ K := by
      induction K with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
    exact eq_div_of_mul_eq (ne_of_gt h1m) h1
  have h1 : |∑ k ∈ Finset.range K, γ ^ (H + k) * r (H + k)| ≤
      R * γ ^ H * (1 - γ ^ K) / (1 - γ) := by
    calc |∑ k ∈ Finset.range K, γ ^ (H + k) * r (H + k)|
        ≤ ∑ k ∈ Finset.range K, |γ ^ (H + k) * r (H + k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, γ ^ (H + k) * R := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
          exact mul_le_mul_of_nonneg_left (hr (H + k)) (pow_nonneg hγ0 _)
      _ = R * γ ^ H * ∑ k ∈ Finset.range K, γ ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_add]; ring
      _ = R * γ ^ H * (1 - γ ^ K) / (1 - γ) := by rw [hgeom]; ring
  have h2 : R * γ ^ H * (1 - γ ^ K) / (1 - γ) ≤ R * γ ^ H / (1 - γ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt h1m)
    have hpow : 0 ≤ γ ^ K := pow_nonneg hγ0 K
    have hrg : 0 ≤ R * γ ^ H := mul_nonneg hR (pow_nonneg hγ0 H)
    nlinarith
  exact ⟨h1, h2⟩

/-- **Theorem 5 (Imperfect Search Verifier Bayes Posterior Lift Criterion).**
For rollout base pass probability `p ∈ (0, 1)` and verifier rates `α > 0` (TPR), `β ≥ 0` (FPR):
posterior precision `p * α / (p * α + (1 - p) * β)` strictly beats base rate `p` if and only if
`β < α`. -/
theorem verifier_bayes_lift {p α β : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α) (hβ : 0 ≤ β) :
    p < p * α / (p * α + (1 - p) * β) ↔ β < α := by
  have hden : 0 < p * α + (1 - p) * β := by nlinarith
  rw [lt_div_iff₀ hden]
  have hdiff : p * α - p * (p * α + (1 - p) * β) = p * (1 - p) * (α - β) := by ring
  have hp1p : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  constructor
  · intro h
    have hpos : 0 < p * (1 - p) * (α - β) := by linarith
    have hsub := pos_of_mul_pos_right hpos (le_of_lt hp1p)
    linarith
  · intro h
    have hpos : 0 < p * (1 - p) * (α - β) := mul_pos hp1p (sub_pos.mpr h)
    linarith

end Formal.Stats.MCTSSearch
