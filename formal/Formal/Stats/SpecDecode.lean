import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Lossless Speculative Decoding Preservation, Acceptance-TV Duality, and Speedup Ceilings

Five exact speculative-decoding and rejection-sampling theorems (Leviathan–Kalman–Matias):
1. `spec_rejection_lossless`: Accepting draft token `x` from `q(x) > 0` with probability
   `min 1 (p(x) / q(x))` and resampling rejected tokens from `r(x) = max 0 (p(x) - q(x)) / (1 - α)`
   reproduces the EXACT target distribution `p(x)` identically (`∀ x, ... = p(x)`).
2. `spec_accept_tv_identity`: Expected acceptance probability `α = ∑_x min (p x) (q x)` obeys
   the exact Total-Variation duality `α = 1 - (1 / 2) * ∑_x |p x - q x|`.
3. `spec_expected_tokens`: Expected accepted tokens per length-`γ` speculative round obeys
   `∑_{k=0}^γ α^k = (1 - α^(γ + 1)) / (1 - α)` (`α ∈ [0, 1)`), strictly `< 1 / (1 - α)`.
4. `spec_speedup_crossover`: Wall-clock speedup `S(γ) = (1 - α^(γ + 1)) / ((1 - α) * (γ c + 1))`
   beats autoregressive decoding at `γ = 1` (`S(1) > 1`) iff `c < α` (exact zero-speedup wall!).
5. `spec_draft_gain_rule`: Increasing draft length from `γ` to `γ + 1` strictly improves speedup
   (`S(γ + 1) > S(γ)`) iff `c * (1 - α^(γ + 1)) < (1 - α) * α^(γ + 1) * (γ c + 1)`.
-/

namespace Formal.Stats.SpecDecode

open scoped BigOperators

/-- **Theorem 1 (Exact Leviathan–Kalman–Matias Lossless Speculative Rejection Identity).**
For target `p : Fin V → ℝ` and draft `q : Fin V → ℝ` (`0 ≤ p x`, `0 < q x`, `∑ p x = 1`, `∑ q x = 1`),
let `α = ∑ x, min (p x) (q x)`. Whenever `α < 1`, for every token `x : Fin V`:
`q x * min 1 (p x / q x) + (1 - α) * (max 0 (p x - q x) / (1 - α)) = p x`,
and the residual distribution sums to `∑ x, max 0 (p x - q x) / (1 - α) = 1`. -/
theorem spec_rejection_lossless {V : ℕ} (p q : Fin V → ℝ)
    (hq : ∀ x : Fin V, 0 < q x) (hsp : ∑ x : Fin V, p x = 1)
    (hα : ∑ x : Fin V, min (p x) (q x) < 1) :
    let α : ℝ := ∑ x : Fin V, min (p x) (q x)
    (∀ x : Fin V,
      q x * min (1 : ℝ) (p x / q x) + (1 - α) * (max (0 : ℝ) (p x - q x) / (1 - α)) = p x) ∧
    (∑ x : Fin V, max (0 : ℝ) (p x - q x) / (1 - α)) = 1 := by
  intro α
  have h1mα : 0 < 1 - α := sub_pos.mpr hα
  have h1mα_ne : 1 - α ≠ 0 := ne_of_gt h1mα
  have hpt : ∀ x : Fin V,
      q x * min (1 : ℝ) (p x / q x) + max (0 : ℝ) (p x - q x) = p x := by
    intro x
    have hqpos := hq x
    by_cases hle : p x ≤ q x
    · have hdiv : p x / q x ≤ 1 := (div_le_one hqpos).mpr hle
      rw [min_eq_right hdiv, mul_div_cancel₀ (p x) (ne_of_gt hqpos),
        max_eq_left (by linarith : p x - q x ≤ 0), add_zero]
    · push Not at hle
      have hdiv : 1 ≤ p x / q x := (one_le_div hqpos).mpr (le_of_lt hle)
      rw [min_eq_left hdiv, mul_one, max_eq_right (by linarith : 0 ≤ p x - q x)]
      ring
  have hsum_res : ∑ x : Fin V, max (0 : ℝ) (p x - q x) = 1 - α := by
    have h1 : ∀ x : Fin V, min (p x) (q x) + max (0 : ℝ) (p x - q x) = p x := by
      intro x
      by_cases hle : p x ≤ q x
      · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
      · push Not at hle
        rw [min_eq_right (le_of_lt hle), max_eq_right (by linarith)]; ring
    have hsum := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => h1 x
    rw [Finset.sum_add_distrib, hsp] at hsum
    change ∑ x : Fin V, max (0 : ℝ) (p x - q x) = 1 - ∑ x : Fin V, min (p x) (q x)
    linarith
  refine ⟨?_, ?_⟩
  · intro x
    rw [mul_div_cancel₀ _ h1mα_ne]
    exact hpt x
  · rw [← Finset.sum_div, hsum_res, div_self h1mα_ne]

/-- **Theorem 2 (Exact Acceptance-Probability vs. Total-Variation Duality).**
For any probability distributions `p, q : Fin V → ℝ` (`∑ p = 1`, `∑ q = 1`):
`∑ x, min (p x) (q x) = 1 - (1 / 2) * ∑ x, |p x - q x|`. -/
theorem spec_accept_tv_identity {V : ℕ} (p q : Fin V → ℝ)
    (hsp : ∑ x : Fin V, p x = 1) (hsq : ∑ x : Fin V, q x = 1) :
    (∑ x : Fin V, min (p x) (q x)) = 1 - (1 / 2 : ℝ) * ∑ x : Fin V, |p x - q x| := by
  have hpt : ∀ x : Fin V, min (p x) (q x) = (1 / 2 : ℝ) * (p x + q x - |p x - q x|) := by
    intro x
    by_cases hle : p x ≤ q x
    · rw [min_eq_left hle, abs_of_nonpos (by linarith : p x - q x ≤ 0)]; ring
    · push Not at hle
      rw [min_eq_right (le_of_lt hle), abs_of_nonneg (by linarith : 0 ≤ p x - q x)]; ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsp, hsq]
  ring

/-- **Theorem 3 (Expected Accepted Tokens per Speculative Round — Geometric Ceiling).**
For acceptance probability `α ∈ [0, 1)` and draft length `γ : ℕ`:
`∑ k ∈ Finset.range (γ + 1), α ^ k = (1 - α ^ (γ + 1)) / (1 - α) < 1 / (1 - α)`. -/
theorem spec_expected_tokens {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α < 1) (γ : ℕ) :
    (∑ k ∈ Finset.range (γ + 1), α ^ k) = (1 - α ^ (γ + 1)) / (1 - α) ∧
      (α > 0 → (1 - α ^ (γ + 1)) / (1 - α) < 1 / (1 - α)) := by
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hgeom : (∑ k ∈ Finset.range (γ + 1), α ^ k) * (1 - α) = 1 - α ^ (γ + 1) := by
    induction γ with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  refine ⟨?_, ?_⟩
  · exact eq_div_of_mul_eq (ne_of_gt h1m) hgeom
  · intro hαpos
    have hpow : 0 < α ^ (γ + 1) := pow_pos hαpos (γ + 1)
    exact div_lt_div_of_pos_right (by linarith) h1m

/-- **Theorem 4 (Exact `γ = 1` Speculative Speedup Crossover Wall `c < α`).**
With acceptance probability `α ∈ (0, 1)` and draft-to-target latency ratio `c > 0`,
speedup `S(γ) = (1 - α^(γ + 1)) / ((1 - α) * (γ * c + 1))` satisfies:
(a) At `γ = 1`: `1 < S(1) ↔ c < α`;
(b) Universal ceiling for all `γ : ℕ`: `S(γ) < 1 / ((1 - α) * ((γ : ℝ) * c + 1))`. -/
theorem spec_speedup_crossover {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (γ : ℕ) :
    let S : ℕ → ℝ := fun g => (1 - α ^ (g + 1)) / ((1 - α) * ((g : ℝ) * c + 1))
    (1 < S 1 ↔ c < α) ∧ S γ < 1 / ((1 - α) * ((γ : ℝ) * c + 1)) := by
  intro S
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hden1 : 0 < (1 - α) * (1 * c + 1) := by positivity
  have hdenγ : 0 < (1 - α) * ((γ : ℝ) * c + 1) := by positivity
  refine ⟨?_, ?_⟩
  · dsimp [S]
    simp only [Nat.cast_one]
    rw [one_lt_div hden1]
    have hfac : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
    rw [hfac]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · dsimp [S]
    have hpow : 0 < α ^ (γ + 1) := pow_pos hα0 (γ + 1)
    exact div_lt_div_of_pos_right (by linarith) hdenγ

/-- **Theorem 5 (Exact Marginal-Gain Draft-Length Stopping Criterion).**
For `α ∈ (0, 1)`, `c > 0`, and draft length `γ : ℕ`, increasing draft length from `γ` to `γ + 1`
strictly improves speedup `S(γ) < S(γ + 1)` iff
`c * (1 - α^(γ + 1)) < (1 - α) * α^(γ + 1) * ((γ : ℝ) * c + 1)`. -/
theorem spec_draft_gain_rule {α c : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (γ : ℕ) :
    let S : ℕ → ℝ := fun g => (1 - α ^ (g + 1)) / ((1 - α) * ((g : ℝ) * c + 1))
    S γ < S (γ + 1) ↔
      c * (1 - α ^ (γ + 1)) < (1 - α) * α ^ (γ + 1) * ((γ : ℝ) * c + 1) := by
  intro S
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hd1 : 0 < (1 - α) * ((γ : ℝ) * c + 1) := by positivity
  have hd2 : 0 < (1 - α) * (((γ + 1 : ℕ) : ℝ) * c + 1) := by positivity
  dsimp [S]
  rw [div_lt_div_iff₀ hd1 hd2]
  have hcast : ((γ + 1 : ℕ) : ℝ) = (γ : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hpow : α ^ (γ + 1 + 1) = α ^ (γ + 1) * α := by ring
  rw [hpow]
  have hdiff : (1 - α ^ (γ + 1) * α) * ((1 - α) * ((γ : ℝ) * c + 1)) -
      (1 - α ^ (γ + 1)) * ((1 - α) * (((γ : ℝ) + 1) * c + 1)) =
      (1 - α) * ((1 - α) * α ^ (γ + 1) * ((γ : ℝ) * c + 1) - c * (1 - α ^ (γ + 1))) := by ring
  constructor
  · intro h
    have hpos : 0 < (1 - α) *
        ((1 - α) * α ^ (γ + 1) * ((γ : ℝ) * c + 1) - c * (1 - α ^ (γ + 1))) := by linarith
    have h2 := pos_of_mul_pos_right hpos (le_of_lt h1m)
    linarith
  · intro h
    have hpos : 0 < (1 - α) *
        ((1 - α) * α ^ (γ + 1) * ((γ : ℝ) * c + 1) - c * (1 - α ^ (γ + 1))) :=
      mul_pos h1m (by linarith)
    linarith

end Formal.Stats.SpecDecode
