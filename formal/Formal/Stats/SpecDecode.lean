import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Speculative Sampling over a Finite Vocabulary: Losslessness, Acceptance Rate, Tokens per Round

Setting: finite vocabulary `Fin V`, target distribution `p`, draft distribution `q` (`q x ≥ 0`),
all real-valued. One speculative-sampling step (Leviathan–Kalman–Matias 2023; Chen et al. 2023)
draws `X ~ q`, accepts with probability `min 1 (p X / q X)`, and on rejection draws from the
normalized positive part `(p - q)⁺ / ∑ (p - q)⁺`.

1. `spec_rejection_lossless`: the output distribution of this step, computed by the law of total
   probability (`outputProb`), equals `p x` for every token `x`.
2. `spec_accept_rate`: the acceptance probability `∑ q x * min 1 (p x / q x)` equals `∑ min (p x) (q x)`.
3. `spec_accept_tv_identity`: `∑ min (p x) (q x) = 1 - (1/2) ∑ |p x - q x|`.
4. `spec_accept_residual_pointwise`: the algebraic pointwise identity (for `0 < q`, rejection mass
   written as `1 - α`); an ingredient, not the lossless theorem.
5. `spec_tokens_pattern_expectation`: under i.i.d. acceptance with rate `α`, the expectation over
   all `2^γ` accept/reject patterns (product weights) of the number of tokens per round
   (`leadAccepted + 1`) equals `∑_{k ≤ γ} α^k`; `spec_tokens_first_step`: the first-step
   recursion `tokensPerRound` gives the same value.
6. `spec_expected_tokens`: the geometric closed form `(1 - α^(γ+1))/(1 - α)`.
7. `spec_speedup_eq_closed_form`, `spec_speedup_crossover`, `spec_draft_gain_rule`: properties of the
   cost-model speedup `S(γ) = E[tokens] / (γ c + 1)` (the cost model is a modelling assumption).
-/

namespace Formal.Stats.SpecDecode

open scoped BigOperators

/-- **Pointwise accept-plus-residual identity** (algebraic core; not by itself the lossless theorem).
For target `p : Fin V → ℝ` and draft `q : Fin V → ℝ` (`0 ≤ p x`, `0 < q x`, `∑ p x = 1`, `∑ q x = 1`),
let `α = ∑ x, min (p x) (q x)`. Whenever `α < 1`, for every token `x : Fin V`:
`q x * min 1 (p x / q x) + (1 - α) * (max 0 (p x - q x) / (1 - α)) = p x`,
and the residual distribution sums to `∑ x, max 0 (p x - q x) / (1 - α) = 1`. -/
theorem spec_accept_residual_pointwise {V : ℕ} (p q : Fin V → ℝ)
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


lemma geom_closed (α : ℝ) (γ : ℕ) (h : α ≠ 1) :
    (∑ k ∈ Finset.range (γ + 1), α ^ k) = (1 - α ^ (γ + 1)) / (1 - α) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  rw [eq_div_iff h1]
  induction γ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]; ring

/-- Acceptance probability `min 1 (p x / q x)` of the drafted token `x`. -/
noncomputable def accProb {V : ℕ} (p q : Fin V → ℝ) (x : Fin V) : ℝ := min 1 (p x / q x)

/-- Total probability that the drafted token is rejected: `∑ y, q y * (1 - accProb y)`. -/
noncomputable def rejectMass {V : ℕ} (p q : Fin V → ℝ) : ℝ :=
  ∑ y : Fin V, q y * (1 - accProb p q y)

/-- The residual (resampling) distribution `(p - q)⁺ / ∑ (p - q)⁺`. -/
noncomputable def residualDist {V : ℕ} (p q : Fin V → ℝ) (x : Fin V) : ℝ :=
  max 0 (p x - q x) / ∑ y : Fin V, max 0 (p y - q y)

/-- Probability that one speculative-sampling step outputs token `x`, by total probability:
draft `x` and accept, or reject some draft and resample `x` from the residual. -/
noncomputable def outputProb {V : ℕ} (p q : Fin V → ℝ) (x : Fin V) : ℝ :=
  q x * accProb p q x + rejectMass p q * residualDist p q x

lemma q_mul_accProb {V : ℕ} (p q : Fin V → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (x : Fin V) : q x * accProb p q x = min (p x) (q x) := by
  unfold accProb
  rcases (hq x).eq_or_lt with h0 | hpos
  · rw [← h0]; simp [min_eq_right (hp x)]
  · by_cases hle : p x ≤ q x
    · rw [min_eq_right ((div_le_one hpos).mpr hle), min_eq_left hle]
      field_simp
    · push Not at hle
      rw [min_eq_left ((one_le_div hpos).mpr hle.le), min_eq_right hle.le, mul_one]

lemma min_add_max {V : ℕ} (p q : Fin V → ℝ) (x : Fin V) :
    min (p x) (q x) + max (0 : ℝ) (p x - q x) = p x := by
  by_cases hle : p x ≤ q x
  · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
  · push Not at hle
    rw [min_eq_right hle.le, max_eq_right (by linarith)]; ring

/-- **Theorem (lossless speculative sampling, one position, finite vocabulary).**
For distributions `p, q` on `Fin V` (`p, q ≥ 0`, both summing to `1`), the output law of one
speculative-sampling step equals the target: `outputProb p q x = p x` for every token `x`.
No positivity of `q` is needed; if `p = q` the rejection mass is `0` and the residual is `0/0 = 0`
in Lean, which does not affect the identity. The output law is computed by total probability
(`outputProb`); the underlying joint probability space is not constructed. -/
theorem spec_rejection_lossless {V : ℕ} (p q : Fin V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hsp : ∑ x : Fin V, p x = 1) (hsq : ∑ x : Fin V, q x = 1) (x : Fin V) :
    outputProb p q x = p x := by
  have hZ : ∑ y : Fin V, max (0 : ℝ) (p y - q y) = 1 - ∑ y : Fin V, min (p y) (q y) := by
    have hsum := Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => min_add_max p q y
    rw [Finset.sum_add_distrib, hsp] at hsum
    linarith
  have hR : rejectMass p q = 1 - ∑ y : Fin V, min (p y) (q y) := by
    unfold rejectMass
    have : ∀ y : Fin V, q y * (1 - accProb p q y) = q y - min (p y) (q y) := by
      intro y; rw [mul_sub, mul_one, q_mul_accProb p q hp hq y]
    simp_rw [this]
    rw [Finset.sum_sub_distrib, hsq]
  have hRZ : rejectMass p q = ∑ y : Fin V, max (0 : ℝ) (p y - q y) := by rw [hR, hZ]
  unfold outputProb residualDist
  rw [q_mul_accProb p q hp hq x, hRZ]
  have key : (∑ y : Fin V, max (0 : ℝ) (p y - q y)) *
      (max (0 : ℝ) (p x - q x) / ∑ y : Fin V, max (0 : ℝ) (p y - q y)) =
      max (0 : ℝ) (p x - q x) := by
    by_cases hz : (∑ y : Fin V, max (0 : ℝ) (p y - q y)) = 0
    · have hle : max (0 : ℝ) (p x - q x) ≤ ∑ y : Fin V, max (0 : ℝ) (p y - q y) :=
        Finset.single_le_sum (f := fun y => max (0 : ℝ) (p y - q y))
          (fun y _ => le_max_left _ _) (Finset.mem_univ x)
      have h0 : max (0 : ℝ) (p x - q x) = 0 := le_antisymm (by rw [hz] at hle; exact hle) (le_max_left _ _)
      rw [hz, h0]; ring
    · field_simp
  rw [key]
  exact min_add_max p q x

/-- **Acceptance rate.** For `p, q ≥ 0`, `∑ x, q x * accProb x = ∑ x, min (p x) (q x)`: the
probability that a drafted token is accepted. Combined with `spec_accept_tv_identity` this is
`1 - TV(p, q)`. -/
theorem spec_accept_rate {V : ℕ} (p q : Fin V → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    ∑ x : Fin V, q x * accProb p q x = ∑ x : Fin V, min (p x) (q x) :=
  Finset.sum_congr rfl fun x _ => q_mul_accProb p q hp hq x

/-- Expected number of tokens emitted by a speculative round of `γ` drafts when each draft
position is accepted independently with probability `α` (modelling assumption: i.i.d.
acceptance, as in Leviathan et al.). First-step analysis: position 1 is rejected with
probability `1 - α` (one token, the resample) or accepted with probability `α` (one token plus
the outcome of the remaining `γ - 1` drafts); with no drafts left the target contributes one
token. -/
noncomputable def tokensPerRound (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | γ + 1 => (1 - α) * 1 + α * (1 + tokensPerRound α γ)

/-- **Expected tokens per round, derived** from the first-step recursion `tokensPerRound`:
it equals `∑_{k=0}^γ α^k`. -/
theorem spec_tokens_first_step (α : ℝ) (γ : ℕ) :
    tokensPerRound α γ = ∑ k ∈ Finset.range (γ + 1), α ^ k := by
  induction γ with
  | zero => simp [tokensPerRound]
  | succ n ih =>
    rw [tokensPerRound, ih, Finset.sum_range_succ' _ (n + 1)]
    have : ∑ k ∈ Finset.range (n + 1), α ^ (k + 1) = α * ∑ k ∈ Finset.range (n + 1), α ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]; ring

/-- Weight of an accept/reject pattern `s : Fin n → Bool` (`true` = accepted) when the `n` draft
positions are accepted independently with probability `α`. -/
def acceptWeight (α : ℝ) {n : ℕ} (s : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if s i then α else 1 - α

/-- Number of leading accepted positions of a pattern. -/
def leadAccepted : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, s => if s 0 then 1 + leadAccepted n (Fin.tail s) else 0

lemma sum_pattern_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    ∑ s : Fin (n + 1) → Bool, g s =
      ∑ b : Bool, ∑ t : Fin n → Bool, g (Fin.cons b t) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) (fun p => g (Fin.cons p.1 p.2)) g
    (fun p => rfl)).symm

lemma acceptWeight_cons (α : ℝ) {n : ℕ} (b : Bool) (t : Fin n → Bool) :
    acceptWeight α (Fin.cons b t : Fin (n + 1) → Bool) =
      (if b then α else 1 - α) * acceptWeight α t := by
  simp [acceptWeight, Fin.prod_univ_succ]

lemma leadAccepted_cons {n : ℕ} (b : Bool) (t : Fin n → Bool) :
    leadAccepted (n + 1) (Fin.cons b t : Fin (n + 1) → Bool) =
      if b then 1 + leadAccepted n t else 0 := by
  simp [leadAccepted]

/-- The pattern weights form a probability distribution on `Fin n → Bool`. -/
theorem sum_acceptWeight (α : ℝ) (n : ℕ) : ∑ s : Fin n → Bool, acceptWeight α s = 1 := by
  induction n with
  | zero => simp [acceptWeight]
  | succ n ih =>
    rw [sum_pattern_cons, Fintype.sum_bool]
    simp only [acceptWeight_cons, ↓reduceIte, Bool.false_eq_true]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih]
    ring

/-- **Expected tokens per round by direct enumeration.** With the `γ` draft positions accepted
independently with probability `α` (weights `acceptWeight`), a round emits
`leadAccepted + 1` tokens (the resample at the first rejection, or the bonus target token if all
`γ` are accepted); the expectation over all `2^γ` patterns is `∑_{k ≤ γ} α^k`. -/
theorem spec_tokens_pattern_expectation (α : ℝ) (γ : ℕ) :
    ∑ s : Fin γ → Bool, acceptWeight α s * ((leadAccepted γ s : ℝ) + 1) =
      ∑ k ∈ Finset.range (γ + 1), α ^ k := by
  induction γ with
  | zero => simp [acceptWeight, leadAccepted]
  | succ n ih =>
    rw [sum_pattern_cons, Fintype.sum_bool]
    simp only [acceptWeight_cons, leadAccepted_cons, ↓reduceIte, Bool.false_eq_true]
    have hT : ∑ t : Fin n → Bool, α * acceptWeight α t * (((1 + leadAccepted n t : ℕ) : ℝ) + 1) =
        α * ∑ t : Fin n → Bool, acceptWeight α t * ((leadAccepted n t : ℝ) + 1) +
          α * ∑ t : Fin n → Bool, acceptWeight α t := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast; ring
    have hF : ∑ t : Fin n → Bool, (1 - α) * acceptWeight α t * (((0 : ℕ) : ℝ) + 1) =
        (1 - α) * ∑ t : Fin n → Bool, acceptWeight α t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast; ring
    rw [hT, hF, ih, sum_acceptWeight, Finset.sum_range_succ' _ (n + 1)]
    have : ∑ k ∈ Finset.range (n + 1), α ^ (k + 1) = α * ∑ k ∈ Finset.range (n + 1), α ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]; ring

/-- Speedup under the cost model: a round costs `γ * c + 1` target-forward-pass units
(`γ` draft passes of relative cost `c`, one target pass); `S = E[tokens] / cost`
(modelling assumption; Leviathan et al. Theorem 3.8 up to presentation). -/
noncomputable def specSpeedup (α c : ℝ) (γ : ℕ) : ℝ := tokensPerRound α γ / ((γ : ℝ) * c + 1)

/-- The cost-model speedup equals the closed form `(1 - α^(γ+1)) / ((1 - α)(γ c + 1))`
used in `spec_speedup_crossover` and `spec_draft_gain_rule` (for `α ≠ 1`). -/
theorem spec_speedup_eq_closed_form {α c : ℝ} (hα : α ≠ 1) (hc : 0 ≤ c) (γ : ℕ) :
    specSpeedup α c γ = (1 - α ^ (γ + 1)) / ((1 - α) * ((γ : ℝ) * c + 1)) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  have hd : (γ : ℝ) * c + 1 ≠ 0 := by positivity
  unfold specSpeedup
  rw [spec_tokens_first_step, geom_closed α γ hα]
  field_simp

/-- **Acceptance-probability vs. total-variation duality.**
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

/-- **Geometric closed form for the expected tokens per round.**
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

/-- **Speedup crossover at `γ = 1` (`c < α`) for the closed-form speedup.**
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

/-- **Marginal-gain criterion for increasing the draft length.**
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
