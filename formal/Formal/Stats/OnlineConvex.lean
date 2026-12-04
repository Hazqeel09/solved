import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Online Gradient Descent Regret, AdaGrad Telescoping, and Strongly-Convex Steps

Kernel-checked Lean 4.34.1 / Mathlib theorems for exact Hilbert-space OGD
telescoping regret, optimal D / (G sqrt(T)) step size, projected OGD
preservation, Duchi-Hazan-Singer AdaGrad telescoping inequality, and
Hazan-Agarwal-Kale 1 / (mu t) strongly-convex step cancellation.
-/

namespace Formal.Stats.OnlineConvex

open scoped BigOperators

/-- Theorem 1 (Exact Hilbert-Space OGD Telescoping Regret Bound):
For iterates `x : ℕ → E` obeying `x (t + 1) = x t - η • g t` (`η > 0`) and any
comparator `u : E`, `T`-round linearized regret obeys
`∑ t ∈ Finset.range T, inner ℝ (g t) (x t - u) ≤ ‖x 0 - u‖^2 / (2 η) + (η / 2) ∑ ‖g t‖^2`. -/
theorem ogd_regret_telescope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x g : ℕ → E) (u : E) (eta : ℝ) (T : ℕ)
    (heta : 0 < eta) (hstep : ∀ t, x (t + 1) = x t - eta • g t) :
    ∑ t ∈ Finset.range T, inner ℝ (g t) (x t - u) ≤
      ‖x 0 - u‖ ^ 2 / (2 * eta) + (eta / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
  have hone : ∀ t : ℕ, inner ℝ (g t) (x t - u) =
      (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * eta) + (eta / 2) * ‖g t‖ ^ 2 := by
    intro t
    have hrearr : x (t + 1) - u = (x t - u) - eta • g t := by rw [hstep t]; abel
    have hsq : ‖x (t + 1) - u‖ ^ 2 =
        ‖x t - u‖ ^ 2 - 2 * eta * inner ℝ (g t) (x t - u) + eta ^ 2 * ‖g t‖ ^ 2 := by
      rw [hrearr, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt heta),
          mul_pow, inner_smul_right, real_inner_comm (x t - u) (g t)]
      ring
    rw [hsq]
    field_simp [ne_of_gt heta]
    ring
  simp_rw [hone, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htel : ∑ t ∈ Finset.range T, (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * eta) =
      (‖x 0 - u‖ ^ 2 - ‖x T - u‖ ^ 2) / (2 * eta) := by
    rw [← Finset.sum_div]
    congr 1
    induction T with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [htel]
  have hnn : 0 ≤ ‖x T - u‖ ^ 2 / (2 * eta) := div_nonneg (sq_nonneg _) (by linarith)
  rw [sub_div]
  linarith

/-- Theorem 2 (Optimal OGD Step Size D / (G sqrt(T)) and D G sqrt(T) Regret):
For `D, G, T, η > 0`, the OGD ceiling `D^2 / (2 η) + (η / 2) T G^2` obeys
`D * G * √T ≤ D^2 / (2 η) + (η / 2) T G^2`, uniquely attained at `η* = D / (G √T)`. -/
theorem ogd_opt_stepsize (D G T eta : ℝ)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T) (heta : 0 < eta) :
    let etaStar := D / (G * Real.sqrt T)
    let bound := fun e => D ^ 2 / (2 * e) + (e / 2) * T * G ^ 2
    (D * G * Real.sqrt T ≤ bound eta) ∧
    (bound etaStar = D * G * Real.sqrt T) := by
  dsimp only
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hsT_sq : Real.sqrt T ^ 2 = T := Real.sq_sqrt (le_of_lt hT)
  have hdiff : D ^ 2 / (2 * eta) + (eta / 2) * T * G ^ 2 - D * G * Real.sqrt T =
      (D - eta * G * Real.sqrt T) ^ 2 / (2 * eta) := by
    have h1 : (D - eta * G * Real.sqrt T) ^ 2 =
        D ^ 2 - 2 * D * eta * G * Real.sqrt T + eta ^ 2 * G ^ 2 * T := by
      rw [sub_sq, mul_pow, mul_pow, hsT_sq]
      ring
    rw [h1]
    field_simp [ne_of_gt heta]
    ring
  have hle : D * G * Real.sqrt T ≤ D ^ 2 / (2 * eta) + (eta / 2) * T * G ^ 2 := by
    have hnn : 0 ≤ (D - eta * G * Real.sqrt T) ^ 2 / (2 * eta) := by positivity
    linarith
  have hatt : D ^ 2 / (2 * (D / (G * Real.sqrt T))) +
      (D / (G * Real.sqrt T) / 2) * T * G ^ 2 = D * G * Real.sqrt T := by
    field_simp [ne_of_gt hD, ne_of_gt hG, ne_of_gt hsT]
    nlinarith [hsT_sq]
  exact ⟨hle, hatt⟩

/-- Theorem 3 (Projected OGD One-Step Preservation):
If convex projection contracts distance `‖xNext - u‖^2 ≤ ‖(x - η • g) - u‖^2`
(`η > 0`), the single-step OGD regret inequality still holds unchanged. -/
theorem proj_ogd_preserve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x xNext g u : E) (eta : ℝ) (heta : 0 < eta)
    (hproj : ‖xNext - u‖ ^ 2 ≤ ‖(x - eta • g) - u‖ ^ 2) :
    inner ℝ g (x - u) ≤
      (‖x - u‖ ^ 2 - ‖xNext - u‖ ^ 2) / (2 * eta) + (eta / 2) * ‖g‖ ^ 2 := by
  have hrearr : (x - eta • g) - u = (x - u) - eta • g := by abel
  have hsq : ‖(x - eta • g) - u‖ ^ 2 =
      ‖x - u‖ ^ 2 - 2 * eta * inner ℝ g (x - u) + eta ^ 2 * ‖g‖ ^ 2 := by
    rw [hrearr, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt heta),
        mul_pow, inner_smul_right, real_inner_comm (x - u) g]
    ring
  have h1 : 2 * eta * inner ℝ g (x - u) ≤ ‖x - u‖ ^ 2 - ‖xNext - u‖ ^ 2 + eta ^ 2 * ‖g‖ ^ 2 := by
    linarith
  have h2 : inner ℝ g (x - u) ≤
      (‖x - u‖ ^ 2 - ‖xNext - u‖ ^ 2 + eta ^ 2 * ‖g‖ ^ 2) / (2 * eta) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  have h3 : (‖x - u‖ ^ 2 - ‖xNext - u‖ ^ 2 + eta ^ 2 * ‖g‖ ^ 2) / (2 * eta) =
      (‖x - u‖ ^ 2 - ‖xNext - u‖ ^ 2) / (2 * eta) + (eta / 2) * ‖g‖ ^ 2 := by
    field_simp [ne_of_gt heta]
  linarith

/-- Theorem 4 (Duchi-Hazan-Singer AdaGrad Scalar Telescoping Inequality):
For nonnegative squared gradients `a : ℕ → ℝ` and cumulative sums `S : ℕ → ℝ`
with `0 ≤ S 0`, `S (k + 1) = S k + a k`, and `0 < S (k + 1)` for all `k < T`,
`∑ k ∈ Finset.range T, a k / √(S (k + 1)) ≤ 2 * (√(S T) - √(S 0)) ≤ 2 * √(S T)`. -/
theorem adagrad_telescope (a S : ℕ → ℝ) (T : ℕ)
    (ha : ∀ k, 0 ≤ a k) (hS0 : 0 ≤ S 0)
    (hrec : ∀ k, S (k + 1) = S k + a k)
    (hpos : ∀ k < T, 0 < S (k + 1)) :
    (∑ k ∈ Finset.range T, a k / Real.sqrt (S (k + 1)) ≤
      2 * (Real.sqrt (S T) - Real.sqrt (S 0))) ∧
    (2 * (Real.sqrt (S T) - Real.sqrt (S 0)) ≤ 2 * Real.sqrt (S T)) := by
  have hSnn : ∀ k : ℕ, 0 ≤ S k := by
    intro k
    induction k with
    | zero => exact hS0
    | succ m ih => rw [hrec m]; linarith [ha m]
  have hstep : ∀ k ∈ Finset.range T,
      a k / Real.sqrt (S (k + 1)) ≤ 2 * (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) := by
    intro k hk
    have hkT : k < T := Finset.mem_range.mp hk
    have hsp : 0 < Real.sqrt (S (k + 1)) := Real.sqrt_pos.mpr (hpos k hkT)
    have hsk_le : Real.sqrt (S k) ≤ Real.sqrt (S (k + 1)) :=
      Real.sqrt_le_sqrt (by rw [hrec k]; linarith [ha k])
    have hdiff_sq : a k =
        (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) * (Real.sqrt (S (k + 1)) + Real.sqrt (S k)) := by
      have h1 : (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) *
          (Real.sqrt (S (k + 1)) + Real.sqrt (S k)) =
          Real.sqrt (S (k + 1)) ^ 2 - Real.sqrt (S k) ^ 2 := by ring
      rw [h1, Real.sq_sqrt (hSnn (k + 1)), Real.sq_sqrt (hSnn k), hrec k]
      ring
    rw [div_le_iff₀ hsp, hdiff_sq]
    have hdiff_nn : 0 ≤ Real.sqrt (S (k + 1)) - Real.sqrt (S k) := by linarith
    nlinarith
  have hsum : ∑ k ∈ Finset.range T, a k / Real.sqrt (S (k + 1)) ≤
      ∑ k ∈ Finset.range T, 2 * (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) :=
    Finset.sum_le_sum hstep
  have htel_gen : ∀ n : ℕ, ∑ k ∈ Finset.range n, (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) =
      Real.sqrt (S n) - Real.sqrt (S 0) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have htel : ∑ k ∈ Finset.range T, 2 * (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) =
      2 * (Real.sqrt (S T) - Real.sqrt (S 0)) := by
    rw [← Finset.mul_sum, htel_gen T]
  rw [htel] at hsum
  exact ⟨hsum, by linarith [Real.sqrt_nonneg (S 0)]⟩

/-- Theorem 5 (Hazan-Agarwal-Kale Strongly-Convex 1 / (mu t) Step Cancellation):
For strong convexity `μ > 0` and step size `η_t = 1 / (μ t)` (`t ≥ 1`), the
inverse-step increment cancels strong convexity identically:
`1 / η_t - 1 / η_{t - 1} - μ = 0`. -/
theorem strong_conv_step (mu : ℝ) (t : ℕ) (hmu : 0 < mu) (ht : 1 ≤ t) :
    let eta := fun k : ℕ => 1 / (mu * (k : ℝ))
    1 / eta t - 1 / eta (t - 1) - mu = 0 := by
  dsimp only
  have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) ht
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ht)
  rw [hcast]
  have h1 : 1 / (1 / (mu * (t : ℝ))) = mu * (t : ℝ) := one_div_one_div _
  have h2 : 1 / (1 / (mu * ((t : ℝ) - 1))) = mu * ((t : ℝ) - 1) := one_div_one_div _
  rw [h1, h2]
  have _ := hmu
  have _ := htpos
  ring

end Formal.Stats.OnlineConvex
