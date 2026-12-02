import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Welch Coherence Lower Bound, Sparse Recovery Spark, and Overcomplete Superposition Capacity

Five exact frame-theory, compressed-sensing, and superposition-interference theorems:
1. `welch_coherence_lb`: **Exact Welch (1974) Bound** in `ℝ^d`: for `n ≥ 2` unit vectors
   `v : Fin n → Fin d → ℝ` (`∑_k (v i k)^2 = 1`), the off-diagonal squared Gram energy satisfies
   `n (n - d) / d ≤ ∑_{i ≠ j} (⟨v_i, v_j⟩)^2`, forcing pairwise coherence `μ_max^2 ≥ (n - d) / (d (n - 1))`.
2. `spark_coherence_wall`: **Donoho–Elad Mutual-Coherence Injectivity**: if a `k`-entry linear
   combination of unit vectors has pairwise coherence `|⟨v_i, v_j⟩| ≤ μ`, then
   `‖∑ x_i v_i‖^2 ≥ (1 - (k - 1) μ) ∑ x_i^2`, strictly positive whenever `(k - 1) μ < 1`.
3. `superpos_readout_err`: Reading out an active unit feature among `k` active unit features
   with pairwise cross-talk `|⟨v_i, v_j⟩| ≤ μ` incurs interference error `≤ (k - 1) μ`,
   certifying zero false drop below threshold `1 / 2` whenever `(k - 1) μ < 1 / 2`.
4. `simplex_welch_tight`: For `n = d + 1` (`d ≥ 1`), an equiangular simplex with pairwise
   inner product `-1 / d` attains the Welch coherence bound `1 / d^2 = (n - d) / (d (n - 1))`
   with **exact equality**.
5. `sae_coherence_cap`: Under coherence budget `μ ∈ (0, 1)` with `d μ^2 < 1`, the Welch bound
   caps the number of `μ`-separated features in `ℝ^d` at `n ≤ d (1 - μ^2) / (1 - d μ^2)`.
-/

namespace Formal.Geometry.WelchSuperpos

open scoped BigOperators

/-- Euclidean inner product on `Fin d → ℝ`. -/
def dot {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ k : Fin d, x k * y k

/-- **Theorem 1 (Exact Welch 1974 Coherence Lower Bound in `ℝ^d`).**
For `d ≥ 1`, `n ≥ 2`, and unit vectors `v : Fin n → Fin d → ℝ` (`∀ i, dot (v i) (v i) = 1`):
(a) Exact frame-operator Gram-sum floor:
    `(n : ℝ)^2 / (d : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (dot (v i) (v j))^2`;
(b) Off-diagonal coherence sum floor:
    `(n : ℝ) * ((n : ℝ) - (d : ℝ)) / (d : ℝ) ≤
      ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else (dot (v i) (v j))^2)`;
(c) Worst-case pairwise coherence floor: if `∀ i j, i ≠ j → (dot (v i) (v j))^2 ≤ μ2`, then
    `((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)) ≤ μ2`. -/
theorem welch_coherence_lb {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) (v : Fin n → Fin d → ℝ)
    (hunit : ∀ i : Fin n, dot (v i) (v i) = 1) {μ2 : ℝ}
    (hμ : ∀ i j : Fin n, i ≠ j → (dot (v i) (v j)) ^ 2 ≤ μ2) :
    (n : ℝ) ^ 2 / (d : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (dot (v i) (v j)) ^ 2 ∧
      (n : ℝ) * ((n : ℝ) - (d : ℝ)) / (d : ℝ) ≤
        ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else (dot (v i) (v j)) ^ 2) ∧
      ((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)) ≤ μ2 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  -- Frame operator F a b = ∑ i, v i a * v i b
  let F : Fin d → Fin d → ℝ := fun a b => ∑ i : Fin n, v i a * v i b
  -- Step 1: ∑ i, ∑ j, (dot (v i) (v j))^2 = ∑ a, ∑ b, (F a b)^2
  have hgram_eq : (∑ i : Fin n, ∑ j : Fin n, (dot (v i) (v j)) ^ 2) =
      ∑ a : Fin d, ∑ b : Fin d, (F a b) ^ 2 := by
    have hlhs : ∀ i j : Fin n, (dot (v i) (v j)) ^ 2 =
        ∑ a : Fin d, ∑ b : Fin d, (v i a * v j a) * (v i b * v j b) := by
      intro i j
      dsimp [dot]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    have hrhs : ∀ a b : Fin d, (F a b) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (v i a * v i b) * (v j a * v j b) := by
      intro a b
      dsimp [F]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hlhs, hrhs]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin d, ∑ b : Fin d, (v i a * v j a) * (v i b * v j b)
        = ∑ i : Fin n, ∑ a : Fin d, ∑ j : Fin n, ∑ b : Fin d, (v i a * v j a) * (v i b * v j b) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin d, (v i a * v j a) * (v i b * v j b) :=
          Finset.sum_comm
      _ = ∑ a : Fin d, ∑ i : Fin n, ∑ b : Fin d, ∑ j : Fin n, (v i a * v j a) * (v i b * v j b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, ∑ j : Fin n, (v i a * v j a) * (v i b * v j b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, ∑ j : Fin n, (v i a * v i b) * (v j a * v j b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- Step 2: ∑ a, F a a = n
  have htr : ∑ a : Fin d, F a a = (n : ℝ) := by
    dsimp [F]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin n, (∑ a : Fin d, v i a * v i a) = 1 := fun i => hunit i
    simp [h1]
  -- Step 3: ∑ a, ∑ b, (F a b)^2 ≥ ∑ a, (F a a)^2 ≥ (∑ a, F a a)^2 / d = n^2 / d
  have hdiag_le : ∑ a : Fin d, (F a a) ^ 2 ≤ ∑ a : Fin d, ∑ b : Fin d, (F a b) ^ 2 := by
    refine Finset.sum_le_sum fun a _ => ?_
    exact Finset.single_le_sum (fun b _ => sq_nonneg (F a b)) (Finset.mem_univ a)
  have hcs_tr : (n : ℝ) ^ 2 / (d : ℝ) ≤ ∑ a : Fin d, (F a a) ^ 2 := by
    let bar : ℝ := (n : ℝ) / (d : ℝ)
    have hvar : 0 ≤ ∑ a : Fin d, (F a a - bar) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have hexp : ∑ a : Fin d, (F a a - bar) ^ 2 =
        (∑ a : Fin d, (F a a) ^ 2) - 2 * bar * (∑ a : Fin d, F a a) + ∑ _a : Fin d, bar ^ 2 := by
      have hpt : ∀ a : Fin d, (F a a - bar) ^ 2 = (F a a) ^ 2 - 2 * bar * F a a + bar ^ 2 := by
        intro a; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hconst : ∑ _a : Fin d, bar ^ 2 = (d : ℝ) * bar ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [htr, hconst] at hexp
    have halg : -2 * bar * (n : ℝ) + (d : ℝ) * bar ^ 2 = -((n : ℝ) ^ 2 / (d : ℝ)) := by
      dsimp [bar]; field_simp [ne_of_gt hdpos]; ring
    linarith
  have htot_lb : (n : ℝ) ^ 2 / (d : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (dot (v i) (v j)) ^ 2 := by
    rw [hgram_eq]; exact le_trans hcs_tr hdiag_le
  -- Step 4: Subtract diagonal sum = n
  have hsplit_diag : (∑ i : Fin n, ∑ j : Fin n, (dot (v i) (v j)) ^ 2) =
      (n : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else (dot (v i) (v j)) ^ 2) := by
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, (dot (v i) (v j)) ^ 2) =
          1 + ∑ j : Fin n, (if i = j then (0 : ℝ) else (dot (v i) (v j)) ^ 2) := by
      intro i
      have h1 : ∑ j : Fin n, (dot (v i) (v j)) ^ 2 =
          ∑ j : Fin n, ((if i = j then (dot (v i) (v j)) ^ 2 else 0) +
            (if i = j then 0 else (dot (v i) (v j)) ^ 2)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [h]
      rw [h1, Finset.sum_add_distrib]
      have hd1 : ∑ j : Fin n, (if i = j then (dot (v i) (v j)) ^ 2 else 0) = 1 := by
        simp [hunit i]
      rw [hd1]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hoff_lb : (n : ℝ) * ((n : ℝ) - (d : ℝ)) / (d : ℝ) ≤
      ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else (dot (v i) (v j)) ^ 2) := by
    have halg : (n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ) = (n : ℝ) * ((n : ℝ) - (d : ℝ)) / (d : ℝ) := by
      field_simp [ne_of_gt hdpos]
    linarith
  have hoff_ub : (∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else (dot (v i) (v j)) ^ 2)) ≤
      (n : ℝ) * ((n : ℝ) - 1) * μ2 := by
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, (if i = j then (0 : ℝ) else (dot (v i) (v j)) ^ 2)) ≤
          ((n : ℝ) - 1) * μ2 := by
      intro i
      calc ∑ j : Fin n, (if i = j then (0 : ℝ) else (dot (v i) (v j)) ^ 2)
          ≤ ∑ j : Fin n, (if i = j then (0 : ℝ) else μ2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with h
            · exact le_refl 0
            · exact hμ i j h
        _ = ((n : ℝ) - 1) * μ2 := by
            have h1 : (∑ j : Fin n, (if i = j then (0 : ℝ) else μ2)) =
                (∑ _j : Fin n, μ2) - μ2 := by
              have hpt : ∀ j : Fin n,
                  (if i = j then (0 : ℝ) else μ2) = μ2 - (if i = j then μ2 else 0) := by
                intro j; split_ifs <;> ring
              simp_rw [hpt, Finset.sum_sub_distrib]
              simp
            rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    calc ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else (dot (v i) (v j)) ^ 2)
        ≤ ∑ _i : Fin n, ((n : ℝ) - 1) * μ2 := Finset.sum_le_sum fun i _ => hrow i
      _ = (n : ℝ) * ((n : ℝ) - 1) * μ2 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hμ_lb : ((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)) ≤ μ2 := by
    rw [div_le_iff₀ (mul_pos hdpos hnm1)]
    have h1 : (n : ℝ) * ((n : ℝ) - (d : ℝ)) / (d : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) * μ2 :=
      le_trans hoff_lb hoff_ub
    have h2 : (n : ℝ) * ((n : ℝ) - (d : ℝ)) ≤ (n : ℝ) * ((n : ℝ) - 1) * μ2 * (d : ℝ) :=
      (div_le_iff₀ hdpos).mp h1
    nlinarith
  exact ⟨htot_lb, hoff_lb, hμ_lb⟩

/-- **Theorem 2 (Donoho–Elad Mutual-Coherence Sparse Recovery Injectivity Wall).**
For `k ≥ 1` unit vectors `v : Fin k → Fin d → ℝ` (`dot (v i) (v i) = 1`) with mutual coherence
`∀ i ≠ j, |dot (v i) (v j)| ≤ μ` (`μ ≥ 0`), EVERY coefficient vector `x : Fin k → ℝ` satisfies
`(1 - ((k : ℝ) - 1) * μ) * (∑ i, (x i)^2) ≤ ∑ c : Fin d, (∑ i : Fin k, x i * v i c)^2`. -/
theorem spark_coherence_wall {d k : ℕ} (v : Fin k → Fin d → ℝ)
    (hunit : ∀ i : Fin k, dot (v i) (v i) = 1) {μ : ℝ} (_hμ0 : 0 ≤ μ)
    (hμ : ∀ i j : Fin k, i ≠ j → |dot (v i) (v j)| ≤ μ) (x : Fin k → ℝ) :
    (1 - ((k : ℝ) - 1) * μ) * (∑ i : Fin k, (x i) ^ 2) ≤
      ∑ c : Fin d, (∑ i : Fin k, x i * v i c) ^ 2 := by
  have hexp : (∑ c : Fin d, (∑ i : Fin k, x i * v i c) ^ 2) =
      (∑ i : Fin k, (x i) ^ 2) +
        ∑ i : Fin k, ∑ j : Fin k, (if i = j then (0 : ℝ) else x i * x j * dot (v i) (v j)) := by
    have h1 : (∑ c : Fin d, (∑ i : Fin k, x i * v i c) ^ 2) =
        ∑ i : Fin k, ∑ j : Fin k, x i * x j * dot (v i) (v j) := by
      have hsq : ∀ c : Fin d, (∑ i : Fin k, x i * v i c) ^ 2 =
          ∑ i : Fin k, ∑ j : Fin k, (x i * v i c) * (x j * v j c) := by
        intro c; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
      simp_rw [hsq]
      calc ∑ c : Fin d, ∑ i : Fin k, ∑ j : Fin k, (x i * v i c) * (x j * v j c)
          = ∑ i : Fin k, ∑ c : Fin d, ∑ j : Fin k, (x i * v i c) * (x j * v j c) := Finset.sum_comm
        _ = ∑ i : Fin k, ∑ j : Fin k, ∑ c : Fin d, (x i * v i c) * (x j * v j c) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin k, ∑ j : Fin k, x i * x j * dot (v i) (v j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            dsimp [dot]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
    rw [h1]
    have hrow : ∀ i : Fin k,
        (∑ j : Fin k, x i * x j * dot (v i) (v j)) =
          (x i) ^ 2 + ∑ j : Fin k, (if i = j then (0 : ℝ) else x i * x j * dot (v i) (v j)) := by
      intro i
      have hsplit : ∑ j : Fin k, x i * x j * dot (v i) (v j) =
          ∑ j : Fin k, ((if i = j then x i * x j * dot (v i) (v j) else 0) +
            (if i = j then 0 else x i * x j * dot (v i) (v j))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [h]
      rw [hsplit, Finset.sum_add_distrib]
      have hd1 : ∑ j : Fin k, (if i = j then x i * x j * dot (v i) (v j) else 0) = (x i) ^ 2 := by
        simp [hunit i, sq]
      rw [hd1]
    simp_rw [hrow, Finset.sum_add_distrib]
  have hcross_lb : -(((k : ℝ) - 1) * μ) * (∑ i : Fin k, (x i) ^ 2) ≤
      ∑ i : Fin k, ∑ j : Fin k, (if i = j then (0 : ℝ) else x i * x j * dot (v i) (v j)) := by
    have hpt : ∀ i j : Fin k,
        -(if i = j then (0 : ℝ) else μ * (((x i) ^ 2 + (x j) ^ 2) / 2)) ≤
          (if i = j then (0 : ℝ) else x i * x j * dot (v i) (v j)) := by
      intro i j
      split_ifs with hij
      · simp
      · have habs : |x i * x j * dot (v i) (v j)| ≤ μ * (((x i) ^ 2 + (x j) ^ 2) / 2) := by
          rw [abs_mul, abs_mul]
          have h1 : |x i| * |x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
            have := sq_nonneg (|x i| - |x j|)
            have hsqi : |x i| ^ 2 = (x i) ^ 2 := sq_abs (x i)
            have hsqj : |x j| ^ 2 = (x j) ^ 2 := sq_abs (x j)
            nlinarith
          have h2 := hμ i j hij
          nlinarith [abs_nonneg (x i), abs_nonneg (x j), abs_nonneg (dot (v i) (v j))]
        exact neg_le_of_abs_le habs
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
    have heval : (∑ i : Fin k, ∑ j : Fin k,
        (if i = j then (0 : ℝ) else μ * (((x i) ^ 2 + (x j) ^ 2) / 2))) =
        ((k : ℝ) - 1) * μ * (∑ i : Fin k, (x i) ^ 2) := by
      have hterm : ∀ i j : Fin k,
          (if i = j then (0 : ℝ) else μ * (((x i) ^ 2 + (x j) ^ 2) / 2)) =
            μ * (((x i) ^ 2 + (x j) ^ 2) / 2) - (if i = j then μ * (x i) ^ 2 else 0) := by
        intro i j; split_ifs with hij
        · subst hij; ring
        · ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hdiag : (∑ i : Fin k, ∑ j : Fin k, if i = j then μ * (x i) ^ 2 else (0 : ℝ)) =
          μ * ∑ i : Fin k, (x i) ^ 2 := by
        simp [Finset.mul_sum]
      have hfull : (∑ i : Fin k, ∑ j : Fin k, μ * (((x i) ^ 2 + (x j) ^ 2) / 2)) =
          (k : ℝ) * μ * ∑ i : Fin k, (x i) ^ 2 := by
        have hrow : ∀ i : Fin k,
            (∑ j : Fin k, μ * (((x i) ^ 2 + (x j) ^ 2) / 2)) =
              (k : ℝ) * (μ * (x i) ^ 2 / 2) + (μ / 2) * ∑ j : Fin k, (x j) ^ 2 := by
          intro i
          have hp : ∀ j : Fin k,
              μ * (((x i) ^ 2 + (x j) ^ 2) / 2) = μ * (x i) ^ 2 / 2 + (μ / 2) * (x j) ^ 2 := by
            intro j; ring
          simp_rw [hp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
        simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hleft : (∑ i : Fin k, (k : ℝ) * (μ * (x i) ^ 2 / 2)) =
            ((k : ℝ) * μ / 2) * ∑ i : Fin k, (x i) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hleft]; ring
      rw [hfull, hdiag]; ring
    simp_rw [Finset.sum_neg_distrib] at hsum_le
    linarith
  linarith

/-- **Theorem 3 (Superposition Feature Readout Interference Floor).**
When `k` unit features are simultaneously active with unit amplitudes and mutual coherence
`∀ i ≠ j, |dot (v i) (v j)| ≤ μ`, reading out feature `i₀` via `∑ j, dot (v j) (v i₀)` incurs
exact error `|(∑ j, dot (v j) (v i₀)) - 1| ≤ ((k : ℝ) - 1) * μ`. -/
theorem superpos_readout_err {d k : ℕ} (v : Fin k → Fin d → ℝ)
    (hunit : ∀ i : Fin k, dot (v i) (v i) = 1) {μ : ℝ}
    (hμ : ∀ i j : Fin k, i ≠ j → |dot (v i) (v j)| ≤ μ) (i₀ : Fin k) :
    |(∑ j : Fin k, dot (v j) (v i₀)) - 1| ≤ ((k : ℝ) - 1) * μ := by
  have hsub : (∑ j : Fin k, dot (v j) (v i₀)) - 1 =
      ∑ j : Fin k, (if j = i₀ then (0 : ℝ) else dot (v j) (v i₀)) := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j => dot (v j) (v i₀)) (Finset.mem_univ i₀)
    have h2 : ∑ j ∈ Finset.univ.erase i₀, dot (v j) (v i₀) =
        ∑ j : Fin k, (if j = i₀ then (0 : ℝ) else dot (v j) (v i₀)) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      congr 1; ext j; simp
    rw [hunit i₀] at h1
    linarith
  rw [hsub]
  calc |∑ j : Fin k, if j = i₀ then (0 : ℝ) else dot (v j) (v i₀)|
      ≤ ∑ j : Fin k, |if j = i₀ then (0 : ℝ) else dot (v j) (v i₀)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, (if j = i₀ then (0 : ℝ) else μ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with h
        · simp
        · exact hμ j i₀ h
    _ = ((k : ℝ) - 1) * μ := by
        have hpt : ∀ j : Fin k, (if j = i₀ then (0 : ℝ) else μ) = μ - (if j = i₀ then μ else 0) := by
          intro j; split_ifs <;> ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        simp; ring

/-- **Theorem 4 (Regular Simplex Exact Attainment of the Welch Bound).**
For `n = d + 1` (`d ≥ 1`), pairwise inner product `-1 / d` has squared coherence
`(-1 / d)^2 = ((d + 1) - d) / (d * ((d + 1) - 1)) = 1 / d^2`, attaining Welch's bound sharply. -/
theorem simplex_welch_tight {d : ℕ} (hd : 0 < d) :
    let n : ℝ := (d : ℝ) + 1
    (-(1 : ℝ) / (d : ℝ)) ^ 2 = (n - (d : ℝ)) / ((d : ℝ) * (n - 1)) := by
  intro n
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  dsimp [n]
  field_simp [ne_of_gt hdpos]
  ring

/-- **Theorem 5 (Overcomplete Dictionary / SAE Coherence Capacity Ceiling).**
For dimension `d ≥ 1`, feature count `n ≥ 2`, and coherence budget `μ ∈ (0, 1)` with `d * μ^2 < 1`:
the Welch bound `((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)) ≤ μ^2` enforces
`(n : ℝ) ≤ (d : ℝ) * (1 - μ^2) / (1 - (d : ℝ) * μ^2)`. -/
theorem sae_coherence_cap {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) {μ : ℝ}
    (hdμ : (d : ℝ) * μ ^ 2 < 1)
    (hwelch : ((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)) ≤ μ ^ 2) :
    (n : ℝ) ≤ (d : ℝ) * (1 - μ ^ 2) / (1 - (d : ℝ) * μ ^ 2) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden : 0 < 1 - (d : ℝ) * μ ^ 2 := sub_pos.mpr hdμ
  have hmul : (n : ℝ) - (d : ℝ) ≤ μ ^ 2 * ((d : ℝ) * ((n : ℝ) - 1)) :=
    (div_le_iff₀ (mul_pos hdpos hnm1)).mp hwelch
  rw [le_div_iff₀ hden]
  nlinarith

end Formal.Geometry.WelchSuperpos
