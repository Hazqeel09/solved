import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Welch coherence bound, Gershgorin lower frame bound, readout interference, simplex attainment

Real finite-dimensional statements (vectors in `Fin d → ℝ`, Euclidean `dot`):
1. `welch_coherence_lb`: Welch (1974). For `n ≥ 2` unit vectors in `ℝ^d`,
   `n^2/d ≤ ∑_{i,j} ⟨v_i,v_j⟩^2`, `n(n-d)/d ≤ ∑_{i≠j} ⟨v_i,v_j⟩^2`, and if all
   `⟨v_i,v_j⟩^2 ≤ μ2` (i ≠ j) then `(n-d)/(d(n-1)) ≤ μ2`.
2. `gershgorin_frame_lower_bound`: Gershgorin-type lower frame bound (Donoho–Elad 2003 style):
   unit vectors with `|⟨v_i,v_j⟩| ≤ μ` satisfy `(1-(k-1)μ) ∑ x_i^2 ≤ ‖∑ x_i v_i‖^2`.
3. `superpos_readout_err`: `|∑_j ⟨v_j,v_{i0}⟩ - 1| ≤ (k-1)μ` (triangle inequality).
4. `regular_simplex_exists`, `regular_simplex_attains_welch`: for `d ≥ 1` an explicit
   construction of `d+1` unit vectors in `ℝ^d` with pairwise inner product `-1/d`, and the
   conclusion that Welch's bound is attained for `n = d+1` (every off-diagonal squared inner
   product equals `(n-d)/(d(n-1))`).
5. `sae_coherence_cap`: unit vectors in `ℝ^d` with pairwise `|⟨v_i,v_j⟩| ≤ μ`, `d μ^2 < 1`,
   `n ≥ 2` satisfy `n ≤ d(1-μ^2)/(1-dμ^2)` (consequence of 1).
-/

namespace Formal.Geometry.WelchSuperpos

open scoped BigOperators

/-- Euclidean inner product on `Fin d → ℝ`. -/
def dot {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ k : Fin d, x k * y k

/-- **Theorem 1 (Welch 1974 coherence lower bound in `ℝ^d`).**
For `d ≥ 1`, `n ≥ 2`, and unit vectors `v : Fin n → Fin d → ℝ` (`∀ i, dot (v i) (v i) = 1`):
(a) Frame-operator Gram-sum floor:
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

/-- **Theorem 2 (Gershgorin / mutual-coherence lower frame bound, as used by Donoho–Elad).**
For `k ≥ 1` unit vectors `v : Fin k → Fin d → ℝ` (`dot (v i) (v i) = 1`) with mutual coherence
`∀ i ≠ j, |dot (v i) (v j)| ≤ μ` (`μ ≥ 0`), EVERY coefficient vector `x : Fin k → ℝ` satisfies
`(1 - ((k : ℝ) - 1) * μ) * (∑ i, (x i)^2) ≤ ∑ c : Fin d, (∑ i : Fin k, x i * v i c)^2`. -/
theorem gershgorin_frame_lower_bound {d k : ℕ} (v : Fin k → Fin d → ℝ)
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

/-- **Theorem 3 (superposition readout interference bound).**
When `k` unit features are simultaneously active with unit amplitudes and mutual coherence
`∀ i ≠ j, |dot (v i) (v j)| ≤ μ`, reading out feature `i₀` via `∑ j, dot (v j) (v i₀)` has error `|(∑ j, dot (v j) (v i₀)) - 1| ≤ ((k : ℝ) - 1) * μ`. -/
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

/-- **Theorem 4a (explicit regular simplex in `ℝ^d`).**
For `d ≥ 1` there exist `d + 1` unit vectors `v : Fin (d+1) → Fin d → ℝ` with all pairwise inner
products equal to `-1 / d`. Construction: the centred standard basis vectors
`c • (e_i - (1/(d+1)) 𝟙)`, `c = √((d+1)/d)`, lie in the `d`-dimensional hyperplane `𝟙ᗮ` of
`ℝ^{d+1}`; an orthonormal basis of that hyperplane (Mathlib `stdOrthonormalBasis`) gives an
isometry onto `ℝ^d`, whose coordinates are the vectors `v i`. -/
theorem regular_simplex_exists {d : ℕ} (hd : 0 < d) :
    ∃ v : Fin (d + 1) → Fin d → ℝ, (∀ i, dot (v i) (v i) = 1) ∧
      ∀ i j, i ≠ j → dot (v i) (v j) = -1 / (d : ℝ) := by
  classical
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let one : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hone : one ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x 0) h
    simp [one] at this
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) := ⟨by simp⟩
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := (ℝ ∙ one)ᗮ
  have hW : Module.finrank ℝ W = d := Submodule.finrank_orthogonal_span_singleton hone
  let φ : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr
  have hone1 : inner ℝ one one = (d : ℝ) + 1 := by
    rw [PiLp.inner_apply]
    simp [one]
  have hei : ∀ i : Fin (d + 1), inner ℝ one (EuclideanSpace.single i (1 : ℝ)) = 1 := by
    intro i
    simp [one, EuclideanSpace.inner_single_right]
  let c : ℝ := Real.sqrt (((d : ℝ) + 1) / (d : ℝ))
  have hc2 : c * c = ((d : ℝ) + 1) / (d : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  let u : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun i =>
    c • (EuclideanSpace.single i (1 : ℝ) - (((d : ℝ) + 1)⁻¹) • one)
  have hu : ∀ i, u i ∈ W := by
    intro i
    rw [show W = (ℝ ∙ one)ᗮ from rfl, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hne : ((d : ℝ) + 1) ≠ 0 := by positivity
    simp only [u, inner_smul_right, inner_sub_right, hei, hone1]
    field_simp
    ring
  have hinner : ∀ i j, inner ℝ (u i) (u j) =
      c * c * ((if i = j then 1 else 0) - ((d : ℝ) + 1)⁻¹) := by
    intro i j
    have hne : ((d : ℝ) + 1) ≠ 0 := by positivity
    have hij : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        if i = j then 1 else 0 := by
      simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
    have hie : ∀ i : Fin (d + 1), inner ℝ (EuclideanSpace.single i (1 : ℝ)) one = 1 := by
      intro i
      rw [real_inner_comm]; exact hei i
    simp only [u, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hij, hie,
      hei, hone1]
    simp only [conj_trivial]
    field_simp
    ring
  have he : ∀ x y : EuclideanSpace ℝ (Fin d), inner ℝ x y = ∑ k : Fin d, x k * y k := by
    intro x y
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  refine ⟨fun i k => φ ⟨u i, hu i⟩ k, ?_, ?_⟩
  · intro i
    have h := φ.inner_map_map ⟨u i, hu i⟩ ⟨u i, hu i⟩
    have h2 : inner ℝ (u i) (u i) = 1 := by
      rw [hinner, hc2]; simp; field_simp; ring
    have : inner ℝ (φ ⟨u i, hu i⟩) (φ ⟨u i, hu i⟩) = 1 := by
      rw [h]; exact h2
    rw [he] at this
    exact this
  · intro i j hij
    have h := φ.inner_map_map ⟨u i, hu i⟩ ⟨u j, hu j⟩
    have h2 : inner ℝ (u i) (u j) = -1 / (d : ℝ) := by
      rw [hinner, hc2]; simp [hij]; field_simp
    have : inner ℝ (φ ⟨u i, hu i⟩) (φ ⟨u j, hu j⟩) = -1 / (d : ℝ) := by
      rw [h]; exact h2
    rw [he] at this
    exact this

/-- **Theorem 4b (the regular simplex attains the Welch bound).**
For `d ≥ 1` and `n = d + 1` there exist unit vectors `v : Fin n → Fin d → ℝ` whose every
off-diagonal squared inner product equals the Welch value `(n - d) / (d (n - 1)) = 1 / d^2`.
Together with `welch_coherence_lb`, the worst-case squared coherence bound is therefore attained
(and the off-diagonal Gram energy equals `n (n - d) / d`). -/
theorem regular_simplex_attains_welch {d : ℕ} (hd : 0 < d) :
    ∃ v : Fin (d + 1) → Fin d → ℝ, (∀ i, dot (v i) (v i) = 1) ∧
      (∀ i j, i ≠ j → (dot (v i) (v j)) ^ 2 =
        (((d + 1 : ℕ) : ℝ) - (d : ℝ)) / ((d : ℝ) * (((d + 1 : ℕ) : ℝ) - 1))) ∧
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (if i = j then (0 : ℝ) else (dot (v i) (v j)) ^ 2)) =
        ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) - (d : ℝ)) / (d : ℝ) := by
  obtain ⟨v, hunit, hdot⟩ := regular_simplex_exists hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hval : ∀ i j : Fin (d + 1), i ≠ j → (dot (v i) (v j)) ^ 2 =
      (((d + 1 : ℕ) : ℝ) - (d : ℝ)) / ((d : ℝ) * (((d + 1 : ℕ) : ℝ) - 1)) := by
    intro i j hij
    have e1 : ((d + 1 : ℕ) : ℝ) - (d : ℝ) = 1 := by push_cast; ring
    have e2 : ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) := by push_cast; ring
    rw [hdot i j hij, e1, e2, div_pow, neg_sq, one_pow, sq]
  refine ⟨v, hunit, hval, ?_⟩
  have hrow : ∀ i : Fin (d + 1), (∑ j : Fin (d + 1),
      (if i = j then (0 : ℝ) else (dot (v i) (v j)) ^ 2)) = (d : ℝ) * (1 / ((d : ℝ) ^ 2)) := by
    intro i
    have hpt : ∀ j : Fin (d + 1), (if i = j then (0 : ℝ) else (dot (v i) (v j)) ^ 2) =
        (if i = j then 0 else 1 / ((d : ℝ) ^ 2)) := by
      intro j
      by_cases h : i = j
      · simp [h]
      · simp only [h, ite_false]
        rw [hdot i j h]; field_simp
    simp_rw [hpt]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.filter (fun j => ¬ i = j) Finset.univ).card = d := by
      have := Finset.card_erase_of_mem (Finset.mem_univ i)
      rw [Finset.card_univ, Fintype.card_fin] at this
      simpa [Finset.filter_ne, Finset.erase_eq] using this
    rw [hcard]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **Theorem 5 (coherence capacity ceiling).**
For `d ≥ 1`, `n ≥ 2` unit vectors `v : Fin n → Fin d → ℝ` with `(dot (v i) (v j))^2 ≤ μ^2`
for all `i ≠ j` and `d * μ^2 < 1`: `(n : ℝ) ≤ d * (1 - μ^2) / (1 - d * μ^2)`.
Derived from `welch_coherence_lb` (no Welch hypothesis is assumed). -/
theorem sae_coherence_cap {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) (v : Fin n → Fin d → ℝ)
    (hunit : ∀ i : Fin n, dot (v i) (v i) = 1) {μ : ℝ}
    (hμ : ∀ i j : Fin n, i ≠ j → (dot (v i) (v j)) ^ 2 ≤ μ ^ 2)
    (hdμ : (d : ℝ) * μ ^ 2 < 1) :
    (n : ℝ) ≤ (d : ℝ) * (1 - μ ^ 2) / (1 - (d : ℝ) * μ ^ 2) := by
  have hwelch := (welch_coherence_lb hd hn v hunit hμ).2.2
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
