import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Mixture-of-Experts Load-Balancing Floors, Capacity Token-Drop Bounds, and Routing Collapse

Five exact sparse-routing and mixture-of-experts capacity theorems:
1. `moe_aux_load_balance`: Switch-Transformer auxiliary load-balancing loss
   `L_aux = E * ∑_i f_i^2` (`∑ f_i = 1`) obeys `L_aux = 1 + E * ∑_i (f_i - 1 / E)^2 ≥ 1`,
   uniquely minimized (`= 1`) at uniform routing `f_i = 1 / E` and capped by `E`.
2. `moe_capacity_drop_lb`: With `E ≥ 1` experts, capacity factor `C > 0`, and routing fractions
   `f_i` (`∑ f_i = 1`), total dropped fraction `∑ max(0, f_i - C / E)` obeys both the single-expert
   overflow floor `max(0, f_j - C / E)` and the global under-capacity floor `1 - C`.
3. `moe_sparse_flops_ratio`: Activating `k` of `E` experts (`1 ≤ k ≤ E`) reduces active per-token
   FFN FLOPs by exact factor `k / E`, yielding speedup `E / k ≥ 1` (strictly `> 1` iff `k < E`).
4. `moe_collapse_renyi_lb`: If a dominant expert `j` captures mass `p_j = p_max`, the collision
   sum `∑_i p_i^2` obeys the sharp floor `p_max^2 + (1 - p_max)^2 / (E - 1)` (for `E ≥ 2`),
   strictly upper-bounding effective expert count `N_eff = 1 / ∑ p_i^2`.
5. `topk_renorm_tv_exact`: Dropping tail mass `τ = 1 - ∑_{i ∈ S} p_i ∈ [0, 1)` and renormalizing
   active weights `p̃_i = p_i / (1 - τ)` on `S` (and `0` off `S`) incurs exact `L¹` shift `2 τ`.
-/

namespace Formal.Stats.MoERouting

open scoped BigOperators

/-- **Theorem 1 (Switch-Transformer Auxiliary Load-Balancing Exact Variance Identity).**
For `E ≥ 1` experts and routing simplex `f : Fin E → ℝ` (`0 ≤ f i`, `∑ f i = 1`):
`E * ∑ i, (f i)^2 = 1 + E * ∑ i, (f i - 1 / E)^2`,
hence `1 ≤ E * ∑ i, (f i)^2 ≤ E`. -/
theorem moe_aux_load_balance {E : ℕ} (hE : 0 < E) (f : Fin E → ℝ)
    (hf : ∀ i : Fin E, 0 ≤ f i) (hsum : ∑ i : Fin E, f i = 1) :
    let Laux : ℝ := (E : ℝ) * ∑ i : Fin E, (f i) ^ 2
    Laux = 1 + (E : ℝ) * ∑ i : Fin E, (f i - 1 / (E : ℝ)) ^ 2 ∧
      1 ≤ Laux ∧ Laux ≤ (E : ℝ) := by
  intro Laux
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  have hEne : (E : ℝ) ≠ 0 := ne_of_gt hEpos
  have hid : Laux = 1 + (E : ℝ) * ∑ i : Fin E, (f i - 1 / (E : ℝ)) ^ 2 := by
    dsimp [Laux]
    have hexp : ∑ i : Fin E, (f i - 1 / (E : ℝ)) ^ 2 =
        (∑ i : Fin E, (f i) ^ 2) - 2 * (1 / (E : ℝ)) * (∑ i : Fin E, f i) +
          ∑ _i : Fin E, (1 / (E : ℝ)) ^ 2 := by
      have hpt : ∀ i : Fin E,
          (f i - 1 / (E : ℝ)) ^ 2 = (f i) ^ 2 - 2 * (1 / (E : ℝ)) * f i + (1 / (E : ℝ)) ^ 2 := by
        intro i; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hconst : ∑ _i : Fin E, (1 / (E : ℝ)) ^ 2 = (E : ℝ) * (1 / (E : ℝ)) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hexp, hsum, hconst]
    field_simp [hEne]; ring
  have hge1 : 1 ≤ Laux := by
    rw [hid]
    have hnn : 0 ≤ ∑ i : Fin E, (f i - 1 / (E : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  have hleE : Laux ≤ (E : ℝ) := by
    dsimp [Laux]
    have hfi_le1 : ∀ i : Fin E, f i ≤ 1 := by
      intro i
      have hle := Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
      linarith
    have hsq_le : ∑ i : Fin E, (f i) ^ 2 ≤ ∑ i : Fin E, f i := by
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [hf i, hfi_le1 i]
    rw [hsum] at hsq_le
    nlinarith
  exact ⟨hid, hge1, hleE⟩

/-- **Theorem 2 (Expert Capacity-Factor Token-Drop Lower Bounds).**
With `E ≥ 1` experts, capacity factor `C > 0`, and routing fractions `f : Fin E → ℝ` (`∑ f i = 1`),
total dropped token fraction `D = ∑ i, max 0 (f i - C / E)` obeys:
(a) Single-expert overflow floor: `∀ j, max 0 (f j - C / E) ≤ D`;
(b) Global under-capacity floor: `1 - C ≤ D`. -/
theorem moe_capacity_drop_lb {E : ℕ} (hE : 0 < E) (f : Fin E → ℝ) {C : ℝ}
    (hsum : ∑ i : Fin E, f i = 1) (j : Fin E) :
    let D : ℝ := ∑ i : Fin E, max (0 : ℝ) (f i - C / (E : ℝ))
    max (0 : ℝ) (f j - C / (E : ℝ)) ≤ D ∧ 1 - C ≤ D := by
  intro D
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  have hEne : (E : ℝ) ≠ 0 := ne_of_gt hEpos
  refine ⟨?_, ?_⟩
  · dsimp [D]
    exact Finset.single_le_sum (fun i _ => le_max_left (0 : ℝ) (f i - C / (E : ℝ))) (Finset.mem_univ j)
  · dsimp [D]
    calc 1 - C = (∑ i : Fin E, f i) - (E : ℝ) * (C / (E : ℝ)) := by
          rw [hsum, mul_div_cancel₀ C hEne]
      _ = (∑ i : Fin E, f i) - ∑ _i : Fin E, (C / (E : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i : Fin E, (f i - C / (E : ℝ)) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ i : Fin E, max (0 : ℝ) (f i - C / (E : ℝ)) :=
          Finset.sum_le_sum fun i _ => le_max_right _ _

/-- **Theorem 3 (Sparse Top-`k` Active FLOPs Speedup Exact Ratio).**
Activating `k` of `E` experts (`1 ≤ k ≤ E`) yields speedup `(E : ℝ) / (k : ℝ) ≥ 1`, strictly
exceeding `1` iff `k < E`. -/
theorem moe_sparse_flops_ratio {k E : ℕ} (hk : 1 ≤ k) (hke : k ≤ E) :
    (1 : ℝ) ≤ (E : ℝ) / (k : ℝ) ∧ ((1 : ℝ) < (E : ℝ) / (k : ℝ) ↔ k < E) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨?_, ?_⟩
  · rw [one_le_div hkpos]; exact_mod_cast hke
  · rw [one_lt_div hkpos]; exact_mod_cast Iff.rfl

/-- **Theorem 4 (Routing Collapse Rényi-2 Collision Lower Floor).**
For `E ≥ 2` experts, simplex routing `p : Fin E → ℝ` (`∑ p i = 1`), and any designated expert `j`:
`p j ^ 2 + (1 - p j)^2 / (E - 1) ≤ ∑ i : Fin E, (p i)^2`,
bounding effective active expert count `N_eff = 1 / ∑ p_i^2` sharply under routing dominance. -/
theorem moe_collapse_renyi_lb {E : ℕ} (hE : 2 ≤ E) (p : Fin E → ℝ)
    (hsum : ∑ i : Fin E, p i = 1) (j : Fin E) :
    (p j) ^ 2 + (1 - p j) ^ 2 / ((E - 1 : ℕ) : ℝ) ≤ ∑ i : Fin E, (p i) ^ 2 := by
  let S : Finset (Fin E) := Finset.univ.erase j
  have hcard : S.card = E - 1 := by
    dsimp [S]; rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  have hEm1 : (0 : ℝ) < ((E - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < E - 1)
  have hS_sum : ∑ i ∈ S, p i = 1 - p j := by
    have h1 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ j)
    linarith
  have hS_sq : ∑ i : Fin E, (p i) ^ 2 = (p j) ^ 2 + ∑ i ∈ S, (p i) ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun i => (p i) ^ 2) (Finset.mem_univ j)).symm
  have hcs : (1 - p j) ^ 2 / ((E - 1 : ℕ) : ℝ) ≤ ∑ i ∈ S, (p i) ^ 2 := by
    let bar : ℝ := (1 - p j) / ((E - 1 : ℕ) : ℝ)
    have hvar : 0 ≤ ∑ i ∈ S, (p i - bar) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i ∈ S, (p i - bar) ^ 2 =
        (∑ i ∈ S, (p i) ^ 2) - 2 * bar * (∑ i ∈ S, p i) + ∑ _i ∈ S, bar ^ 2 := by
      have hpt : ∀ i : Fin E, (p i - bar) ^ 2 = (p i) ^ 2 - 2 * bar * p i + bar ^ 2 := by
        intro i; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hconst : ∑ _i ∈ S, bar ^ 2 = ((E - 1 : ℕ) : ℝ) * bar ^ 2 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hS_sum, hconst] at hexp
    have hbar_eq : -2 * bar * (1 - p j) + ((E - 1 : ℕ) : ℝ) * bar ^ 2 =
        -((1 - p j) ^ 2 / ((E - 1 : ℕ) : ℝ)) := by
      dsimp [bar]; field_simp [ne_of_gt hEm1]; ring
    linarith
  linarith

/-- **Theorem 5 (Top-`k` Tail Truncation & Renormalization Exact `L¹` Shift `2 τ`).**
For routing probabilities `p : Fin E → ℝ` (`0 ≤ p i`, `∑ p i = 1`) and active subset
`S : Finset (Fin E)` with dropped tail mass `τ = 1 - ∑ i ∈ S, p i < 1`, renormalized weights
`p̃ i = if i ∈ S then p i / (1 - τ) else 0` satisfy `∑ i, |p̃ i - p i| = 2 * τ`. -/
theorem topk_renorm_tv_exact {E : ℕ} (p : Fin E → ℝ) (S : Finset (Fin E))
    (hp : ∀ i : Fin E, 0 ≤ p i) (hsum : ∑ i : Fin E, p i = 1)
    (hSpos : 0 < ∑ i ∈ S, p i) :
    let m : ℝ := ∑ i ∈ S, p i
    let τ : ℝ := 1 - m
    let ptilde : Fin E → ℝ := fun i => if i ∈ S then p i / m else 0
    (∑ i : Fin E, |ptilde i - p i|) = 2 * τ := by
  intro m τ ptilde
  have hm_le1 : m ≤ 1 := by
    dsimp [m]
    calc ∑ i ∈ S, p i ≤ ∑ i : Fin E, p i :=
          Finset.sum_le_univ_sum_of_nonneg hp
      _ = 1 := hsum
  have hsplit : (∑ i : Fin E, |ptilde i - p i|) =
      (∑ i ∈ S, |ptilde i - p i|) + ∑ i ∈ Sᶜ, |ptilde i - p i| :=
    (Finset.sum_add_sum_compl S (fun i => |ptilde i - p i|)).symm
  have hS_part : ∑ i ∈ S, |ptilde i - p i| = 1 - m := by
    have hpt : ∀ i ∈ S, |ptilde i - p i| = p i / m - p i := by
      intro i hi
      dsimp [ptilde]; simp only [hi, ↓reduceIte]
      have hge : p i ≤ p i / m := by
        rw [le_div_iff₀ hSpos]; nlinarith [hp i]
      exact abs_of_nonneg (by linarith)
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_div]
    change m / m - m = 1 - m
    rw [div_self (ne_of_gt hSpos)]
  have hSc_part : ∑ i ∈ Sᶜ, |ptilde i - p i| = 1 - m := by
    have hpt : ∀ i ∈ Sᶜ, |ptilde i - p i| = p i := by
      intro i hi
      have hnot : i ∉ S := Finset.mem_compl.mp hi
      dsimp [ptilde]; simp only [hnot, ↓reduceIte, zero_sub, abs_neg]
      exact abs_of_nonneg (hp i)
    rw [Finset.sum_congr rfl hpt]
    have htot := Finset.sum_add_sum_compl S p
    change ∑ i ∈ Sᶜ, p i = 1 - ∑ i ∈ S, p i
    linarith
  rw [hsplit, hS_part, hSc_part]
  dsimp [τ]; ring

end Formal.Stats.MoERouting
