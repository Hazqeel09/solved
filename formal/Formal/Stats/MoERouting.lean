import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Mixture-of-Experts Load Balancing, Capacity Token Drop, Collision Floors (elementary results)

Elementary finite-dimensional facts about an expert-routing distribution `f` on `E` experts
(`f i` = fraction of tokens routed to expert `i`; the auxiliary loss is taken with the dispatch
fraction equal to the mean router probability, a simplification of Fedus et al. 2021, eq. 4):
1. `moe_aux_load_balance`: `E ∑ f_i² = 1 + E ∑ (f_i - 1/E)² ∈ [1, E]`;
   `moe_aux_eq_one_iff_uniform`: the value `1` holds iff `f` is uniform;
   `moe_aux_max_attained`: the value `E` is attained by one-hot routing.
2. `moe_capacity_drop_lb`: drop `D = ∑ max(0, f_i - C/E) ≥ max(0, f_j - C/E)` and `D ≥ 1 - C`;
   `moe_capacity_drop_min`/`moe_capacity_drop_uniform`: `D ≥ max(0, 1 - C)`, with equality at
   uniform routing, so that value is the minimum over routings.
3. `moe_sparse_flops_ratio`: `E / k ≥ 1` for `1 ≤ k ≤ E` (arithmetic of a FLOP-ratio model).
4. `moe_collapse_renyi_lb`: `∑ p_i² ≥ p_j² + (1 - p_j)²/(E - 1)`;
   `moe_collapse_renyi_attained`: equality holds for the routing that splits `1 - p_j` evenly.
5. `topk_renorm_tv_exact`: truncating to `S` and renormalizing moves `p` by `L¹` distance `2τ`.
-/

namespace Formal.Stats.MoERouting

open scoped BigOperators

/-- **Theorem 1 (variance identity for the simplified auxiliary loss `E ∑ f_i²`).** This takes the
dispatch fraction equal to the mean router probability (`f = P`), a simplification of the Switch
Transformer loss `E ∑ f_i P_i`.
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

/-- **Theorem 3 (elementary).** In a FLOP model where an MoE layer with `E` experts of equal
cost activates `k` of them, the dense-to-active ratio is `E / k`; this is only arithmetic.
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

/-- **Equality case of the auxiliary loss.** For `f` with `∑ f = 1`, `E ∑ f_i² = 1` iff
`f i = 1 / E` for every `i`. -/
theorem moe_aux_eq_one_iff_uniform {E : ℕ} (hE : 0 < E) (f : Fin E → ℝ)
    (hf : ∀ i : Fin E, 0 ≤ f i) (hsum : ∑ i : Fin E, f i = 1) :
    (E : ℝ) * ∑ i : Fin E, (f i) ^ 2 = 1 ↔ ∀ i : Fin E, f i = 1 / (E : ℝ) := by
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  have hid : (E : ℝ) * ∑ i : Fin E, (f i) ^ 2 =
      1 + (E : ℝ) * ∑ i : Fin E, (f i - 1 / (E : ℝ)) ^ 2 :=
    (moe_aux_load_balance hE f hf hsum).1
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (f i - 1 / (E : ℝ)) ^ 2 := fun i _ => sq_nonneg _
  constructor
  · intro h
    have h0 : (E : ℝ) * ∑ i : Fin E, (f i - 1 / (E : ℝ)) ^ 2 = 0 := by linarith
    have h1 : ∑ i : Fin E, (f i - 1 / (E : ℝ)) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (ne_of_gt hEpos)
      · exact h
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h1 i (Finset.mem_univ i)
    have h2 : f i - 1 / (E : ℝ) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp this
    linarith
  · intro h
    rw [hid]
    have : ∑ i : Fin E, (f i - 1 / (E : ℝ)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [h i]; ring
    rw [this]; ring

/-- **Attainment of the upper end.** One-hot routing to expert `j` gives `E ∑ f_i² = E`. -/
theorem moe_aux_max_attained {E : ℕ} (j : Fin E) :
    (E : ℝ) * ∑ i : Fin E, (if i = j then (1 : ℝ) else 0) ^ 2 = (E : ℝ) := by
  simp

/-- **Capacity drop, global floor `max 0 (1 - C)`.** For every routing with `∑ f = 1`,
`max 0 (1 - C) ≤ ∑ max 0 (f_i - C/E)`. -/
theorem moe_capacity_drop_min {E : ℕ} (hE : 0 < E) (f : Fin E → ℝ) {C : ℝ}
    (hsum : ∑ i : Fin E, f i = 1) :
    max (0 : ℝ) (1 - C) ≤ ∑ i : Fin E, max (0 : ℝ) (f i - C / (E : ℝ)) := by
  have hnn : 0 ≤ ∑ i : Fin E, max (0 : ℝ) (f i - C / (E : ℝ)) :=
    Finset.sum_nonneg fun i _ => le_max_left _ _
  have := (moe_capacity_drop_lb (C := C) hE f hsum ⟨0, hE⟩).2
  exact max_le hnn this

/-- **Attainment of the floor.** Uniform routing `f i = 1/E` has drop exactly `max 0 (1 - C)`. -/
theorem moe_capacity_drop_uniform {E : ℕ} (hE : 0 < E) (C : ℝ) :
    ∑ _i : Fin E, max (0 : ℝ) (1 / (E : ℝ) - C / (E : ℝ)) = max (0 : ℝ) (1 - C) := by
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  have : 1 / (E : ℝ) - C / (E : ℝ) = (1 - C) / (E : ℝ) := by ring
  rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hC : C ≤ 1
  · rw [max_eq_right (div_nonneg (by linarith) hEpos.le), max_eq_right (by linarith)]
    field_simp
  · push Not at hC
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hEpos.le),
      max_eq_left (by linarith)]
    simp

/-- **Attainment of the collision floor.** For `E ≥ 2`, `j`, and `s = p_j`, the routing with
`p j = s` and `(1 - s)/(E - 1)` on every other expert sums to `1` and its collision sum equals
`s² + (1 - s)²/(E - 1)`. -/
theorem moe_collapse_renyi_attained {E : ℕ} (hE : 2 ≤ E) (j : Fin E) (s : ℝ) :
    let p : Fin E → ℝ := fun i => if i = j then s else (1 - s) / ((E - 1 : ℕ) : ℝ)
    (∑ i : Fin E, p i = 1) ∧
      ∑ i : Fin E, (p i) ^ 2 = s ^ 2 + (1 - s) ^ 2 / ((E - 1 : ℕ) : ℝ) := by
  intro p
  have hEm1 : (0 : ℝ) < ((E - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < E - 1)
  have hcard : (Finset.univ.erase j).card = E - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  have hrest : ∀ g : ℝ → ℝ, ∑ i ∈ Finset.univ.erase j, g (p i) =
      ((E - 1 : ℕ) : ℝ) * g ((1 - s) / ((E - 1 : ℕ) : ℝ)) := by
    intro g
    rw [Finset.sum_congr rfl (fun i hi => by
      have : i ≠ j := Finset.ne_of_mem_erase hi
      show g (p i) = g ((1 - s) / ((E - 1 : ℕ) : ℝ))
      simp [p, this]), Finset.sum_const, hcard, nsmul_eq_mul]
  have hpj : p j = s := by simp [p]
  constructor
  · rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ j)]
    have := hrest id
    simp only [id] at this
    rw [this, hpj]
    field_simp; ring
  · rw [← Finset.add_sum_erase Finset.univ (fun i => (p i) ^ 2) (Finset.mem_univ j)]
    have := hrest (fun x => x ^ 2)
    rw [this, hpj]
    field_simp

end Formal.Stats.MoERouting
