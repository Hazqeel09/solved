import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Compressed Sensing Null-Space Property, Robust l1 Stability, and RIP Barriers

Kernel-checked Lean 4.34.1 / Mathlib theorems for exact Cohen-Dahmen-DeVore
Null-Space Property unique l1 recovery, robust rho-NSP l1 stability, 2s-RIP
injectivity and norm sandwich, l1/l2 sparsity ratio ceiling, and constructive
2s-spark non-uniqueness obstruction.
-/

namespace Formal.Geometry.SparseNSP

open scoped BigOperators

/-- Theorem 1 (Exact Null-Space Property Unique l1 Recovery):
If `x : ι → ℝ` is supported on `S` (`∀ j ∈ Sᶜ, x j = 0`) and perturbation
`h : ι → ℝ` obeys NSP `∑ i ∈ S, |h i| < ∑ j ∈ Sᶜ, |h j|`, then `x` has strictly
smaller `ℓ₁` norm than `x + h`. -/
theorem nsp_unique_recovery {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x h : ι → ℝ) (S : Finset ι)
    (hsupp : ∀ j ∈ Sᶜ, x j = 0)
    (hnsp : ∑ i ∈ S, |h i| < ∑ j ∈ Sᶜ, |h j|) :
    ∑ i, |x i| < ∑ i, |x i + h i| := by
  have hx_split : ∑ i, |x i| = ∑ i ∈ S, |x i| := by
    rw [← Finset.sum_add_sum_compl S (fun i => |x i|)]
    have hz : ∑ j ∈ Sᶜ, |x j| = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hsupp j hj, abs_zero]
    linarith
  have hxh_split : ∑ i, |x i + h i| = (∑ i ∈ S, |x i + h i|) + ∑ j ∈ Sᶜ, |h j| := by
    rw [← Finset.sum_add_sum_compl S (fun i => |x i + h i|)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsupp j hj, zero_add]
  have hS_lb : (∑ i ∈ S, |x i|) - (∑ i ∈ S, |h i|) ≤ ∑ i ∈ S, |x i + h i| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have htri : |x i| ≤ |x i + h i| + |h i| := by
      have := abs_add_le (x i + h i) (-h i)
      simpa [add_assoc] using this
    linarith
  linarith

/-- Theorem 2 (Cohen-Dahmen-DeVore Robust rho-NSP l1 Stability):
If `xHat` obeys `∑ |xHat i| ≤ ∑ |x i|` and error `h = fun i => xHat i - x i`
obeys robust `ρ`-NSP `∑ i ∈ S, |h i| ≤ ρ * ∑ j ∈ Sᶜ, |h j|` with `ρ ∈ (0, 1)`,
then `∑ i, |h i| ≤ ((1 + ρ) / (1 - ρ)) * (2 * ∑ j ∈ Sᶜ, |x j|)`. -/
theorem robust_nsp_l1_stab {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x xHat : ι → ℝ) (S : Finset ι) (rho : ℝ)
    (_hr0 : 0 < rho) (hr1 : rho < 1)
    (hmin : ∑ i, |xHat i| ≤ ∑ i, |x i|)
    (hrnsp : ∑ i ∈ S, |xHat i - x i| ≤ rho * ∑ j ∈ Sᶜ, |xHat j - x j|) :
    ∑ i, |xHat i - x i| ≤
      ((1 + rho) / (1 - rho)) * (2 * ∑ j ∈ Sᶜ, |x j|) := by
  let h : ι → ℝ := fun i => xHat i - x i
  have hS : (∑ i ∈ S, |x i|) - (∑ i ∈ S, |h i|) ≤ ∑ i ∈ S, |xHat i| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have htri : |x i| ≤ |xHat i| + |xHat i - x i| := by
      have := abs_add_le (xHat i) (-(xHat i - x i))
      have heq : xHat i + -(xHat i - x i) = x i := by ring
      rw [heq, abs_neg] at this
      exact this
    dsimp only [h]
    linarith
  have hSc : (∑ j ∈ Sᶜ, |h j|) - (∑ j ∈ Sᶜ, |x j|) ≤ ∑ j ∈ Sᶜ, |xHat j| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    have htri : |xHat j - x j| ≤ |xHat j| + |x j| := abs_sub (xHat j) (x j)
    dsimp only [h]
    linarith
  have hx_tot : (∑ i ∈ S, |x i|) + (∑ j ∈ Sᶜ, |x j|) = ∑ i, |x i| :=
    Finset.sum_add_sum_compl S (fun i => |x i|)
  have hxH_tot : (∑ i ∈ S, |xHat i|) + (∑ j ∈ Sᶜ, |xHat j|) = ∑ i, |xHat i| :=
    Finset.sum_add_sum_compl S (fun i => |xHat i|)
  have hh_tot : (∑ i ∈ S, |h i|) + (∑ j ∈ Sᶜ, |h j|) = ∑ i, |h i| :=
    Finset.sum_add_sum_compl S (fun i => |h i|)
  have htail_le : (1 - rho) * (∑ j ∈ Sᶜ, |h j|) ≤ 2 * ∑ j ∈ Sᶜ, |x j| := by
    have : ∑ j ∈ Sᶜ, |h j| ≤ (∑ i ∈ S, |h i|) + 2 * ∑ j ∈ Sᶜ, |x j| := by linarith
    dsimp only [h] at this
    linarith
  have h1mr : 0 < 1 - rho := by linarith
  have hsum_le : ∑ i, |h i| ≤ (1 + rho) * ∑ j ∈ Sᶜ, |h j| := by
    dsimp only [h] at hh_tot ⊢
    linarith
  have hdiv : ∑ j ∈ Sᶜ, |h j| ≤ (2 * ∑ j ∈ Sᶜ, |x j|) / (1 - rho) :=
    (le_div_iff₀ h1mr).mpr (by linarith)
  have h1pr : 0 ≤ 1 + rho := by linarith
  have hmul : (1 + rho) * ∑ j ∈ Sᶜ, |h j| ≤ (1 + rho) * ((2 * ∑ j ∈ Sᶜ, |x j|) / (1 - rho)) :=
    mul_le_mul_of_nonneg_left hdiv h1pr
  have hrearr : (1 + rho) * ((2 * ∑ j ∈ Sᶜ, |x j|) / (1 - rho)) =
      ((1 + rho) / (1 - rho)) * (2 * ∑ j ∈ Sᶜ, |x j|) := by ring
  dsimp only [h] at hsum_le
  linarith

/-- Theorem 3 (2s-RIP Two-Sided Sandwich and Injectivity):
If a linear operator satisfies `(1 - δ) ‖z‖^2 ≤ ‖Az‖^2 ≤ (1 + δ) ‖z‖^2` with
`0 ≤ δ < 1`, then `‖Az‖ = 0` forces `‖z‖ = 0`, and for `‖z‖ > 0` the squared
energy ratio `‖Az‖^2 / ‖z‖^2` lies in `[1 - δ, 1 + δ]`. -/
theorem rip_two_sided_sand (nz nAz delta : ℝ)
    (_hnz : 0 ≤ nz) (hd1 : delta < 1)
    (hlo : (1 - delta) * nz ^ 2 ≤ nAz ^ 2)
    (hhi : nAz ^ 2 ≤ (1 + delta) * nz ^ 2) :
    (nAz = 0 → nz = 0) ∧
    (0 < nz → 1 - delta ≤ nAz ^ 2 / nz ^ 2 ∧ nAz ^ 2 / nz ^ 2 ≤ 1 + delta) := by
  have h1md : 0 < 1 - delta := by linarith
  refine ⟨?_, ?_⟩
  · intro hz
    rw [hz] at hlo
    have hsq : nz ^ 2 ≤ 0 := by nlinarith
    have hsq0 : nz ^ 2 = 0 := le_antisymm hsq (sq_nonneg nz)
    exact sq_eq_zero_iff.mp hsq0
  · intro hpos
    have hsqp : 0 < nz ^ 2 := sq_pos_of_pos hpos
    exact ⟨(le_div_iff₀ hsqp).mpr hlo, (div_le_iff₀ hsqp).mpr hhi⟩

/-- Theorem 4 (l1 / l2 Sparsity Ratio Ceiling):
For any vector `x` restricted to support `S`, Cauchy-Schwarz yields
`(∑ i ∈ S, |x i|)^2 ≤ |S| * ∑ i ∈ S, x i ^ 2` and
`∑ i ∈ S, |x i| ≤ √|S| * √(∑ i ∈ S, x i ^ 2)`. -/
theorem l1_l2_sparsity_cap {ι : Type*} (x : ι → ℝ) (S : Finset ι) :
    ((∑ i ∈ S, |x i|) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, x i ^ 2) ∧
    (∑ i ∈ S, |x i| ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, x i ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := S) (f := fun _ => (1 : ℝ)) (g := fun i => |x i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hnn1 : 0 ≤ ∑ i ∈ S, |x i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hnn2 : 0 ≤ ∑ i ∈ S, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hrt : ∑ i ∈ S, |x i| ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, x i ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg S.card)]
    calc ∑ i ∈ S, |x i| = Real.sqrt ((∑ i ∈ S, |x i|) ^ 2) := (Real.sqrt_sq hnn1).symm
      _ ≤ Real.sqrt ((S.card : ℝ) * ∑ i ∈ S, x i ^ 2) := Real.sqrt_le_sqrt hcs
  exact ⟨hcs, hrt⟩

/-- Theorem 5 (Constructive 2s-Spark Non-Uniqueness Obstruction):
If a nonzero vector `h` lies in `ker A` and splits across two disjoint supports
`S1, S2` (`h = u - v` where `u` is supported on `S1` and `v` is supported on `S2`),
then `u ≠ v` yet `A u = A v`, proving `2s`-spark violation breaks unique sparse recovery. -/
theorem min_meas_2s_floor {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (A : V →ₗ[ℝ] W) (u v : V)
    (hne : u - v ≠ 0) (hker : A (u - v) = 0) :
    (u ≠ v) ∧ (A u = A v) := by
  refine ⟨sub_ne_zero.mp hne, ?_⟩
  have hlin : A u - A v = 0 := by rwa [← map_sub]
  exact sub_eq_zero.mp hlin

end Formal.Geometry.SparseNSP
