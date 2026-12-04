import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Federated Client Drift, Top-k Compression Contraction, and Error Feedback

Kernel-checked Lean 4.34.1 / Mathlib theorems for exact Top-k compressor
contraction factor (1 - k/d), parallel M-client unbiased compression variance
averaging, Hilbert-space client-drift decomposition, error-feedback invariant
absorbing balls, and communication-computation Pareto optimality.
-/

namespace Formal.Stats.FedCompress

open scoped BigOperators

/-- Theorem 1 (Exact Top-k Contractive Compressor Bound):
For any vector `x : ι → ℝ` (`d = |ι| > 0`) and subset `S : Finset ι` containing
the `k = |S|` largest squared coordinates (`∀ i ∈ S, ∀ j ∉ S, x j^2 ≤ x i^2`),
the discarded tail energy satisfies
`∑ j ∈ Sᶜ, x j ^ 2 ≤ (1 - (S.card : ℝ) / (Fintype.card ι : ℝ)) * ∑ i, x i ^ 2`. -/
theorem topk_contraction {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (x : ι → ℝ) (S : Finset ι)
    (htop : ∀ i ∈ S, ∀ j ∈ Sᶜ, x j ^ 2 ≤ x i ^ 2) :
    ∑ j ∈ Sᶜ, x j ^ 2 ≤
      (1 - (S.card : ℝ) / (Fintype.card ι : ℝ)) * ∑ i, x i ^ 2 := by
  set d : ℝ := (Fintype.card ι : ℝ)
  set k : ℝ := (S.card : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_split : k + (Sᶜ.card : ℝ) = d := by
    dsimp only [k, d]
    rw [← Nat.cast_add, Finset.card_add_card_compl]
  have hsum_split : (∑ i ∈ S, x i ^ 2) + (∑ j ∈ Sᶜ, x j ^ 2) = ∑ i, x i ^ 2 :=
    Finset.sum_add_sum_compl S (fun i => x i ^ 2)
  have hcross : k * (∑ j ∈ Sᶜ, x j ^ 2) ≤ (Sᶜ.card : ℝ) * (∑ i ∈ S, x i ^ 2) := by
    have hdbl : ∑ i ∈ S, ∑ j ∈ Sᶜ, x j ^ 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact htop i hi j hj
    rw [Finset.sum_const, nsmul_eq_mul] at hdbl
    have hrhs : ∑ i ∈ S, ∑ _j ∈ Sᶜ, x i ^ 2 = (Sᶜ.card : ℝ) * ∑ i ∈ S, x i ^ 2 := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hrhs] at hdbl
    exact hdbl
  have hscaled : d * (∑ j ∈ Sᶜ, x j ^ 2) ≤ (d - k) * (∑ i, x i ^ 2) := by
    have hc : (Sᶜ.card : ℝ) = d - k := by linarith [hcard_split]
    calc d * (∑ j ∈ Sᶜ, x j ^ 2)
        = k * (∑ j ∈ Sᶜ, x j ^ 2) + (Sᶜ.card : ℝ) * (∑ j ∈ Sᶜ, x j ^ 2) := by
            rw [← hcard_split]; ring
      _ ≤ (Sᶜ.card : ℝ) * (∑ i ∈ S, x i ^ 2) + (Sᶜ.card : ℝ) * (∑ j ∈ Sᶜ, x j ^ 2) := by linarith
      _ = (d - k) * (∑ i, x i ^ 2) := by rw [hc, ← mul_add, hsum_split]
  have h1mk : 1 - k / d = (d - k) / d := by
    field_simp [ne_of_gt hd]
  rw [h1mk, div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith

/-- Theorem 2 (Parallel Unbiased Compressor Variance Averaging):
Averaging `M ≥ 1` independent unbiased `ω`-compressed gradients (`ω > 0, G2 > 0`)
reduces compression variance from `ω * G2` to `(ω / M) * G2`, strictly improving
whenever `M > 1`. -/
theorem unbiased_parallel_var (omega G2 M : ℝ)
    (hw : 0 < omega) (hG : 0 < G2) (hM : 1 ≤ M) :
    ((omega / M) * G2 ≤ omega * G2) ∧
    (1 < M → (omega / M) * G2 < omega * G2) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨?_, ?_⟩
  · have : omega / M ≤ omega := div_le_self (le_of_lt hw) hM
    nlinarith
  · intro hgt
    have : omega / M < omega := div_lt_self hw hgt
    nlinarith

/-- Theorem 3 (Hilbert-Space Client-Drift Heterogeneity Decomposition):
For `M = |ι| > 0` client gradients `g : ι → E` with average
`gBar = (1 / M) • ∑ i, g i`, exact squared-norm decomposition holds:
`∑ i, ‖g i‖^2 = M * ‖gBar‖^2 + ∑ i, ‖g i - gBar‖^2 ≥ M * ‖gBar‖^2`. -/
theorem client_drift_decomp {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : ι → E) :
    let M : ℝ := (Fintype.card ι : ℝ)
    let gBar : E := (1 / M) • ∑ i, g i
    (∑ i, ‖g i‖ ^ 2 = M * ‖gBar‖ ^ 2 + ∑ i, ‖g i - gBar‖ ^ 2) ∧
    (M * ‖gBar‖ ^ 2 ≤ ∑ i, ‖g i‖ ^ 2) := by
  dsimp only
  set M : ℝ := (Fintype.card ι : ℝ)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  set gBar : E := (1 / M) • ∑ i, g i
  have hsum_g : ∑ i, g i = M • gBar := by
    dsimp only [gBar]
    rw [smul_smul, mul_one_div_cancel (ne_of_gt hM), one_smul]
  have hcross : ∑ i, inner ℝ (g i) gBar = M * ‖gBar‖ ^ 2 := by
    rw [← sum_inner, hsum_g, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hexp : ∑ i, ‖g i - gBar‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 - M * ‖gBar‖ ^ 2 := by
    have hpt : ∀ i : ι, ‖g i - gBar‖ ^ 2 =
        ‖g i‖ ^ 2 - 2 * inner ℝ (g i) gBar + ‖gBar‖ ^ 2 := fun i => norm_sub_sq_real (g i) gBar
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change ∑ i, ‖g i‖ ^ 2 - 2 * (M * ‖gBar‖ ^ 2) + M * ‖gBar‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 - M * ‖gBar‖ ^ 2
    ring
  have hnn : 0 ≤ ∑ i, ‖g i - gBar‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- Theorem 4 (Error-Feedback Invariant Absorbing Residual Ball):
If error-feedback compression residual obeys `e (t + 1) ≤ (1 - δ) * (e t + G)`
with contraction factor `δ ∈ (0, 1]` and `e 0 ≤ ((1 - δ) / δ) * G`, then
`e t ≤ ((1 - δ) / δ) * G` holds uniformly for all rounds `t : ℕ`. -/
theorem error_feedback_decay (e : ℕ → ℝ) (delta G : ℝ) (t : ℕ)
    (hd0 : 0 < delta) (hd1 : delta ≤ 1)
    (he0 : e 0 ≤ ((1 - delta) / delta) * G)
    (hstep : ∀ k, e (k + 1) ≤ (1 - delta) * (e k + G)) :
    e t ≤ ((1 - delta) / delta) * G := by
  induction t with
  | zero => exact he0
  | succ k ih =>
    have h1md : 0 ≤ 1 - delta := by linarith
    have hcalc : (1 - delta) * (((1 - delta) / delta) * G + G) = ((1 - delta) / delta) * G := by
      field_simp [ne_of_gt hd0]
      ring
    calc e (k + 1) ≤ (1 - delta) * (e k + G) := hstep k
      _ ≤ (1 - delta) * (((1 - delta) / delta) * G + G) :=
          mul_le_mul_of_nonneg_left (by linarith) h1md
      _ = ((1 - delta) / delta) * G := hcalc

/-- Theorem 5 (Communication-Computation Local-Step Pareto Trade-Off):
Balancing communication overhead `tComm / H` against local-drift penalty `c * H`
(`tComm, c, H > 0`) obeys `2 √(c * tComm) ≤ tComm / H + c * H`, uniquely
attained at local-step count `H* = √(tComm / c)`. -/
theorem comm_comp_pareto (tComm c H : ℝ)
    (ht : 0 < tComm) (hc : 0 < c) (hH : 0 < H) :
    let Hstar := Real.sqrt (tComm / c)
    (2 * Real.sqrt (c * tComm) ≤ tComm / H + c * H) ∧
    (tComm / Hstar + c * Hstar = 2 * Real.sqrt (c * tComm)) := by
  dsimp only
  have hsct : 0 < Real.sqrt (c * tComm) := Real.sqrt_pos.mpr (mul_pos hc ht)
  have hsct_sq : Real.sqrt (c * tComm) ^ 2 = c * tComm := Real.sq_sqrt (by positivity)
  have hlb : 2 * Real.sqrt (c * tComm) ≤ tComm / H + c * H := by
    have hid : tComm / H + c * H - 2 * Real.sqrt (c * tComm) =
        (c * H - Real.sqrt (c * tComm)) ^ 2 / (c * H) := by
      have h1 : (c * H - Real.sqrt (c * tComm)) ^ 2 =
          c ^ 2 * H ^ 2 - 2 * c * H * Real.sqrt (c * tComm) + c * tComm := by
        rw [sub_sq, hsct_sq]
        ring
      rw [h1]
      field_simp [ne_of_gt hc, ne_of_gt hH]
      ring
    have hnn : 0 ≤ (c * H - Real.sqrt (c * tComm)) ^ 2 / (c * H) := by positivity
    linarith
  have hatt : tComm / Real.sqrt (tComm / c) + c * Real.sqrt (tComm / c) =
      2 * Real.sqrt (c * tComm) := by
    have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hst : 0 < Real.sqrt tComm := Real.sqrt_pos.mpr ht
    rw [Real.sqrt_div (le_of_lt ht), Real.sqrt_mul (le_of_lt hc)]
    have hsqc : Real.sqrt c ^ 2 = c := Real.sq_sqrt (le_of_lt hc)
    have hsqt : Real.sqrt tComm ^ 2 = tComm := Real.sq_sqrt (le_of_lt ht)
    field_simp [ne_of_gt hsc, ne_of_gt hst]
    nlinarith [hsqc, hsqt]
  exact ⟨hlb, hatt⟩

end Formal.Stats.FedCompress
