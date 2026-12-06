import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Federated Client Drift, Top-k Compression Contraction, and Error Feedback

Lean 4 / Mathlib statements:

* the Top-k contraction inequality (`topk_contraction`, Stich-Cordonnier-Jaggi 2018);
* variance of the average of `M` uncorrelated (e.g. independent) unbiased compressed gradients
  on a finite probability space (`parallel_compression_variance`);
* the bias/variance split `∑ ‖g_i‖² = M ‖ḡ‖² + ∑ ‖g_i - ḡ‖²` (`client_drift_decomp`);
* the error-feedback residual bound derived from the EF update rule with a `δ`-contractive
  compressor (`error_feedback_residual_bound`, Stich et al. 2018, Karimireddy et al. 2019);
* AM-GM for the cost model `tComm/H + c H` (`comm_comp_amgm`).
-/

namespace Formal.Stats.FedCompress

open scoped BigOperators

/-- Top-k contraction (Stich-Cordonnier-Jaggi 2018, Lemma A.1 form):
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

/-- Variance of the average of `M = |ι|` compressed gradients on a finite probability space
`(Ω, p)`. `Y i` is the random output of client `i`'s unbiased compressor with mean `m i`. The
modelling hypotheses are: (`hvar`) each compressor has variance `≤ ω ‖m i‖²` (the `ω`-compressor
property, class U(ω+1) of Beznosikov et al. 2020), and (`hcov`) distinct clients' fluctuations are uncorrelated
(implied by independence). Then
`E ‖(1/M) ∑ Y i - (1/M) ∑ m i‖² = (1/M²) ∑ E ‖Y i - m i‖² ≤ (ω / M) G2` whenever
`‖m i‖² ≤ G2`. -/
theorem parallel_compression_variance {Ω ι E : Type*} [Fintype Ω] [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Ω → ℝ) (Y : ι → Ω → E) (m : ι → E) (omega G2 : ℝ) (hw : 0 ≤ omega)
    (hvar : ∀ i, ∑ w, p w * ‖Y i w - m i‖ ^ 2 ≤ omega * ‖m i‖ ^ 2)
    (hG : ∀ i, ‖m i‖ ^ 2 ≤ G2)
    (hcov : ∀ i j, i ≠ j → ∑ w, p w * inner ℝ (Y i w - m i) (Y j w - m j) = 0) :
    let M : ℝ := (Fintype.card ι : ℝ)
    (∑ w, p w * ‖(1 / M) • ∑ i, Y i w - (1 / M) • ∑ i, m i‖ ^ 2 =
        (1 / M ^ 2) * ∑ i, ∑ w, p w * ‖Y i w - m i‖ ^ 2) ∧
    (∑ w, p w * ‖(1 / M) • ∑ i, Y i w - (1 / M) • ∑ i, m i‖ ^ 2 ≤ (omega / M) * G2) := by
  intro M
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ w, ‖(1 / M) • ∑ i, Y i w - (1 / M) • ∑ i, m i‖ ^ 2 =
      (1 / M ^ 2) * ∑ i, ∑ j, inner ℝ (Y i w - m i) (Y j w - m j) := by
    intro w
    have h1 : (1 / M) • ∑ i, Y i w - (1 / M) • ∑ i, m i = (1 / M) • ∑ i, (Y i w - m i) := by
      rw [Finset.sum_sub_distrib, smul_sub]
    rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      sum_inner]
    simp_rw [inner_sum]
    ring
  have hsum : ∑ w, p w * ‖(1 / M) • ∑ i, Y i w - (1 / M) • ∑ i, m i‖ ^ 2 =
      (1 / M ^ 2) * ∑ i, ∑ w, p w * ‖Y i w - m i‖ ^ 2 := by
    simp_rw [hpt]
    have h2 : ∀ w, p w * ((1 / M ^ 2) * ∑ i, ∑ j, inner ℝ (Y i w - m i) (Y j w - m j)) =
        (1 / M ^ 2) * ∑ i, ∑ j, p w * inner ℝ (Y i w - m i) (Y j w - m j) := by
      intro w
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp_rw [h2]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [real_inner_self_eq_norm_sq]
    · intro j _ hji
      exact hcov i j (Ne.symm hji)
    · intro h; exact absurd (Finset.mem_univ i) h
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have hM2 : 0 < M ^ 2 := by positivity
  have hle : ∑ i, ∑ w, p w * ‖Y i w - m i‖ ^ 2 ≤ ∑ _i : ι, omega * G2 :=
    Finset.sum_le_sum fun i _ =>
      (hvar i).trans (mul_le_mul_of_nonneg_left (hG i) hw)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  have hMM : (Fintype.card ι : ℝ) = M := rfl
  rw [hMM] at hle
  calc 1 / M ^ 2 * ∑ i, ∑ w, p w * ‖Y i w - m i‖ ^ 2
      ≤ 1 / M ^ 2 * (M * (omega * G2)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = omega / M * G2 := by field_simp

/-- Client-drift (bias/variance) decomposition in a real inner product space:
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

/-- Error-feedback residual bound derived from the update rule (Stich-Cordonnier-Jaggi 2018;
Karimireddy et al. 2019). Modelling hypotheses: the compressor `C` is `δ`-contractive,
`‖v - C v‖² ≤ (1 - δ) ‖v‖²` for all `v` (`0 < δ ≤ 1`; Top-k has `δ = k/d` by `topk_contraction`),
and the residual follows the EF rule `e (t+1) = (e t + g t) - C (e t + g t)` with `‖g t‖ ≤ G`.
Then, with `ρ = √(1 - δ)`, `‖e 0‖ ≤ ρ G / (1 - ρ)` implies `‖e t‖ ≤ ρ G / (1 - ρ)` for all `t`.
(In particular `e 0 = 0` is allowed.) -/
theorem error_feedback_residual_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : E → E) (e g : ℕ → E) (delta G : ℝ)
    (hd0 : 0 < delta) (hd1 : delta ≤ 1)
    (hC : ∀ v, ‖v - C v‖ ^ 2 ≤ (1 - delta) * ‖v‖ ^ 2)
    (hupd : ∀ t, e (t + 1) = (e t + g t) - C (e t + g t))
    (hg : ∀ t, ‖g t‖ ≤ G)
    (he0 : ‖e 0‖ ≤ Real.sqrt (1 - delta) * G / (1 - Real.sqrt (1 - delta)))
    (t : ℕ) :
    ‖e t‖ ≤ Real.sqrt (1 - delta) * G / (1 - Real.sqrt (1 - delta)) := by
  set ρ : ℝ := Real.sqrt (1 - delta) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.sqrt_lt' one_pos]; linarith
  have hρsq : ρ ^ 2 = 1 - delta := Real.sq_sqrt (by linarith)
  have hcontr : ∀ v, ‖v - C v‖ ≤ ρ * ‖v‖ := by
    intro v
    have h := hC v
    rw [← hρsq, ← mul_pow] at h
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h
  have h1ρ : 0 < 1 - ρ := by linarith
  induction t with
  | zero => exact he0
  | succ k ih =>
    rw [hupd k]
    calc ‖(e k + g k) - C (e k + g k)‖ ≤ ρ * ‖e k + g k‖ := hcontr _
      _ ≤ ρ * (‖e k‖ + ‖g k‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hρ0
      _ ≤ ρ * (ρ * G / (1 - ρ) + G) :=
          mul_le_mul_of_nonneg_left (by linarith [hg k]) hρ0
      _ = ρ * G / (1 - ρ) := by field_simp; ring

/-- AM-GM for the assumed cost model `tComm / H + c * H` (communication overhead per local step
plus a linear drift penalty; the model itself is a hypothesis, not derived): for
`tComm, c, H > 0`, `2 √(c * tComm) ≤ tComm / H + c * H`, with equality exactly at
`H* = √(tComm / c)`. -/
theorem comm_comp_amgm (tComm c H : ℝ)
    (ht : 0 < tComm) (hc : 0 < c) (hH : 0 < H) :
    let Hstar := Real.sqrt (tComm / c)
    (2 * Real.sqrt (c * tComm) ≤ tComm / H + c * H) ∧
    (tComm / Hstar + c * Hstar = 2 * Real.sqrt (c * tComm)) ∧
    (tComm / H + c * H = 2 * Real.sqrt (c * tComm) → H = Hstar) := by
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
  refine ⟨hlb, hatt, ?_⟩
  intro heq
  have hid : tComm / H + c * H - 2 * Real.sqrt (c * tComm) =
      (c * H - Real.sqrt (c * tComm)) ^ 2 / (c * H) := by
    have h1 : (c * H - Real.sqrt (c * tComm)) ^ 2 =
        c ^ 2 * H ^ 2 - 2 * c * H * Real.sqrt (c * tComm) + c * tComm := by
      rw [sub_sq, hsct_sq]
      ring
    rw [h1]
    field_simp [ne_of_gt hc, ne_of_gt hH]
    ring
  have h0 : (c * H - Real.sqrt (c * tComm)) ^ 2 / (c * H) = 0 := by linarith
  have h1 : (c * H - Real.sqrt (c * tComm)) ^ 2 = 0 := by
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h (by positivity)
  have h2 : c * H = Real.sqrt (c * tComm) := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp h1]
  have h3 : H ^ 2 = tComm / c := by
    have : (c * H) ^ 2 = c * tComm := by rw [h2, hsct_sq]
    field_simp
    nlinarith [this]
  rw [← h3, Real.sqrt_sq (le_of_lt hH)]

end Formal.Stats.FedCompress
