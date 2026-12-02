import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Coherent Phasor Array Gain, ULA Dirichlet Beampattern, Spatial Nyquist, and Phase-Error Loss

Five exact array-signal-processing and phased-array beamforming theorems:
1. `coherent_m2_snr_gain`: Coherent sum of `M` signals of amplitude `A` yields signal power
   `M^2 A^2` against uncorrelated noise `M σ^2`, giving exact `M`-fold SNR gain.
2. `ula_dirichlet_pattern`: Exact uniform linear array Dirichlet telescoping identity
   `sin(ψ / 2)^2 * |F(ψ)|^2 = sin(M ψ / 2)^2` with peak `M^2` at `ψ = 0` and exact null at `ψ = 2π / M`.
3. `grating_lobe_nyquist`: Spatial Nyquist theorem: `d ≤ λ / 2` precludes all grating lobes on
   `sin θ ∈ (-1, 1)`, whereas `d > λ / 2` admits an exact alias pair with phase difference `2π`.
4. `phase_error_gain_loss`: Bounded phase errors `|φ_m| ≤ Δ ≤ π / 2` retain coherent amplitude
   `∑_m cos(φ_m) ≥ M cos Δ ≥ M (1 - Δ^2 / 2)`.
5. `cauchy_schwarz_beam_opt`: Matched-filter beamforming SNR optimality
   `(∑_m w_m a_m)^2 / (∑_m w_m^2) ≤ ∑_m a_m^2`, attained sharply at `w = a`.
-/

namespace Formal.Physics.PhasorArray

open scoped BigOperators

/-- **Theorem 1 (Coherent `M^2` Array Signal Power vs. `M` Uncorrelated Noise Power).**
For `M ≥ 1` channels with signal amplitude `A > 0` and uncorrelated noise variance `σ^2 > 0`,
coherent array SNR `(M * A)^2 / (M * σ^2)` equals `M * (A^2 / σ^2)`. -/
theorem coherent_m2_snr_gain {M : ℕ} (hM : 0 < M) {A σ2 : ℝ} (hσ : 0 < σ2) :
    ((M : ℝ) * A) ^ 2 / ((M : ℝ) * σ2) = (M : ℝ) * (A ^ 2 / σ2) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  field_simp [ne_of_gt hMpos, ne_of_gt hσ]

/-- **Theorem 2 (ULA Exact Dirichlet Beampattern Identity, Peak, and First Null).**
For `M : ℕ` uniform linear array elements and inter-element phase shift `ψ : ℝ`, define
`C(ψ) = ∑ m : Fin M, cos(m * ψ)` and `S(ψ) = ∑ m : Fin M, sin(m * ψ)`.
(a) Exact mainlobe peak: `C(0)^2 + S(0)^2 = M^2`;
(b) Exact Dirichlet identity: `sin(ψ / 2)^2 * (C(ψ)^2 + S(ψ)^2) = sin(M * ψ / 2)^2`;
(c) For `M ≥ 2`, the first null `ψ = 2 * π / M` achieves `C(ψ)^2 + S(ψ)^2 = 0`. -/
theorem ula_dirichlet_pattern (M : ℕ) (ψ : ℝ) :
    let C : ℝ → ℝ := fun t => ∑ m : Fin M, Real.cos ((m.val : ℝ) * t)
    let S : ℝ → ℝ := fun t => ∑ m : Fin M, Real.sin ((m.val : ℝ) * t)
    (C 0) ^ 2 + (S 0) ^ 2 = (M : ℝ) ^ 2 ∧
      Real.sin (ψ / 2) ^ 2 * ((C ψ) ^ 2 + (S ψ) ^ 2) = Real.sin ((M : ℝ) * ψ / 2) ^ 2 ∧
      (2 ≤ M → (C (2 * Real.pi / (M : ℝ))) ^ 2 + (S (2 * Real.pi / (M : ℝ))) ^ 2 = 0) := by
  intro C S
  have hdir : ∀ t : ℝ, Real.sin (t / 2) ^ 2 * ((C t) ^ 2 + (S t) ^ 2) =
      Real.sin ((M : ℝ) * t / 2) ^ 2 := by
    intro t
    have hcos_sum : ∀ k : ℕ,
        2 * Real.sin (t / 2) * (∑ m ∈ Finset.range k, Real.cos ((m : ℝ) * t)) =
          Real.sin (((k : ℝ) - 1 / 2) * t) + Real.sin (t / 2) := by
      intro k
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_sub]
        have hneg : -(1 / 2 : ℝ) * t = -(t / 2) := by ring
        rw [hneg, Real.sin_neg]; ring
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hprod : 2 * Real.sin (t / 2) * Real.cos ((n : ℝ) * t) =
            Real.sin (((n : ℝ) + 1 / 2) * t) - Real.sin (((n : ℝ) - 1 / 2) * t) := by
          have h1 := Real.sin_add ((n : ℝ) * t) (t / 2)
          have h2 := Real.sin_sub ((n : ℝ) * t) (t / 2)
          have ha : ((n : ℝ) + 1 / 2) * t = (n : ℝ) * t + t / 2 := by ring
          have hb : ((n : ℝ) - 1 / 2) * t = (n : ℝ) * t - t / 2 := by ring
          rw [ha, hb, h1, h2]; ring
        have hcast : (((n + 1 : ℕ) : ℝ) - 1 / 2) * t = ((n : ℝ) + 1 / 2) * t := by push_cast; ring
        rw [hcast]; linarith
    have hsin_sum : ∀ k : ℕ,
        2 * Real.sin (t / 2) * (∑ m ∈ Finset.range k, Real.sin ((m : ℝ) * t)) =
          Real.cos (t / 2) - Real.cos (((k : ℝ) - 1 / 2) * t) := by
      intro k
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_sub]
        have hneg : -(1 / 2 : ℝ) * t = -(t / 2) := by ring
        rw [hneg, Real.cos_neg]; ring
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hprod : 2 * Real.sin (t / 2) * Real.sin ((n : ℝ) * t) =
            Real.cos (((n : ℝ) - 1 / 2) * t) - Real.cos (((n : ℝ) + 1 / 2) * t) := by
          have h1 := Real.cos_sub ((n : ℝ) * t) (t / 2)
          have h2 := Real.cos_add ((n : ℝ) * t) (t / 2)
          have ha : ((n : ℝ) + 1 / 2) * t = (n : ℝ) * t + t / 2 := by ring
          have hb : ((n : ℝ) - 1 / 2) * t = (n : ℝ) * t - t / 2 := by ring
          rw [ha, hb, h1, h2]; ring
        have hcast : (((n + 1 : ℕ) : ℝ) - 1 / 2) * t = ((n : ℝ) + 1 / 2) * t := by push_cast; ring
        rw [hcast]; linarith
    have hC_eq : C t = ∑ m ∈ Finset.range M, Real.cos ((m : ℝ) * t) := by
      dsimp [C]; exact Fin.sum_univ_eq_sum_range (fun m => Real.cos ((m : ℝ) * t)) M
    have hS_eq : S t = ∑ m ∈ Finset.range M, Real.sin ((m : ℝ) * t) := by
      dsimp [S]; exact Fin.sum_univ_eq_sum_range (fun m => Real.sin ((m : ℝ) * t)) M
    have hC2 := hcos_sum M
    have hS2 := hsin_sum M
    rw [← hC_eq] at hC2
    rw [← hS_eq] at hS2
    have hsq_sum : 4 * Real.sin (t / 2) ^ 2 * ((C t) ^ 2 + (S t) ^ 2) =
        (Real.sin (((M : ℝ) - 1 / 2) * t) + Real.sin (t / 2)) ^ 2 +
          (Real.cos (t / 2) - Real.cos (((M : ℝ) - 1 / 2) * t)) ^ 2 := by
      have hlhs : 4 * Real.sin (t / 2) ^ 2 * ((C t) ^ 2 + (S t) ^ 2) =
          (2 * Real.sin (t / 2) * C t) ^ 2 + (2 * Real.sin (t / 2) * S t) ^ 2 := by ring
      rw [hlhs, hC2, hS2]
    have htrig : (Real.sin (((M : ℝ) - 1 / 2) * t) + Real.sin (t / 2)) ^ 2 +
        (Real.cos (t / 2) - Real.cos (((M : ℝ) - 1 / 2) * t)) ^ 2 =
        4 * Real.sin ((M : ℝ) * t / 2) ^ 2 := by
      set α : ℝ := ((M : ℝ) - 1 / 2) * t
      set β : ℝ := t / 2
      have h1 : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      have h2 : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
      have hcos_add := Real.cos_add α β
      have hsum_ang : α + β = (M : ℝ) * t := by dsimp [α, β]; ring
      have hdouble : Real.cos ((M : ℝ) * t) = 1 - 2 * Real.sin ((M : ℝ) * t / 2) ^ 2 := by
        have h := Real.cos_two_mul ((M : ℝ) * t / 2)
        have h2a : 2 * ((M : ℝ) * t / 2) = (M : ℝ) * t := by ring
        rw [h2a] at h
        nlinarith [Real.sin_sq_add_cos_sq ((M : ℝ) * t / 2)]
      rw [hsum_ang] at hcos_add
      nlinarith
    linarith
  refine ⟨?_, hdir ψ, ?_⟩
  · dsimp [C, S]; simp
  · intro hM2
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hpsi := hdir (2 * Real.pi / (M : ℝ))
    have hnum : (M : ℝ) * (2 * Real.pi / (M : ℝ)) / 2 = Real.pi := by
      field_simp [ne_of_gt hMpos]
    rw [hnum, Real.sin_pi, zero_pow (by norm_num)] at hpsi
    have hsin_pos : 0 < Real.sin (2 * Real.pi / (M : ℝ) / 2) := by
      have hang : 2 * Real.pi / (M : ℝ) / 2 = Real.pi / (M : ℝ) := by ring
      rw [hang]
      apply Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hMpos)
      have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
      exact div_lt_self Real.pi_pos hM_gt1
    have hsq_ne : Real.sin (2 * Real.pi / (M : ℝ) / 2) ^ 2 ≠ 0 := ne_of_gt (pow_pos hsin_pos 2)
    exact (mul_eq_zero.mp hpsi).resolve_left hsq_ne

/-- **Theorem 3 (Spatial Nyquist Grating-Lobe Wall, `d ≤ λ / 2`).**
With element spacing `d > 0` and wavelength `lam > 0`, define phase shift
`ψ(s) = (2 π d / lam) * s` for direction cosine `s = sin θ ∈ (-1, 1)`.
(a) If `d ≤ lam / 2`, then for ALL `s₁, s₂ ∈ (-1, 1)`, `|ψ(s₁) - ψ(s₂)| < 2 * π` (no grating lobes).
(b) If `lam / 2 < d`, there exist distinct `s₁, s₂ ∈ (-1, 1)` with `ψ(s₁) - ψ(s₂) = 2 * π`. -/
theorem grating_lobe_nyquist {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    let ψ : ℝ → ℝ := fun s => (2 * Real.pi * d / lam) * s
    (d ≤ lam / 2 → ∀ s₁ s₂ : ℝ, -1 < s₁ → s₁ < 1 → -1 < s₂ → s₂ < 1 →
      |ψ s₁ - ψ s₂| < 2 * Real.pi) ∧
    (lam / 2 < d → ∃ s₁ s₂ : ℝ, -1 < s₁ ∧ s₁ < 1 ∧ -1 < s₂ ∧ s₂ < 1 ∧
      s₁ ≠ s₂ ∧ ψ s₁ - ψ s₂ = 2 * Real.pi) := by
  intro ψ
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · intro hle s₁ s₂ hs1l hs1u hs2l hs2u
    have hdiff : |s₁ - s₂| < 2 := by
      rw [abs_lt]; constructor <;> linarith
    have hcoeff : 2 * Real.pi * d / lam ≤ Real.pi := by
      rw [div_le_iff₀ hlam]; nlinarith
    have hcoeff_pos : 0 < 2 * Real.pi * d / lam := by positivity
    dsimp [ψ]
    rw [← mul_sub, abs_mul, abs_of_pos hcoeff_pos]
    nlinarith
  · intro hgt
    refine ⟨lam / (2 * d), -(lam / (2 * d)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : 0 < lam / (2 * d) := by positivity
      linarith
    · rw [div_lt_one (by linarith)]; linarith
    · have : lam / (2 * d) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    · have : 0 < lam / (2 * d) := by positivity
      linarith
    · have hpos : 0 < lam / (2 * d) := by positivity
      linarith
    · dsimp [ψ]; field_simp [ne_of_gt hd, ne_of_gt hlam]; ring

/-- **Theorem 4 (Bounded Phase-Error Coherent Array Gain Floor).**
If `M` array elements have phase errors `|φ m| ≤ Δ` with `0 ≤ Δ ≤ π / 2`, then
`(M : ℝ) * (1 - Δ^2 / 2) ≤ (M : ℝ) * cos Δ ≤ ∑ m : Fin M, cos (φ m)`. -/
theorem phase_error_gain_loss {M : ℕ} (φ : Fin M → ℝ) {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔpi : Δ ≤ Real.pi / 2) (hφ : ∀ m : Fin M, |φ m| ≤ Δ) :
    (M : ℝ) * (1 - Δ ^ 2 / 2) ≤ (M : ℝ) * Real.cos Δ ∧
      (M : ℝ) * Real.cos Δ ≤ ∑ m : Fin M, Real.cos (φ m) := by
  refine ⟨?_, ?_⟩
  · have hcos_ge : 1 - Δ ^ 2 / 2 ≤ Real.cos Δ := by
      have hhalf : Real.cos Δ = 1 - 2 * Real.sin (Δ / 2) ^ 2 := by
        have h := Real.cos_two_mul (Δ / 2)
        have h2a : 2 * (Δ / 2) = Δ := by ring
        rw [h2a] at h
        nlinarith [Real.sin_sq_add_cos_sq (Δ / 2)]
      have hsin_nn : 0 ≤ Real.sin (Δ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      have hsin_le : Real.sin (Δ / 2) ≤ Δ / 2 := Real.sin_le (by linarith)
      have hsq : Real.sin (Δ / 2) ^ 2 ≤ (Δ / 2) ^ 2 := pow_le_pow_left₀ hsin_nn hsin_le 2
      linarith
    exact mul_le_mul_of_nonneg_left hcos_ge (Nat.cast_nonneg M)
  · calc (M : ℝ) * Real.cos Δ = ∑ _m : Fin M, Real.cos Δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m : Fin M, Real.cos (φ m) := by
        apply Finset.sum_le_sum
        intro m _
        have h1 : Real.cos (φ m) = Real.cos |φ m| := (Real.cos_abs (φ m)).symm
        rw [h1]
        have hanti := Real.strictAntiOn_cos.antitoneOn
        have hmem1 : |φ m| ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨abs_nonneg _, le_trans (hφ m) (by linarith [Real.pi_pos])⟩
        have hmem2 : Δ ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨hΔ0, by linarith [Real.pi_pos]⟩
        exact hanti hmem1 hmem2 (hφ m)

/-- **Theorem 5 (Matched-Filter Beamformer SNR Global Optimality).**
For any steering vector `a : Fin M → ℝ` and weight vector `w : Fin M → ℝ` with `0 < ∑ m, (w m)^2`:
`(∑ m, w m * a m)^2 / (∑ m, (w m)^2) ≤ ∑ m, (a m)^2`, with equality when `w = a` (`0 < ∑ m, (a m)^2`). -/
theorem cauchy_schwarz_beam_opt {M : ℕ} (a w : Fin M → ℝ) (hw : 0 < ∑ m : Fin M, (w m) ^ 2) :
    (∑ m : Fin M, w m * a m) ^ 2 / (∑ m : Fin M, (w m) ^ 2) ≤ ∑ m : Fin M, (a m) ^ 2 ∧
      (0 < ∑ m : Fin M, (a m) ^ 2 →
        (∑ m : Fin M, a m * a m) ^ 2 / (∑ m : Fin M, (a m) ^ 2) = ∑ m : Fin M, (a m) ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hw]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M)) w a
    linarith
  · intro ha
    have hsq : ∑ m : Fin M, a m * a m = ∑ m : Fin M, (a m) ^ 2 :=
      Finset.sum_congr rfl fun m _ => (sq (a m)).symm
    rw [hsq, sq, mul_div_cancel_right₀ _ (ne_of_gt ha)]

end Formal.Physics.PhasorArray
