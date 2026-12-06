import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Optical bloom radius, matched-filter gating, and strobe gain

1. `matched_filter_snr_le`, `matched_filter_attained`, `gated_snr_optimal`, `strobe_vs_cw_optimum`:
   weighted Cauchy–Schwarz bound on the SNR of any linear detector over finitely many bins, the
   attaining (matched) weights, the 0/1 gate as the optimal detector for a gated signal, and the
   exact `1/d` ratio of best squared SNRs between a pulsed and a uniformly spread source of equal
   energy.  Noise variance is taken to be the background variance (modelling assumption).
2. Elementary algebra, kept as such: `gaussian_bloom_rad`, `strobe_snr_boost`,
   `darkfield_contrast`, `motion_blur_ceil`.
-/

namespace Formal.Physics.OpticalStrobe

/-- Theorem 1 (Gaussian PSF Halo Bloom Radius):
For Gaussian PSF `I(r) = Ip * exp(-r^2 / (2 σ^2))` with `0 < Ith < Ip`,
`σ > 0`, and `r ≥ 0`, intensity falls below threshold `I(r) ≤ Ith` if and only
if `r ≥ σ * √(2 ln(Ip / Ith))`. -/
theorem gaussian_bloom_rad (Ip Ith sigma r : ℝ)
    (hIth : 0 < Ith) (hlt : Ith < Ip) (hsig : 0 < sigma) (hr : 0 ≤ r) :
    Ip * Real.exp (-(r ^ 2 / (2 * sigma ^ 2))) ≤ Ith ↔
      sigma * Real.sqrt (2 * Real.log (Ip / Ith)) ≤ r := by
  have hIp : 0 < Ip := lt_trans hIth hlt
  have hlog_pos : 0 < Real.log (Ip / Ith) := Real.log_pos ((one_lt_div hIth).mpr hlt)
  have h2sig2 : 0 < 2 * sigma ^ 2 := by positivity
  have hstep1 : Ip * Real.exp (-(r ^ 2 / (2 * sigma ^ 2))) ≤ Ith ↔
      Real.exp (-(r ^ 2 / (2 * sigma ^ 2))) ≤ Ith / Ip := by
    rw [le_div_iff₀ hIp, mul_comm]
  have hstep2 : Real.exp (-(r ^ 2 / (2 * sigma ^ 2))) ≤ Ith / Ip ↔
      -(r ^ 2 / (2 * sigma ^ 2)) ≤ Real.log (Ith / Ip) := by
    have hdiv : 0 < Ith / Ip := div_pos hIth hIp
    constructor
    · intro h
      have := Real.log_le_log (Real.exp_pos _) h
      simpa [Real.log_exp] using this
    · intro h
      have := Real.exp_le_exp.mpr h
      simpa [Real.exp_log hdiv] using this
  have hlog_neg : Real.log (Ith / Ip) = -Real.log (Ip / Ith) := by
    rw [Real.log_div (ne_of_gt hIth) (ne_of_gt hIp),
        Real.log_div (ne_of_gt hIp) (ne_of_gt hIth)]
    ring
  rw [hstep1, hstep2, hlog_neg]
  have hstep3 : -(r ^ 2 / (2 * sigma ^ 2)) ≤ -Real.log (Ip / Ith) ↔
      2 * sigma ^ 2 * Real.log (Ip / Ith) ≤ r ^ 2 := by
    rw [neg_le_neg_iff, le_div_iff₀ h2sig2]
    constructor <;> intro h <;> linarith
  rw [hstep3]
  have hsq : (sigma * Real.sqrt (2 * Real.log (Ip / Ith))) ^ 2 =
      2 * sigma ^ 2 * Real.log (Ip / Ith) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [← hsq]
  have hnn : 0 ≤ sigma * Real.sqrt (2 * Real.log (Ip / Ith)) := by positivity
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Theorem 3 (Average-Power-Constrained Strobe Ambient-Noise SNR Boost):
Under fixed average illumination energy `E = Pavg * T > 0` compressed into duty
cycle `d ∈ (0, 1)` against continuous background rate `B > 0`, strobed SNR
`E / √(B * d * T)` equals `(1 / √d) * (E / √(B * T))`, strictly exceeding CW SNR. -/
theorem strobe_snr_boost (Pavg T B d : ℝ)
    (hP : 0 < Pavg) (hT : 0 < T) (hB : 0 < B) (hd0 : 0 < d) (hd1 : d < 1) :
    let snrCW := (Pavg * T) / Real.sqrt (B * T)
    let snrStrobe := (Pavg * T) / Real.sqrt (B * d * T)
    (snrStrobe = snrCW / Real.sqrt d) ∧
    (snrCW < snrStrobe) := by
  dsimp only
  have hBT : 0 < B * T := mul_pos hB hT
  have hsqrt_split : Real.sqrt (B * d * T) = Real.sqrt (B * T) * Real.sqrt d := by
    rw [show B * d * T = (B * T) * d by ring, Real.sqrt_mul (le_of_lt hBT)]
  have heq : (Pavg * T) / Real.sqrt (B * d * T) =
      ((Pavg * T) / Real.sqrt (B * T)) / Real.sqrt d := by
    rw [hsqrt_split, div_div]
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsd_lt1 : Real.sqrt d < 1 := by
    calc Real.sqrt d < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hd0) hd1
      _ = 1 := Real.sqrt_one
  have hcw_pos : 0 < (Pavg * T) / Real.sqrt (B * T) :=
    div_pos (mul_pos hP hT) (Real.sqrt_pos.mpr hBT)
  have hgt : (Pavg * T) / Real.sqrt (B * T) < ((Pavg * T) / Real.sqrt (B * T)) / Real.sqrt d := by
    rw [lt_div_iff₀ hsd_pos]
    nlinarith
  exact ⟨heq, heq ▸ hgt⟩

/-- Theorem 4 (Darkfield Scatter Contrast Dominance):
Reducing background radiance from `B2` to `B1` (`0 < B1 < B2`) at positive
signal `S > 0` strictly increases both Weber contrast `S / B` and Michelson
contrast `S / (S + 2 B)`. -/
theorem darkfield_contrast (S B1 B2 : ℝ)
    (hS : 0 < S) (hB1 : 0 < B1) (h12 : B1 < B2) :
    (S / B2 < S / B1) ∧
    (S / (S + 2 * B2) < S / (S + 2 * B1)) := by
  exact ⟨div_lt_div_of_pos_left hS hB1 h12,
         div_lt_div_of_pos_left hS (by linarith) (by linarith)⟩

/-- Theorem 5 (Motion-Blur Exposure Ceiling):
For image-plane speed `v > 0` and blur budget `pb > 0`, streak length stays
within budget (`v * texp ≤ pb`) iff `texp ≤ pb / v`, and doubling speed `v`
halves the maximum allowable exposure. -/
theorem motion_blur_ceil (v pb texp : ℝ)
    (hv : 0 < v) (_hpb : 0 < pb) :
    (v * texp ≤ pb ↔ texp ≤ pb / v) ∧
    (pb / (2 * v) = (pb / v) / 2) := by
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hv, mul_comm]
  · field_simp [ne_of_gt hv]

/-! ### Optimal linear gated integration (matched filter) and the strobe gain -/

/-- **Weighted Cauchy–Schwarz / matched-filter bound.**
For a linear detector with weights `w i` over finitely many bins with signal means `s i` and
positive noise variances `v i`, the squared output SNR `(∑ w s)² / ∑ w² v` is at most
`∑ s² / v`. (North's 1943 RCA report, reprinted Proc. IEEE 1963; here as finite Cauchy–Schwarz.) -/
theorem matched_filter_snr_le {ι : Type*} [Fintype ι] (s w v : ι → ℝ) (hv : ∀ i, 0 < v i) :
    (∑ i, w i * s i) ^ 2 ≤ (∑ i, w i ^ 2 * v i) * (∑ i, s i ^ 2 / v i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => w i * Real.sqrt (v i))
    (fun i => s i / Real.sqrt (v i))
  have e1 : ∀ i, w i * Real.sqrt (v i) * (s i / Real.sqrt (v i)) = w i * s i := fun i => by
    have := (Real.sqrt_pos.mpr (hv i)).ne'
    field_simp
  have e2 : ∀ i, (w i * Real.sqrt (v i)) ^ 2 = w i ^ 2 * v i := fun i => by
    rw [mul_pow, Real.sq_sqrt (hv i).le]
  have e3 : ∀ i, (s i / Real.sqrt (v i)) ^ 2 = s i ^ 2 / v i := fun i => by
    rw [div_pow, Real.sq_sqrt (hv i).le]
  simpa only [e1, e2, e3] using h

/-- The matched weights `w = s / v` attain the bound of `matched_filter_snr_le`. -/
theorem matched_filter_attained {ι : Type*} [Fintype ι] (s v : ι → ℝ) (hv : ∀ i, 0 < v i) :
    (∑ i, (s i / v i) * s i) ^ 2 =
      (∑ i, (s i / v i) ^ 2 * v i) * (∑ i, s i ^ 2 / v i) := by
  have e1 : ∀ i, (s i / v i) * s i = s i ^ 2 / v i := fun i => by ring
  have e2 : ∀ i, (s i / v i) ^ 2 * v i = s i ^ 2 / v i := fun i => by
    have := (hv i).ne'; field_simp
  simp only [e1, e2]; ring

/-- **Gated integration is the optimal linear detector for a strobed signal.**
Signal mean `a > 0` on a nonempty gate `G` of bins and `0` elsewhere, background noise variance
`b > 0` per bin (signal shot noise neglected: modelling assumption). Every linear detector `w`
has `(∑ w s)² ≤ (|G| a² / b) · ∑ w² b`, and the 0/1 gate indicator attains equality. -/
theorem gated_snr_optimal {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Finset ι) (a b : ℝ)
    (hb : 0 < b) (w : ι → ℝ) :
    (∑ i, w i * (if i ∈ G then a else 0)) ^ 2 ≤
        ((G.card : ℝ) * a ^ 2 / b) * (∑ i, w i ^ 2 * b) ∧
    (∑ i, (if i ∈ G then (1 : ℝ) else 0) * (if i ∈ G then a else 0)) ^ 2 =
        ((G.card : ℝ) * a ^ 2 / b) * (∑ i, (if i ∈ G then (1 : ℝ) else 0) ^ 2 * b) := by
  constructor
  · have h := matched_filter_snr_le (fun i => if i ∈ G then a else 0) w (fun _ => b)
      (fun _ => hb)
    have hs : ∑ i, (if i ∈ G then a else 0) ^ 2 / b = (G.card : ℝ) * a ^ 2 / b := by
      have : ∀ i, (if i ∈ G then a else 0) ^ 2 / b = if i ∈ G then a ^ 2 / b else 0 := fun i => by
        split_ifs <;> simp
      simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hs] at h
    nlinarith [h]
  · have e1 : ∑ i, (if i ∈ G then (1 : ℝ) else 0) * (if i ∈ G then a else 0) =
        (G.card : ℝ) * a := by
      have : ∀ i, (if i ∈ G then (1 : ℝ) else 0) * (if i ∈ G then a else 0) =
          if i ∈ G then a else 0 := fun i => by split_ifs <;> simp
      simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have e2 : ∑ i, (if i ∈ G then (1 : ℝ) else 0) ^ 2 * b = (G.card : ℝ) * b := by
      have : ∀ i, (if i ∈ G then (1 : ℝ) else 0) ^ 2 * b = if i ∈ G then b else 0 := fun i => by
        split_ifs <;> simp
      simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [e1, e2]
    by_cases hc : (G.card : ℝ) = 0
    · simp [hc]
    · field_simp

/-- **Ratio of the two optimal squared SNRs (arithmetic only).** The optimality of each expression
is `gated_snr_optimal` (gate of size `m`; resp. the full set with amplitude `m a / n`), combined in
`strobe_vs_cw_optimal`. `n` bins, a pulsed source of energy `m a` confined to `m` of them (duty cycle `d = m/n`)
versus the same energy spread uniformly (`m a / n` per bin), background variance `b`.
The best achievable squared SNRs are `m a² / b` and `n (m a / n)² / b`; their ratio is exactly
`n / m = 1/d`, so the best-SNR ratio is `1/√d`. -/
theorem strobe_vs_cw_optimum (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (a b : ℝ) (ha : 0 < a)
    (hb : 0 < b) :
    ((m : ℝ) * a ^ 2 / b) / ((n : ℝ) * ((m : ℝ) * a / n) ^ 2 / b) = (n : ℝ) / m ∧
    Real.sqrt (((m : ℝ) * a ^ 2 / b) / ((n : ℝ) * ((m : ℝ) * a / n) ^ 2 / b)) =
      1 / Real.sqrt ((m : ℝ) / n) ∧
    (1 : ℝ) ≤ (n : ℝ) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hm hmn
  have hr : ((m : ℝ) * a ^ 2 / b) / ((n : ℝ) * ((m : ℝ) * a / n) ^ 2 / b) = (n : ℝ) / m := by
    field_simp
  refine ⟨hr, ?_, ?_⟩
  · have hi : (n : ℝ) / m = ((m : ℝ) / n)⁻¹ := by rw [inv_div]
    rw [hr, hi, Real.sqrt_inv, one_div]
  · rw [le_div_iff₀ hm']; simpa using (by exact_mod_cast hmn : (m : ℝ) ≤ n)

/-- **Combined statement.** For `n` bins, a gate `G` with `|G| = m`, `0 < m ≤ n`, amplitude `a`,
and the same energy spread uniformly (`c = m a / n` per bin), every linear detector `w` satisfies
`SNR²_pulsed(w) ≤ m a²/b` and `SNR²_uniform(w) ≤ n c²/b` (both attained, by `gated_snr_optimal`),
and the ratio of the two bounds is `n / m`. -/
theorem strobe_vs_cw_optimal (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (a b : ℝ) (ha : 0 < a)
    (hb : 0 < b) (G : Finset (Fin n)) (hG : G.card = m) (w : Fin n → ℝ) :
    (∑ i, w i * (if i ∈ G then a else 0)) ^ 2 ≤ ((m : ℝ) * a ^ 2 / b) * (∑ i, w i ^ 2 * b) ∧
    (∑ i, w i * (if i ∈ (Finset.univ : Finset (Fin n)) then (m : ℝ) * a / n else 0)) ^ 2 ≤
      ((n : ℝ) * ((m : ℝ) * a / n) ^ 2 / b) * (∑ i, w i ^ 2 * b) ∧
    ((m : ℝ) * a ^ 2 / b) / ((n : ℝ) * ((m : ℝ) * a / n) ^ 2 / b) = (n : ℝ) / m := by
  refine ⟨?_, ?_, (strobe_vs_cw_optimum n m hm hmn a b ha hb).1⟩
  · have := (gated_snr_optimal G a b hb w).1
    rwa [hG] at this
  · have := (gated_snr_optimal (Finset.univ : Finset (Fin n)) ((m : ℝ) * a / n) b hb w).1
    simpa [Finset.card_univ, Fintype.card_fin] using this

end Formal.Physics.OpticalStrobe
