import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Optical Bloom Radius, Time-Division Strobing, and Motion-Blur Barriers

Kernel-checked Lean 4.34.1 / Mathlib theorems for Gaussian PSF halo bloom
radius, time-division multiplexed strobe disjointness, average-power-limited
strobe SNR boost, darkfield contrast improvement, and motion-blur exposure ceiling.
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

/-- Theorem 2 (Time-Division Multiplexed Strobe Zero-Bloom Disjointness):
Two exposure windows `[t0, t0 + w)` and `[t0 + w + g, t0 + 2 w + g)` separated
by nonnegative guard time `g ≥ 0` are strictly disjoint (`t1 < t2`), guaranteeing
zero simultaneous overlap between alternating emitters. -/
theorem tdm_zero_bloom (t0 w g t1 t2 : ℝ)
    (hg : 0 ≤ g) (h1 : t1 < t0 + w) (h2 : t0 + w + g ≤ t2) :
    t1 < t2 := by
  linarith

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

end Formal.Physics.OpticalStrobe
