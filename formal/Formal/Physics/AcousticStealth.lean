import Mathlib.Tactic

/-!
# Acoustic Startle Horizons, Closing-Speed Stealth, and Dipole Scaling

Kernel-checked Lean 4.34.1 / Mathlib theorems for spherical acoustic pressure
decay, exact startle-detection horizon, closing-speed stealth race, evasive
displacement envelope, and Lighthill sixth-power dipole aeroacoustic scaling.
-/

namespace Formal.Physics.AcousticStealth

/-- Theorem 1 (Spherical Inverse-Distance Pressure Decay):
For reference pressure `p0 > 0` at `r0 > 0` and distances `0 < r1 < r2`,
`p(r) = p0 * (r0 / r)` halves upon doubling distance, strictly decreases in `r`,
and obeys inverse-square intensity `(p(r1) / p0)^2 = (r0 / r1)^2`. -/
theorem spherical_inv_dist (p0 r0 r1 r2 : ℝ)
    (hp0 : 0 < p0) (hr0 : 0 < r0) (hr1 : 0 < r1) (h12 : r1 < r2) :
    (p0 * (r0 / (2 * r1)) = (p0 * (r0 / r1)) / 2) ∧
    (p0 * (r0 / r2) < p0 * (r0 / r1)) ∧
    ((p0 * (r0 / r1) / p0) ^ 2 = (r0 / r1) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp [ne_of_gt hr1]
  · exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hr0 hr1 h12) hp0
  · field_simp [ne_of_gt hp0]

/-- Theorem 2 (Exact Acoustic Startle Horizon):
For `p0, r0, pth, r > 0`, the received pressure exceeds threshold
`p0 * (r0 / r) ≥ pth` iff `r ≤ r0 * (p0 / pth)`, with exact equality at `Rs`. -/
theorem startle_horizon_eq (p0 r0 pth r : ℝ)
    (hp0 : 0 < p0) (hr0 : 0 < r0) (hpth : 0 < pth) (hr : 0 < r) :
    let Rs := r0 * (p0 / pth)
    (pth ≤ p0 * (r0 / r) ↔ r ≤ Rs) ∧
    (p0 * (r0 / Rs) = pth) := by
  dsimp only
  have hiff : pth ≤ p0 * (r0 / r) ↔ r ≤ r0 * (p0 / pth) := by
    rw [show p0 * (r0 / r) = (p0 * r0) / r by ring,
        show r0 * (p0 / pth) = (p0 * r0) / pth by ring,
        le_div_iff₀ hr, le_div_iff₀ hpth]
    constructor <;> intro h <;> linarith
  have heq : p0 * (r0 / (r0 * (p0 / pth))) = pth := by
    field_simp [ne_of_gt hp0, ne_of_gt hr0, ne_of_gt hpth]
  exact ⟨hiff, heq⟩

/-- Theorem 3 (Closing-Speed Stealth Race Zero-Evasion Criterion):
For startle horizon `Rs > 0`, closing speed `vc > 0`, and reaction latency
`tr > 0`, arrival occurs within reaction latency (`Rs / vc ≤ tr`) iff
`Rs ≤ vc * tr`, in which case the residual evasion window `max (Rs / vc - tr) 0`
equals `0`. -/
theorem stealth_race_zero (Rs vc tr : ℝ)
    (_hRs : 0 < Rs) (hvc : 0 < vc) (_htr : 0 < tr) :
    (Rs / vc ≤ tr ↔ Rs ≤ vc * tr) ∧
    (Rs ≤ vc * tr → max (Rs / vc - tr) 0 = 0) := by
  have hiff : Rs / vc ≤ tr ↔ Rs ≤ vc * tr := by
    rw [div_le_iff₀ hvc]
    constructor <;> intro h <;> linarith
  refine ⟨hiff, ?_⟩
  intro hle
  have hdiv : Rs / vc ≤ tr := hiff.mpr hle
  exact max_eq_right (by linarith)

/-- Theorem 4 (Post-Startle Evasive Displacement Envelope):
Whenever `tr < Rs / vc1` and `vc1 < vc2` with evasive acceleration `ae > 0`,
evasive displacement `(1/2) * ae * (Rs / vc1 - tr)^2` is strictly positive and
strictly decreases under faster closing (`vc2 > vc1` when `tr < Rs / vc2`). -/
theorem evasive_disp_exact (Rs vc1 vc2 tr ae : ℝ)
    (hRs : 0 < Rs) (hvc1 : 0 < vc1) (h12 : vc1 < vc2) (hae : 0 < ae)
    (hwin2 : tr < Rs / vc2) :
    let d1 := (1 / 2 : ℝ) * ae * (Rs / vc1 - tr) ^ 2
    let d2 := (1 / 2 : ℝ) * ae * (Rs / vc2 - tr) ^ 2
    (0 < d2) ∧ (d2 < d1) := by
  dsimp only
  have hratio : Rs / vc2 < Rs / vc1 := div_lt_div_of_pos_left hRs hvc1 h12
  have hpos2 : 0 < Rs / vc2 - tr := by linarith
  have hpos1 : Rs / vc2 - tr < Rs / vc1 - tr := by linarith
  have hsq : (Rs / vc2 - tr) ^ 2 < (Rs / vc1 - tr) ^ 2 := by nlinarith
  exact ⟨by positivity, by nlinarith⟩

/-- Theorem 5 (Aeroacoustic Dipole Sixth-Power Scaling):
For dipole acoustic power `P(Ω) = C * Ω^6` (`C > 0, Ω > 0, α > 0`), halving
angular speed cuts acoustic power by exact factor `64`, and scaling by `α`
scales power by exact ratio `α^6`. -/
theorem dipole_sixth_power (C omega alpha : ℝ)
    (hC : 0 < C) (homega : 0 < omega) :
    (C * (omega / 2) ^ 6 = (C * omega ^ 6) / 64) ∧
    ((C * (alpha * omega) ^ 6) / (C * omega ^ 6) = alpha ^ 6) := by
  refine ⟨by ring, ?_⟩
  have hden : C * omega ^ 6 ≠ 0 := ne_of_gt (mul_pos hC (pow_pos homega 6))
  have hnum : C * (alpha * omega) ^ 6 = alpha ^ 6 * (C * omega ^ 6) := by ring
  rw [hnum, mul_div_cancel_right₀ _ hden]

end Formal.Physics.AcousticStealth
