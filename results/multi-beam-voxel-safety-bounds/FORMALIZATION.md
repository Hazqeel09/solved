# Formalization — `multi-beam-voxel-safety-bounds`

Module: [VoxelOptics.lean](../../formal/Formal/Physics/VoxelOptics.lean); namespace `Formal.Physics.VoxelOptics`; Lean 4.34.1 with Mathlib.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Physics.VoxelOptics.beam_power_conservation` | `w > 0`: `∫ z : ℝ × ℝ, 2P/(π w²) · exp(−2(z.1²+z.2²)/w²) = P` (Bochner integral over the product Lebesgue measure) |
| 2 | `Formal.Physics.VoxelOptics.beam_fluence_le_peak` | `P, w₀, zR > 0`, `ρ2 ≥ 0`: `beamFluence P w₀ zR z ρ2 ≤ beamFluence P w₀ zR 0 0`, with equality iff `z = 0 ∧ ρ2 = 0` |
| 3 | `Formal.Physics.VoxelOptics.beam_fluence_decay` | same hypotheses: `beamFluence … z 0 = peak/(1 + (z/zR)²)` and `beamFluence … z ρ2 ≤ peak/(1 + (z/zR)² + 2ρ2/w₀²)` |
| 4 | `Formal.Physics.VoxelOptics.total_fluence_focus` | `totalFluence P w₀ zR u 0 = card κ · beamFluence P w₀ zR 0 0` |
| 4 | `Formal.Physics.VoxelOptics.total_fluence_le_focus` | real inner product space `E`, finite nonempty `κ`, `‖u k‖ = 1`: `totalFluence … r ≤ totalFluence … 0`, equality iff `r = 0` |
| 5 | `Formal.Physics.VoxelOptics.total_fluence_contrast` | same, `‖u k‖ = 1`: `totalFluence … r ≤ totalFluence … 0 / (1 + min(1/zR², 2/w₀²)‖r‖²)` |
| 5 | `Formal.Physics.VoxelOptics.total_fluence_contrast_attained` | `1/zR² ≤ 2/w₀²`, unit `e`, all beams `u k = e`, `r = t e`: equality in the bound of `total_fluence_contrast` |
| 6 | `Formal.Physics.VoxelOptics.jitter_mean_1d` | `s, w > 0`: `∫ exp(−2x²/w²) · gaussDensity s x = √(1/(1 + 4s²/w²))` |
| 6 | `Formal.Physics.VoxelOptics.jitter_mean_2d` | `s, w > 0`: 2-D integral against the product density `= 1/(1 + 4s²/w²)`, and `exp(−4s²/w²) ≤ 1/(1 + 4s²/w²)` |
| 7(a) | `Formal.Physics.VoxelOptics.gaussian_beam_envelope` | `P₀, w₀, λ > 0`: Lorentzian axial decay, half-peak iff `|z| = zR`, `λ|z|/(π w₀) < w(z)` for `z ≠ 0` |
| 7(b) | `Formal.Physics.VoxelOptics.multibeam_voxel_ratio` | `M ≥ 1`, `Φ₀, Φcap > 0`: ratio identity, `M ≤` ratio, and feasibility iff `Φtarget/Φcap ≤ M` |
| 7(c) | `Formal.Physics.VoxelOptics.aperture_separation_rad` | `D, L > 0`: `2w₀ ≤ D|z|/L ↔ 2w₀L/D ≤ |z|` |
| 7(d) | `Formal.Physics.VoxelOptics.pointing_jitter_strehl` | bounds on `∑ Φ₀ exp(−2Δ_m²/w²)` and the retention iff, for `|Δ_m| ≤ Lσ_α` |
| 7(e) | `Formal.Physics.VoxelOptics.total_power_budget_invariant` | `M, w₀ > 0`: budget equivalence and `P₀ = P_tot/M` (renamed from `eye_safe_fluence_budget`) |

Supporting lemma: `perp_nonneg` (`‖r‖² − ⟨r,u⟩² ≥ 0` for a unit `u`). Definitions: `beamW2`, `beamFluence`, `totalFluence`, `gaussDensity`.

## Modelling assumptions taken as hypotheses

* The paraxial Gaussian-beam fluence `beamFluence` is a definition (the textbook formula), not derived from wave optics.
* Beams add incoherently through a common origin with equal power, waist and Rayleigh range.
* Jitter is independent isotropic Gaussian (`gaussDensity`).

## Not formalized

* Derivation of the Gaussian beam from the paraxial wave equation; interference; the relation `z_R = π w₀²/λ` enters only through the abstract parameter `zR` except in `gaussian_beam_envelope`.
* Any exposure-limit or safety standard (none is claimed).
* Renamed: `eye_safe_fluence_budget` → `total_power_budget_invariant` (the name overstated what is an algebraic identity).

## Trust

Kernel-checked Lean with no `sorry`, `axiom`, `native_decide`; the axiom audit is generated into `formal/FormalTests/Axioms.lean` by the integrator (expected axioms `propext`, `Classical.choice`, `Quot.sound`).
