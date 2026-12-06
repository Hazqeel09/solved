# Rectified-stereo triangulation error: exact envelope with attainment, first-order sensitivities, and exact baseline threshold

## Setting

Real scalars. Rectified stereo with focal length `f > 0`, baseline `b > 0`, disparity `d > 0`, depth `z = f b / d`. The disparity error `δd` satisfies `|δd| ≤ σ_d`, with `0 ≤ σ_d < d` so the perturbed disparity stays positive. Stereo triangulation is motivation only; no application claim is made. Common-mode and log-contrast items (R6, R7) are elementary and are kept as supporting lemmas.

## Results

1. (Envelope; elementary, see Hartley and Zisserman 2004, Ch. 12) For `|δd| ≤ σ_d < d`: `|f b/(d+δd) − z| ≤ z² σ_d/(f b − z σ_d)`. Lean: `Formal.Geometry.StereoBounds.stereo_triang_envelope` (first conjunct; second conjunct is the identity `(z²/(f b))/(z/f) = z/b`).
2. (Exact error and attainment; elementary algebra) For `d + δd > 0`: `f b/(d+δd) − z = −z² δd/(f b + z δd)`. The envelope of R1 is attained: there exists an admissible `δd` (the proof uses `δd = −σ_d`) with equality. For `σ_d > 0` the other extreme `δd = +σ_d` gives magnitude `z² σ_d/(f b + z σ_d)`, strictly smaller. Lean: `Formal.Geometry.StereoBounds.stereo_depth_error_exact`.
3. (First-order sensitivities as derivatives) `d ↦ f b/d` has derivative `−z²/(f b)` at `d`; `u ↦ b (u − c)/d` has derivative `z/f`; the ratio of magnitudes is `z/b`. Lean: `Formal.Geometry.StereoBounds.stereo_sensitivities`.
4. (Exact baseline threshold, with necessity) Let `f, σ_d, ε_z > 0`, `0 < z_min ≤ z_max`, `z_max σ_d < f b`. Then guaranteed accuracy `|f b/(f b/z + δd) − z| ≤ ε_z` for all `z ∈ [z_min, z_max]` and all `|δd| ≤ σ_d` holds iff `b ≥ z_max σ_d (z_max + ε_z)/(f ε_z)`. Lean: `Formal.Geometry.StereoBounds.exact_baseline_box`.
5. (First-order baseline; elementary) `∀ z ∈ [z_min, z_max], z² σ_d/(f b) ≤ ε_z` iff `b ≥ z_max² σ_d/(f ε_z)`. Lean: `Formal.Geometry.StereoBounds.disparity_depth_box`. This is the linearised criterion; by R4 it is strictly weaker than the exact one (the exact threshold is larger by the factor `1 + ε_z/z_max`).
6. (Elementary) With `p̂_k = (1+ε_s) L p_k + δt + η_k` and `‖L u − u‖ ≤ c_R ‖u‖`, `δt` cancels in `p̂₁ − p̂₂` and `‖(p̂₁−p̂₂) − (p₁−p₂)‖ ≤ (|ε_s| + (1+|ε_s|) c_R)‖p₁−p₂‖ + ‖η₁−η₂‖`. Lean: `Formal.Geometry.StereoBounds.common_mode_cancel`. No sharpness is claimed.
7. (Elementary) Log-contrast thresholds: for area fraction `η ∈ (0,1]` and radiance ratio `ρ > 0`, `M = 1−η+ηρ`; bright `Θ ≤ log M ⇔ 1+(e^Θ−1)/η ≤ ρ`; dark `Θ ≤ −log M ⇔ (1−e^{−Θ})/η ≤ 1−ρ`; if `η < 1−e^{−Θ}` no `ρ > 0` triggers the dark detector. Lean: `Formal.Geometry.StereoBounds.subpixel_log_contrast`.
8. (Elementary) For `f, b, d_max, σ_d, ε_z > 0`: `f b/d_max ≤ √(f b ε_z/σ_d) ⇔ b ≤ d_max² ε_z/(f σ_d)`. Lean: `Formal.Geometry.StereoBounds.baseline_sweet_spot`.

## Proofs

R2. With `zd = f b`: `f b/(d+δd) − z = z(d − (d+δd))/(d+δd) = −zδd/(d+δd)` and `f b + zδd = z(d+δd)`, giving `−z²δd/(f b+zδd)`. At `δd = −σ_d` the value is `z²σ_d/(f b − zσ_d) > 0` (denominator `z(d−σ_d) > 0`), equal to the R1 bound. At `+σ_d` the denominator is larger.
R1. `|f b/(d+δd) − z| = f b|δd|/(d(d+δd)) ≤ f b σ_d/(d(d−σ_d))`, and `z²σ_d/(f b − zσ_d) = f b σ_d/(d(d−σ_d))`.
R3. Product and quotient rules (`hasDerivAt_inv`, `HasDerivAt.const_mul`, `HasDerivAt.div_const`).
R4. (⇐) apply R1 at each `z` (disparity `f b/z`, `σ_d < f b/z` since `zσ_d < f b`) and monotonicity of `z(z+ε_z)`. (⇒) take `z = z_max`, `δd = −σ_d`; by attainment (R2) the error equals `z²σ_d/(f b − zσ_d)`, and `z²σ_d ≤ ε_z(f b − zσ_d)` rearranges to the bound.
R5–R8. Algebra, `Real.exp`/`Real.log` monotonicity, squaring.

## Novelty and prior work

`novelty: known`. R1 to R3 are textbook error propagation (Hartley and Zisserman 2004, Ch. 12; rectified depth uncertainty `z²σ_d/(f b)` is standard). R4 (the exact, not first-order, baseline threshold) is a direct algebraic corollary of R1 and R2; no novelty is claimed. Search record 2026-12-06: arXiv API (queries on stereo worst-case depth error and baseline), general web search, Mathlib grep (no stereo content); no GitHub tracker search beyond that. Nothing here is claimed as new research.

## Verification

Lean: `formal/Formal/Geometry/StereoBounds.lean`. Python `tests/test_stereo_bounds.py`: grid scan of `δd` over exact `Fraction`s shows the maximum error is at `−σ_d` and equals the envelope; the signed-error identity at sample points; the exact baseline is tight at the threshold, fails just below and the first-order baseline is insufficient.

## Scope and limitations

Rectified pinhole model, scalar disparity noise, no calibration error, no matching error, no statistical (Gaussian) error model; worst-case (bounded) noise only. R6 to R8 are elementary.
