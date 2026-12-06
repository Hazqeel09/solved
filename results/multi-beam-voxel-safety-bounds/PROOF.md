# Superposed Gaussian beams through a common focus: power conservation, unique focal maximum, contrast bound and exact jitter average

Motivation only: delivering a concentrated optical dose at a focal voxel with several converging beams. No safety, dose or performance claim is made; the entry concerns the mathematics of a standard paraxial model.

## Setting

* **Beam model (modelling assumption, paraxial TEM00).** A beam of power `P`, waist `w₀ > 0`, Rayleigh range `z_R = π w₀²/λ > 0` has, at axial coordinate `z` and squared distance `ρ²` from its axis, spot radius `w(z)² = w₀²(1 + (z/z_R)²)` and fluence `F(z,ρ²) = (2P/(π w(z)²)) exp(−2ρ²/w(z)²)` (Saleh and Teich, *Fundamentals of Photonics*, Ch. 3; Siegman, *Lasers* (1986)). The peak is `F(0,0) = 2P/(π w₀²)`. The formula is taken as the definition (`beamFluence`); it is not derived from Maxwell's equations here.
* **Superposition (modelling assumption).** `M` beams with equal `P, w₀, z_R`, axes through the origin with unit directions `u_k` in a real inner product space `E`; intensities add (no interference): `F_tot(r) = ∑_k F(⟨r,u_k⟩, ‖r‖² − ⟨r,u_k⟩²)`.
* **Jitter (modelling assumption).** Transverse pointing offsets `(X,Y)` are independent `N(0,s²)`; the on-axis retention of one beam is `exp(−2(X²+Y²)/w²)`.

## Results

1. (Power conservation of the Gaussian profile) For `w > 0`, `∬_{ℝ²} (2P/(π w²)) exp(−2(x²+y²)/w²) dx dy = P`. Lean: `beam_power_conservation`.
2. (Unique maximum of one beam) For `P, w₀, z_R > 0`, `ρ² ≥ 0`: `F(z,ρ²) ≤ F(0,0)`, with equality iff `z = 0` and `ρ² = 0`. Lean: `beam_fluence_le_peak`.
3. (Decay) On the axis `F(z,0) = F(0,0)/(1 + (z/z_R)²)` exactly; off axis `F(z,ρ²) ≤ F(0,0)/(1 + z²/z_R² + 2ρ²/w₀²)`. Lean: `beam_fluence_decay`.
4. (Focus of the superposition) `F_tot(0) = M·F(0,0)`; and for `M ≥ 1`, `F_tot(r) ≤ F_tot(0)` with equality iff `r = 0`. Lean: `total_fluence_focus`, `total_fluence_le_focus`.
5. (Quantitative contrast) With `c = min(1/z_R², 2/w₀²)`: `F_tot(r) ≤ F_tot(0)/(1 + c‖r‖²)` for all `r`. The bound is attained: for `M` beams all with the same unit direction `u_k = e` (this is exactly what Lean proves; `u_k = −e` is not covered) and `r = te` on the axis, if `1/z_R² ≤ 2/w₀²` (so `c = 1/z_R²`) then `F_tot(te) = F_tot(0)/(1 + c t²)` exactly. Lean: `total_fluence_contrast`, `total_fluence_contrast_attained`.
6. (Exact mean retention under Gaussian jitter) For `s, w > 0`: `E[exp(−2X²/w²)] = (1 + 4s²/w²)^{−1/2}` for `X ~ N(0,s²)`; isotropic 2-D: `E[exp(−2(X²+Y²)/w²)] = 1/(1 + 4s²/w²) ≥ exp(−4s²/w²)`. Lean: `jitter_mean_1d`, `jitter_mean_2d`.
7. (Elementary algebra of closed forms; each statement as in the Lean docstring)
   (a) `I(z) = I(0)/(1 + (z/z_R)²) ≤ I(0)`, half peak iff `|z| = z_R`, and `w(z) > λ|z|/(π w₀)` for `z ≠ 0` (`gaussian_beam_envelope`).
   (b) For per-beam focal fluence `Φ₀` and `M ≥ 1`: ratio `MΦ₀ / (Φ₀/(1 + (z/z_R)²)) = M(1 + (z/z_R)²)`; a cap `Φ₀ ≤ Φ_cap` with `MΦ₀ ≥ Φ_target` is feasible iff `M ≥ Φ_target/Φ_cap` (`multibeam_voxel_ratio`).
   (c) `2w₀ ≤ D|z|/L ⇔ |z| ≥ 2w₀L/D` (`aperture_separation_rad`).
   (d) Worst-case offsets `|Δ_m| ≤ Lσ_α` give `MΦ₀e^{−2L²σ_α²/w²} ≤ ∑ Φ₀e^{−2Δ_m²/w²} ≤ MΦ₀`, and retention `≥ η` iff `Lσ_α ≤ w√(−ln η/2)` (`pointing_jitter_strehl`).
   (e) `Φ_target ≤ MΦ₀ ⇔ (πw₀²/2)Φ_target ≤ P_tot` with `P_tot = M(πw₀²/2)Φ₀`, and `P_0 = P_tot/M` (`total_power_budget_invariant`).

## Proofs

1. The integrand is `C·e^{−b x²}e^{−b y²}` with `b = 2/w²`, `C = 2P/(πw²)`. By Fubini on the product measure, `∬ = C(∫e^{−bx²}dx)² = C·(π/b) = C·πw²/2 = P`, using the Gaussian integral `∫e^{−bx²} = √(π/b)`.
2. `w(z)² ≥ w₀²` with equality iff `z = 0`, so `2P/(πw(z)²) ≤ 2P/(πw₀²)` with the same equality case; `exp(−2ρ²/w²) ≤ 1` with equality iff `ρ² = 0`; the product of the two factors is at most the peak, with equality iff both are tight.
3. For `ρ = 0` the exponential is `1` and `w(z)² = w₀²(1 + (z/z_R)²)`. In general, with `x = 2ρ²/w(z)²`, `e^{−x}(1 + x) ≤ 1` (from `1 + x ≤ eˣ`), and `(1 + z²/z_R²)(1 + x) = 1 + z²/z_R² + 2ρ²/w₀²`.
4. At `r = 0` every beam has `z = 0 = ρ²`. For `r ≠ 0`, each beam has `⟨r,u_k⟩ ≠ 0` or `‖r‖² − ⟨r,u_k⟩² > 0` (else `‖r‖² = 0`), hence strict inequality in Result 2 for every `k`; sum over the nonempty index set. `ρ_k² ≥ 0` by Cauchy–Schwarz and `‖u_k‖ = 1`.
5. (Bound) By Result 3 each term is at most `F(0,0)/(1 + z_k²/z_R² + 2ρ_k²/w₀²)`; since `z_k²/z_R² ≥ c z_k²` and `2ρ_k²/w₀² ≥ cρ_k²` and `z_k² + ρ_k² = ‖r‖²`, each denominator is at least `1 + c‖r‖²`.
(Attainment) with all `u_k = e`, `r = te`: `⟨r,e⟩ = t`, `ρ² = 0`, so by Result 3 `F_tot(r) = M F(0,0)/(1 + t²/z_R²)`, and `min(1/z_R², 2/w₀²) = 1/z_R²` under the hypothesis.
6. `e^{−2x²/w²}·(2πs²)^{−1/2}e^{−x²/(2s²)} = (2πs²)^{−1/2}e^{−βx²}` with `β = 2/w² + 1/(2s²)`; integrate: `√(π/β)/√(2πs²) = (1 + 4s²/w²)^{−1/2}`. The 2-D value is the square (Fubini). `e^{−t} ≤ 1/(1 + t)`.
7. (a) `I(z)=2P/(πw(z)²)` with `w(z)² = w₀²(1+(z/z_R)²)`; half peak iff `(z/z_R)² = 1`; `w(z)>w₀|z|/z_R = λ|z|/(πw₀)` since `√(1+x²)>|x|`. (b) `Φpeak/Φoff` is a direct quotient; feasibility: take `Φ₀ = Φ_cap` for `⇐`, and `Φ_target ≤ MΦ₀ ≤ MΦ_cap` for `⇒`. (c) Multiply by `L/D > 0`. (d) Each exponent lies between `−2L²σ_α²/w²` and `0`; retention `η ≤ e^{−2L²σ_α²/w²}` is `2(Lσ_α)²/w² ≤ −ln η`. (e) Linear scaling by `πw₀²/2 > 0`.

## Novelty and prior work

Gaussian-beam optics is textbook (Saleh and Teich; Siegman, *Lasers*, a textbook without DOI, not listed in sources). The mean fluence retention under Gaussian pointing error, `γ²/(1+γ²)` with `γ = w/(2σ)`-type forms, appears in the free-space optical literature (Farid and Hranilovic 2007, DOI 10.1109/JLT.2007.899174); Result 6 is the same Gaussian integral. Results 1–6 are elementary consequences or exact Gaussian integrals; they are formalizations of known facts, not new theorems, and the constant in Result 5 is a convenience bound. `novelty = known`.

Search record (2026-12-06): arXiv API query `all:"Gaussian beam" AND all:superposition AND all:focal` returned unrelated physics papers; Mathlib grep finds the Gaussian integral (`integral_gaussian`) but no beam optics; GitHub code search (`gh search code`, language Lean, "Rayleigh range" and "gaussian beam") returned only an unrelated spectral Rayleigh-quotient file, a Gaussian-beam jitter-displacement formalization of a numerical-analysis paper (`google-deepmind/formal-papers-2023`, arXiv 2303.09151) and a Gaussian-beam-superposition (wave-equation discretization) paper formalization (`google-deepmind/formal-papers-2009`); none treats the focal superposition statements above. No earlier Lean treatment found; the search may be incomplete. No novelty claim is made.

## Verification

* Lean: [VoxelOptics.lean](../../formal/Formal/Physics/VoxelOptics.lean), namespace `Formal.Physics.VoxelOptics`.
* Python (`solved/voxel_optics.py`, `tests/test_voxel_optics.py`): power conservation and the jitter average are checked with `sympy` symbolic integration (and `mpmath.quad` as a non-certificate numerical cross-check); single-beam and superposed fluences are enclosed with `mpmath.iv` interval arithmetic at exact rational points: strict inequality to the peak on a grid of `(z, ρ²)` and on random rational points in `ℝ³` with exact Pythagorean unit directions, the Lorentzian axis equality, the contrast bound `F(r) ≤ F(0)/(1 + c‖r‖²)` (not refuted at any tested point; attained on the axis when `c = 1/z_R²`); the closed-form jitter average against symbolic integration; elementary results with `Fraction`; validation.

## Scope and limitations

Paraxial, incoherent, equal-power equal-waist model with beams through one common point; no interference, aberration, tissue or eye model, and no safety limit is derived or implied (`Φ_cap` in 7(b) is an arbitrary positive constant). Results 4–5 hold in any real inner product space (they do not use dimension 3). The `exp(−2ρ²/w²)` Gaussian-beam formula itself is assumed.
