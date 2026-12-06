# Spherical decay from power conservation, a critical approach speed, and the dipole sixth-power law

Motivation only: whether a source is heard before a moving target can react. No claim about real animals, vehicles or sensors is made, and no operational guidance is given.

## Setting

Impedance `ρc>0`. Far-field intensity `p²/(ρc)`. **Modelling assumptions** (each is a hypothesis, not derived): (A) lossless spherical wave: power through every sphere is the same; (B) a target reacts after latency `tr ≥ 0`, then accelerates laterally at constant `ae>0`; the source approaches at constant speed `v>0` from detection distance `Rs`; the lateral displacement at time `Rs/v` is compared with a threshold `ρ>0`; (C) compact aerodynamic dipole: radiated power `P = ⟨Ḟ²⟩/(12π ρ c³)` for a force `F` (Curle 1955), and `F(t) = k ω² sin(ω t)` (force `∝ ρU²A`, `U ∝ ω`).

## Results

1. Under (A), for positive pressures, `p(r) = p(r0) · r0/r` (the square root of the conservation hypothesis). `spherical_decay_from_power`.
2. (Elementary) `pth ≤ p0 r0/r ⇔ r ≤ Rs := r0 p0/pth`, and `p(Rs)=pth`. `startle_horizon_eq`.
3. (Elementary) `Rs/v ≤ tr ⇔ Rs ≤ v tr`, then `max(Rs/v - tr, 0) = 0`. `reaction_window_zero`.
4. Under (B), with `s=√(2ρ/ae)` and `v* = Rs/(tr+s)`: displacement `½ ae max(Rs/v - tr, 0)² > ρ ⇔ v < v*`, and equals `ρ` exactly at `v=v*`. `critical_approach_speed`.
5. Under (C), the period average of `Ḟ²` is `k²ω⁶/2`, so `P = k²ω⁶/(24πρc³)`. `dipole_power_sixth`.
6. (Corollary of 5, algebra) `P(ω/2) = P(ω)/64` and `P(αω) = α⁶ P(ω)`. `dipole_power_scaling`.

## Proofs

1. `4π r²p(r)² = 4π r0²p(r0)²` gives `(r p(r))² = (r0 p(r0))²`; take positive roots.
2–3. Division inequalities.
4. Displacement `>ρ ⇔ max(·) > s` (squares, `½ ae s² = ρ`) `⇔ Rs/v > tr + s ⇔ v < Rs/(tr+s)`; at `v*`, `Rs/v* - tr = s`.
5. `Ḟ = kω³ cos(ωt)`; `∫₀^{2π/ω} cos²(ωt) dt = π/ω` (Mathlib `integral_cos_sq` with substitution); divide by the period `2π/ω`.
6. `ring`.

## Novelty and prior work

Known. Spherical spreading and the dipole `ω⁶` law (Curle 1955; Lighthill 1952 is the general theory, whose quadrupole law scales as `U⁸`) are classical. Result 4 is elementary kinematics. Search (2026-12-06): web queries for Lean formalizations of these laws found none; the search may be incomplete. No novelty is claimed. The earlier statements (`1/r` monotonicity, `x/v ≤ t`, scaling of a defined function `Cω⁶`) were definitional or elementary and were replaced or relabelled.

## Verification

Lean: `formal/Formal/Physics/AcousticStealth.lean`. Python (`tests/test_acoustic_stealth.py`): exact `Fraction` threshold at a rational `s` (displacement equals `ρ` at `v*`, above/below on either side); seeded random threshold property tests; numerical differentiation and quadrature of `⟨Ḟ²⟩` against the closed form (non-certificate) and the 64 ratio; constant power through spheres; input validation.

## Scope and limitations

Assumptions (A)–(C) are hypotheses; no wave-equation derivation of (A) and no Curle derivation of (C) is formalized. Constant speed, constant lateral acceleration, one-dimensional approach only.
