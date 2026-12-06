# Formalization — `acoustic-startle-stealth-barriers`

Module: `formal/Formal/Physics/AcousticStealth.lean`, namespace `Formal.Physics.AcousticStealth`. Lean 4.34.1 / Mathlib.

| PROOF.md result | Lean theorem | Content |
|---|---|---|
| 1 | `Formal.Physics.AcousticStealth.spherical_decay_from_power` | `ρc>0`, `r,r0>0`, `p r,p r0>0`, equal power: `p r = p r0 · (r0/r)`. |
| 2 | `Formal.Physics.AcousticStealth.startle_horizon_eq` | Positive parameters: iff and value at `Rs`. |
| 3 | `Formal.Physics.AcousticStealth.reaction_window_zero` | `vc>0`: iff and zero window. |
| 4 | `Formal.Physics.AcousticStealth.critical_approach_speed` | `Rs,ae,ρ,v>0`, `tr≥0`: iff `v<v*`; equality `=ρ` at `v*`. |
| 5 | `Formal.Physics.AcousticStealth.dipole_power_sixth` | `ω>0`, `F=kω²sin(ωt)`: `(1/T)∫₀^T (deriv F t)² /(12πρc³) = k²ω⁶/(24πρc³)`, `T=2π/ω`. |
| 6 | `Formal.Physics.AcousticStealth.dipole_power_scaling` | `P(ω/2)=P(ω)/64` and `P(αω)=α⁶P(ω)` for `P=k²ω⁶/(24πρc³)`. |

## Modelling assumptions taken as hypotheses

Equal power through spheres (Result 1); constant approach speed and constant lateral acceleration (Result 4); compact-dipole power formula and `F ∝ ω²` amplitude (Result 5; the latter is built into the definition of `F`).

## Not formalized

The wave equation for `1/r` decay; Curle's derivation of the dipole power formula; any real-world calibration.

## Trust

Kernel-checked; axiom audit in `formal/FormalTests/Axioms.lean` (generated). No `sorry`.
