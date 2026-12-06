# Statement correspondence: `glycan-shield-accessibility`

Module: [GlycanShield.lean](../../formal/Formal/Biophysics/GlycanShield.lean), namespace `Formal.Biophysics.GlycanShield`. Toolchain: Lean 4.34.1 with Mathlib. Geometry only.

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Formal.Biophysics.GlycanShield.probe_center_locus` | real normed space `E` (nontrivial), `0<R`, `0<r`: `Disjoint (ball a R) (ball c r) ↔ R + r ≤ dist a c`. |
| 2 | `Formal.Biophysics.GlycanShield.probe_radius_area` | `0<R`, `0<rp`: `4π(R+rp)²/(4πR²) = (1+rp/R)²` and `1 < (1+rp/R)²`. |
| 3 | `Formal.Biophysics.GlycanShield.glycan_cone_solid` | `capSolidAngle t := ∫ θ in 0..t, 2π sin θ`; for `0<α<π`, `0≤α₁<α₂≤π`: `capSolidAngle α = 2π(1−cos α)`, `0 < capSolidAngle α < 4π`, `(1−cos(π/2))/2 = 1/2`, `capSolidAngle α₁ < capSolidAngle α₂`. Also `capSolidAngle_eq`. |
| 4 | `Formal.Biophysics.GlycanShield.cap_union_bound`, `Formal.Biophysics.GlycanShield.cap_union_exact_of_disjoint`, `Formal.Biophysics.GlycanShield.glycan_shield_floor` | probability measure `μ`, `S : Fin K → Set Ω` measurable: `1 − ∑ μ.real (S i) ≤ μ.real (⋃ i, S i)ᶜ`; equality if pairwise disjoint; with `hcap : ∀ i, μ.real (S i) = (1−cos (α i))/2` the floor `1 − ∑ (1−cos(α i))/2`. |
| 5 | `Formal.Biophysics.GlycanShield.steric_probe_wall` | `E` nontrivial real normed space, `0<R₁`, `0<R₂`, `0<r`: `(∃ c ∈ segment ℝ a₁ a₂, Disjoint (ball a₁ R₁) (ball c r) ∧ Disjoint (ball a₂ R₂) (ball c r)) ↔ R₁+R₂+2r ≤ dist a₁ a₂`. |
| 6 | `Formal.Biophysics.GlycanShield.solv_bsa_monotone` | `0<γ`, `bsa₁<bsa₂`: the difference identity and `−γ bsa₂ < −γ bsa₁` (trivial arithmetic). |

## Modelling assumptions taken as hypotheses

* Hard-sphere (open-ball) steric model; probe and atoms are balls in a normed space.
* The solid-angle area element `2π sin θ dθ` is used as the *definition* of `capSolidAngle`; no surface measure on the sphere is constructed.
* In `glycan_shield_floor` the cap measure `(1 − cos α_i)/2` is a hypothesis (`hcap`).
* In result 6 the linear transfer model `ΔG = −γ·BSA` is assumed.

## Not formalized

* The Lee–Richards and Shrake–Rupley algorithms, and the accessible area of a union of overlapping atoms.
* The uniform measure on the sphere and the cap-area identity for it.
* Any biological or immunological interpretation (not claimed).

## Trust

Kernel-checked; no `sorry`, `admit`, `native_decide` or added axioms. The axiom audit is generated into `formal/FormalTests/Axioms.lean` by the integrator.
