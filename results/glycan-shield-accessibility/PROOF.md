# Hard-sphere probe accessibility: probe-center locus, cap solid angle, cap union bound and cleft clearance

This entry is geometry. It makes no claim about vaccines, immunity, glycans as biological objects, or any experimental accessibility; "glycan" and "shield" only name the geometric objects (cones and caps) in the model.

## Setting

* **Geometric model.** Atoms are open balls `B(a, R)` in a real normed space; a solvent probe is an open ball `B(c, r)`, `r > 0`, and the probe at center `c` is *admissible* when it is disjoint from every atom ball (hard-sphere steric exclusion).
* **Cone/cap model (modelling assumption).** The solid angle of a cone of half-angle `α` is taken to be the integral `∫₀^α 2π sin θ dθ` (polar-coordinate area element of the unit sphere). A "shield" is a measurable subset `S_i` of a probability space `(Ω, μ)`; for caps on the uniform measure of the unit sphere `μ(S_i) = (1 − cos α_i)/2`, which is an assumption in result 4, not derived from a measure on the sphere.
* Sphere area `4πρ²` for an isolated atom; overlaps between atoms are not modelled.

## Results

1. (Probe-center locus; Lee–Richards 1971.) In a nontrivial real normed space with `R, r > 0`: `B(a, R) ∩ B(c, r) = ∅ ⟺ R + r ≤ dist(a, c)`. So the probe centers touching the atom lie on the sphere of radius `R + r`. `probe_center_locus`.
2. (Area ratio.) `4π(R + r)² / (4πR²) = (1 + r/R)² > 1`. `probe_radius_area`.
3. (Cap solid angle.) With `Ω(t) = ∫₀^t 2π sin θ dθ`: `Ω(t) = 2π(1 − cos t)`; for `α ∈ (0, π)`, `0 < Ω(α) < 4π`; `(1 − cos(π/2))/2 = 1/2`; and `Ω` is strictly increasing on `[0, π]`. `capSolidAngle_eq`, `glycan_cone_solid`.
4. (Union bound.) For a probability measure `μ` and measurable `S_1, …, S_K`: `μ((⋃ S_i)ᶜ) ≥ 1 − ∑ μ(S_i)`, with equality when the `S_i` are pairwise disjoint (`cap_union_bound`, `cap_union_exact_of_disjoint`). If `μ(S_i) = (1 − cos α_i)/2` then `μ((⋃ S_i)ᶜ) ≥ 1 − ∑ (1 − cos α_i)/2` (`glycan_shield_floor`).
5. (Cleft clearance.) In a nontrivial real normed space, atoms `B(a_1, R_1)`, `B(a_2, R_2)` and probe radius `r > 0` (all radii positive): there is a probe center `c` on the segment `[a_1, a_2]` whose ball is disjoint from both atoms iff `R_1 + R_2 + 2r ≤ dist(a_1, a_2)`. `steric_probe_wall`.
6. (Linear solvation arithmetic; trivial.) For `γ > 0`, `BSA_1 < BSA_2`: `−γ BSA_2 < −γ BSA_1`. `solv_bsa_monotone`. This is arithmetic for an assumed linear model, included to record the sign convention; it has no physical content here.

## Proofs

**1.** Mathlib: `disjoint_ball_ball_iff`; for the forward direction a point strictly inside both balls is constructed on the segment between the centers.

**2.** Algebra: `(R + r)²/R² = (1 + r/R)²`, and `r/R > 0`.

**3.** `∫₀^t 2π sin θ dθ = 2π(cos 0 − cos t)`. Strict monotonicity, positivity and `< 4π` follow from `cos` being strictly decreasing on `[0, π]` with `cos 0 = 1`, `cos π = −1`.

**4.** `μ((⋃ S_i)ᶜ) = 1 − μ(⋃ S_i)` and `μ(⋃ S_i) ≤ ∑ μ(S_i)` (subadditivity); for pairwise disjoint sets additivity gives equality.

**5.** (⇐) With `D = dist(a_1, a_2) ≥ R_1 + R_2 + 2r > 0` take `c = a_1 + t(a_2 − a_1)`, `t = (R_1 + r)/D ∈ [0, 1]`; then `dist(a_1, c) = R_1 + r` and `dist(c, a_2) = D − R_1 − r ≥ R_2 + r`, and result 1 gives disjointness. (⇒) For `c ∈ [a_1, a_2]`, `dist(a_1, c) + dist(c, a_2) = D`; disjointness gives `dist(a_1, c) ≥ R_1 + r` and `dist(c, a_2) ≥ R_2 + r`; add.

## Novelty and prior work

Known. The solvent-accessible surface as the locus of a rolling probe's center is Lee and Richards (1971); the numerical point-sampling algorithm for accessible area is Shrake and Rupley (1973) (neither is formalized beyond result 1). The solid angle of a cone `2π(1 − cos α)` and the union bound are textbook. Results 1 to 6 are elementary and are included as a verified record of the model, not as new results.

Searched (2026-12-06): Crossref title lookups for Lee–Richards and Shrake–Rupley; Mathlib (`disjoint_ball_ball_iff`, `integral_sin`, `measureReal_iUnion_fintype_le`, which the proofs reuse).

## Verification

Lean: `formal/Formal/Biophysics/GlycanShield.lean`. Python (`solved/glycan_shield.py`, `tests/test_glycan_shield.py`):

* Admissibility by exact squared distances versus the locus `R + r ≤ dist`, on a 17×17 rational grid; touching and overlapping cases.
* Cap solid angle: numerical quadrature of `2π sin θ` (mpmath, 30 digits; not a certificate) versus the closed form; Fibonacci-lattice point counts (floating point sanity check, tolerance `2·10⁻³`) versus `(1 − cos α)/2`.
* Union bound by exact integer counting of lattice points in random caps (`free ≥ N − ∑|S_i|`), strict for overlapping caps, equality for disjoint caps.
* Cleft clearance: the formula versus a brute-force scan of probe centers along the segment for 36 parameter sets; the boundary `D = R_1 + R_2 + 2r` and just below it.

## Scope and limitations

* The model is hard spheres. Surface areas of unions of overlapping atom spheres, the Lee–Richards algorithm itself, and the Shrake–Rupley estimator are not formalized.
* The cap fraction `(1 − cos α)/2` for a measure on the sphere is an assumption in result 4 (the integral in result 3 is the area element, but no surface measure on the sphere is constructed).
* The earlier claim that the union bound "guarantees" accessible area had the covering inequality as a hypothesis; it is now the genuine inequality above.
* Nothing is claimed about biological shielding or any application.
