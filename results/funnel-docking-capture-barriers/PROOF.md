# Capture region of a conical funnel wall under Coulomb friction, with elementary supporting lemmas

Motivation only: passive docking and peg-in-hole insertion use conical funnels/chamfers to guide a part into a hole (Whitney 1982 analyses the quasi-static contact mechanics of such assembly). This entry proves statements about a stated 2D point-mass contact model; it makes no engineering-performance claim and models no impact, rotation, or compliance.

## Setting

All quantities are real; `g > 0`.

* **Wall contact model** (M = modelling assumption). A point mass slides along a straight funnel wall that makes half-angle `β ∈ (0, π/2)` with the vertical (M). Coulomb friction, with equal static and kinetic coefficient `μ > 0` (M). The mass stays in contact with the wall (M) and has down-slope speed `v₀ ≥ 0` at the wall point of radial coordinate `r`, where the throat has radius `r_t < r` (so the down-slope distance to the throat is `L = (r − r_t)/sin β`). While sliding, the down-slope acceleration is `a = g(cos β − μ sin β)`; if the speed reaches zero and `a ≤ 0` the mass stays at rest (M).
* `ReachesThroat v₀ a L` (reaching the throat; the speed on arrival is not recorded) means: there is `t ≥ 0` with `v₀ + a t ≥ 0` and `v₀ t + a t²/2 = L` (the speed is affine in `t`, so it is nonnegative on all of `[0,t]`).

## Results

Namespace `Formal.Geometry.FunnelDocking`.

**Main results (capture region).**

6. `reaches_throat_iff` (constant-acceleration kinematics; standard, stated here with both directions): for `v₀ ≥ 0`, `L > 0`, `ReachesThroat v₀ a L ↔ (0 < v₀ ∨ 0 < a) ∧ 0 ≤ v₀² + 2 a L`.
7. `funnel_capture_region` (standard kinematics specialised to the wall; see Novelty): for `g > 0`, `β ∈ (0,π/2)`, `μ > 0`, `r_t < r`, `v₀ ≥ 0`: `ReachesThroat v₀ (slideAcc g β μ) ((r − r_t)/sin β) ↔ (0 < v₀ ∨ tan β < 1/μ) ∧ 0 ≤ v₀² + 2 g (cot β − μ)(r − r_t)`. So when `tan β < 1/μ` every entry point and speed is captured; from rest (`v₀ = 0`) the throat is reached iff `tan β < 1/μ`.
8. `funnel_capture_radius`: if `cot β < μ` (i.e. `tan β > 1/μ`) and `v₀ > 0`: reaches the throat `↔ r − r_t ≤ v₀²/(2 g (μ − cot β))`. Equality is included in the iff. At the boundary the mass comes to rest on the throat edge (this arrival speed is not part of any Lean statement), so counting the boundary as capture is a convention.

**Elementary supporting lemmas (kept from the earlier version).**

1. `friction_jamming_wall`: `g(cos β − μ sin β) > 0 ↔ tan β < 1/μ`, and `g(cos β − μ sin β) ≤ 0 ↔ 1/μ ≤ tan β`.
2. `ballistic_rim_capture`: for `h_d ≤ h_d'`, `v_z, v_r ≥ 0`, `t_fall = (−v_z + √(v_z² + 2 g h_d))/g` satisfies `t_fall ≥ 0`, `g t²/2 + v_z t = h_d`, `t_fall ≤ t_fall'`, and the drift `e_r + v_r t_fall` is monotone in `h_d`.
3. `inelastic_bounce_ceil`: for `0 ≤ e < 1`, `e² E₀ < H_f ↔ e²(2 g h_d + v₀²) < 2 g H_f` with `E₀ = h_d + v₀²/(2g)`, and `E₀ > 0 → e² E₀ < E₀`. This is an algebraic rearrangement; it is not a collision model.
4. `magnetic_pull_in_rad`: `F_fric < C_m/(r² + d₀²) ↔ r² < C_m/F_fric − d₀²` for an assumed force law (`d₀, F_fric > 0`).
5. `funnel_depth_tradeoff`: `tan β < 1/μ → μ R_eff < R_eff/tan β`.

## Proofs

*Result 6.* (⇒) From `v₀ t + a t²/2 = L` one gets `v₀² + 2aL = (v₀ + a t)² ≥ 0`. If `v₀ = 0` and `a ≤ 0`, then `L = a t²/2 ≤ 0`, contradicting `L > 0`. (⇐) If `a = 0` (so `v₀ > 0`) take `t = L/v₀`. If `a ≠ 0` set `D = v₀² + 2aL ≥ 0` and `t = (√D − v₀)/a`. Then `a t = √D − v₀`, so `v₀ + a t = √D ≥ 0` and `v₀ t + a t²/2 = t(√D + v₀)/2 = (D − v₀²)/(2a) = L`. Also `t ≥ 0`: for `a > 0`, `D ≥ v₀²` gives `√D ≥ v₀`; for `a < 0`, `D ≤ v₀²` gives `√D ≤ v₀`.

*Result 7.* By Result 6 with `a = slideAcc g β μ` and `L = (r−r_t)/sin β`: `2aL = 2g(cos β − μ sin β)(r−r_t)/sin β = 2g(cot β − μ)(r−r_t)`, and `a > 0 ↔ tan β < 1/μ` by Result 1.

*Result 8.* `a < 0` and `v₀ > 0` make the first conjunct true; the second is `2g(μ − cot β)(r−r_t) ≤ v₀²`, i.e. the stated bound after dividing by the positive number `2g(μ − cot β)`.

*Results 1-5.* Elementary: `cos β − μ sin β = cos β (1 − μ tan β)`; the quadratic `g t²/2 + v_z t = h_d` has nonnegative root `t_fall`; the other two are rearrangements of inequalities with positive denominators.

## Novelty and prior work

Status: **known**. The main results are constant-acceleration kinematics with a Coulomb-friction threshold: textbook mechanics. The only mildly specific point is that the capture region is written out as a closed-form region in `(r, v₀)` with an explicit statement of the both-directions criterion and the zero-speed boundary case. No claim of priority is made.

* Textbook sources for the standard facts (friction-on-an-incline threshold, constant-acceleration kinematics): any introductory mechanics text, e.g. Kleppner and Kolenkow, *An Introduction to Mechanics* (Cambridge UP, 2010, doi:10.1017/CBO9780511794780), the chapters on Newton's laws with friction and on one-dimensional motion; exact chapter numbers not checked.
* Whitney, "Quasi-Static Assembly of Compliantly Supported Rigid Parts" (J. Dyn. Syst. Meas. Control 104(1):65-77, 1982) treats jamming and wedging in insertion with Coulomb friction; this entry does not formalize that analysis (Whitney's model includes compliance and a two-point contact).
* Search record (2026-12-06): arXiv API queries combining "Coulomb friction", "funnel", "capture", "jamming" and "peg-in-hole", "wedging", "chamfer" returned no matching arXiv entries; Crossref lookup of Whitney 1982; grep of the pinned Mathlib is not applicable (no mechanics library). The search may be incomplete.

## Verification

* Lean: `formal/Formal/Geometry/FunnelDocking.lean`, checked on the verification pod.
* Python (`solved/funnel_docking.py`, `tests/test_funnel_docking.py`): the closed-form `reaches_throat` is compared with a direct evaluation of the sliding position on a rational time grid up to the stopping time (`reaches_throat_bruteforce`; the maximum falls at the grid endpoint, so this checks the closed form against direct evaluation, not an ODE integration; seeded random parameters including `a < 0`, `a = 0`, `a > 0`), exact boundary arrival with zero speed, rest-start cases, invalid inputs, and the capture radius for a concrete wall (`sin β = 4/5`, `cos β = 3/5`). The float checks of Results 1-5 are labelled in the code as sanity checks.

## Scope and limitations

* Not formalized: the speed with which the mass arrives at the throat (in particular zero speed on the boundary).
* Point mass, straight wall, one contact, equal static and kinetic friction, no impact or restitution at the wall entry (the earlier ballistic and bounce lemmas are separate and not composed with the wall model), no rotation, no 3D geometry, no compliance. Not a docking-system or safety claim.
* Results 2-5 are elementary arithmetic about assumed formulas; they are retained as supporting lemmas, not as theorems about a collision or magnetic model.
