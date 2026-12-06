# Steric packing: radius-of-gyration floor, excluded-volume wall, Lennard-Jones minimum, clash repair, cosine and simplex ceilings

## Setting

- `E` a real inner product space (finite-dimensional for the measure statements). Points `x_i ∈ E`, `d_min ≥ 0` a clearance.
- Radius of gyration: `R_g² = (1/N) Σ_i ‖x_i − x̄‖²`, `x̄ = (1/N) Σ x_i`.
- Packing: open balls of radius `r > 0` around centres `x_i` with `‖x_i‖ ≤ R`; the centres are pairwise at distance `≥ 2r`. `d = dim E`, additive Haar measure `μ`.
- Lennard-Jones: `V(ρ) = 4ε((σ/ρ)¹² − (σ/ρ)⁶)`, `ε, σ, ρ > 0`.
- Overlap: `‖x₁ − x₂‖ = d_min − δ`, `δ > 0`; a repair is any `y₁, y₂` with `‖y₁ − y₂‖ ≥ d_min`.

## Results

1. `clash_free_rg_lower_floor`: for `N ≥ 1`, `R_g² = (1/(2N²)) Σ_{i,j} ‖x_i − x_j‖²`, and if `‖x_i − x_j‖ ≥ d_min` for `i ≠ j` then `R_g² ≥ ((N−1)/(2N)) d_min²`. `clash_free_rg_floor_attained`: the explicit regular-simplex points `simplexPoint N d_min i = (d_min/√2) e_i ∈ ℝ^N` have all pairwise distances `d_min` and `R_g² = ((N−1)/(2N)) d_min²` (so the floor is attained in `ℝ^N`, for every `N ≥ 1` and `d_min ≥ 0`; in a fixed dimension `D` a regular simplex has only `D+1` vertices, so the floor is not attained by this construction for `N > D+1`).
2. `excluded_volume_packing`: for `N` centres with `‖x_i‖ ≤ R`, pairwise distance `≥ 2r`, `r > 0`, `R ≥ 0`: `N r^d ≤ (R+r)^d`. `excluded_volume_radius_wall`: if `N r^d ≤ (R+r)^d` (`d ≥ 1`) then `r(N^{1/d} − 1) ≤ R`. `excluded_volume_radius_wall_geom`: the composition. Attainment of this bound is not claimed.
3. `lennard_jones_global_min`: `V(ρ) ≥ −ε` with `V(ρ) = −ε ⇔ ρ⁶ = 2σ⁶`; `V(σ) = 0`; `V(ρ) > 0` for `ρ < σ`.
4. `clash_repair_displacement`: any repair has `‖y₁−x₁‖² + ‖y₂−x₂‖² ≥ δ²/2`. `clash_repair_attained`: if `‖x₁ − x₂‖ = d_min − δ > 0`, the explicit repair `repairY₁, repairY₂` (move `x₁` by `+δ/2`, `x₂` by `−δ/2` along `(x₁−x₂)/‖x₁−x₂‖`) satisfies `‖y₁−y₂‖ = d_min` and squared displacement `= δ²/2`.
5. `coordination_angle_ceiling`: (a) if `‖u₁‖ = ‖u₂‖ = R > 0`, `d_min ≥ 0`, `‖u₁−u₂‖ ≥ d_min` then `⟨u₁,u₂⟩/R² ≤ 1 − d_min²/(2R²)`; (b) if `e : Fin M → E` are unit vectors with `⟨e_i,e_j⟩ ≤ −α < 0` for `i ≠ j` then `M ≤ 1 + 1/α` (simplex bound; Rankin 1955 treats spherical caps and this inner-product form is the standard simplex bound).

## Proofs

1. Expanding `‖x_i − x_j‖² = ‖y_i‖² − 2⟨y_i,y_j⟩ + ‖y_j‖²` with `y = x − x̄`, `Σ y_i = 0`, gives `Σ_{i,j} ‖x_i−x_j‖² = 2N Σ ‖y_i‖²`. Each row has `N−1` terms `≥ d_min²`, so the sum is `≥ N(N−1)d_min²`. For the simplex, `‖x_i − x_j‖² = 2 (d_min²/2) = d_min²` for `i ≠ j`, so the double sum is `N(N−1)d_min²` and the identity gives equality.
2. Open balls `B(x_i, r)` are pairwise disjoint (`ball_disjoint_ball`) and contained in `B(0, R+r)`. Haar measure scales as `μ(B(x,s)) = s^d μ(B(0,1))` with `0 < μ(B(0,1)) < ∞`. Additivity gives `N r^d μ(B₁) ≤ (R+r)^d μ(B₁)`. Then `((R+r)/r)^d ≥ N`, take the `1/d`-th power.
3. With `u = (σ/ρ)⁶`, `V + ε = 4ε(u − ½)² ≥ 0`, zero iff `u = ½` iff `ρ⁶ = 2σ⁶`. For `ρ < σ`, `u > 1` and `V = 4ε u(u−1) > 0`.
4. Triangle inequality `‖y₁−y₂‖ ≤ ‖y₁−x₁‖ + ‖x₁−x₂‖ + ‖y₂−x₂‖` gives `a + b ≥ δ`, and `a² + b² ≥ (a+b)²/2 ≥ δ²/2`. For the repair, `y₁ − y₂ = (‖x₁−x₂‖ + δ)u` with `‖u‖ = 1`, and each displacement has norm `δ/2`.
5. (a) `‖u₁−u₂‖² = 2R² − 2⟨u₁,u₂⟩ ≥ d_min²`. (b) `0 ≤ ‖Σ e_i‖² = Σ_{i,j}⟨e_i,e_j⟩ ≤ M(1 − (M−1)α)`, so `(M−1)α ≤ 1`.

## Novelty and prior work

All results are elementary or classical: Lennard-Jones (Jones 1924, *Proc. R. Soc. A* 106:463–477, the 12-6 form), Rankin (1955, *Proc. Glasgow Math. Assoc.* 2:139–144; the simplex bound for spherical codes),  the parallel-axis/pairwise identity for the radius of gyration, and the volume argument for packings. Novelty `known`. Search record (2026-12-06): a grep of Mathlib found no Lennard-Jones or packing-wall theorems; a GitHub code search returned no hits; the search may be incomplete. This entry does not claim new mathematics. Corrections from the earlier version: the clash-repair attainment and the "unique" Lennard-Jones minimum were asserted in prose; attainment is now `clash_repair_attained`, and the excluded-volume inequality, previously a hypothesis, is derived from disjoint balls.

## Verification

Lean module `formal/Formal/Geometry/StericPack.lean`. `tests/test_steric_packing.py` uses independent oracles: random integer point clouds checked against the exactly computed minimum distance (floor holds, `Fraction`); standard basis vectors attain the floor; explicit 1D packings and random sequential packing in a disc for the volume wall; an exact rational scan of `V` and a `sympy` solve of `V = −ε`; a grid minimisation of the repair cost in 1D and random 2D repairs; all 12 integer points on `x²+y²=25` for the cosine identity; the simplex Gram matrix for the Rankin ceiling.

## Scope and limitations

- Attainment of the Rankin bound `M = 1 + 1/α` by the regular simplex is classical but not formalized; only the upper bound is proved. The excluded-volume bound `r(N^{1/d} − 1) ≤ R` is an inequality (not generally attained); `δ²/2` attainment excludes the coincident case `x₁ = x₂`.
- `clash_free_rg_floor_attained` realises the floor in dimension `N` only; for `N > D+1` points in `ℝ^D` the floor is not claimed to be attained.
- No physical or application claims about molecular systems are made.
