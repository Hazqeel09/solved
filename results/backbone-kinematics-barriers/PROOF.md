# Fixed-bond-length chains: reachability bounds, two-link closure, three-bond span, discrete Fenchel theorem

## Setting

`E` is a real inner-product space (normed group where stated). A chain is a family
`v_1, ..., v_n ∈ E` of bond vectors with bond lengths `b_i = ‖v_i‖`; `R = ‖Σ v_i‖` is the
end-to-end distance. Angles are in radians. Everything here is classical elementary geometry
(triangle inequality, law of cosines, Fenchel's theorem, the chord of a circular arc); the entry
is a formalization.

## Results

1. (Necessary bounds; triangle inequality.) In any normed group, for all `v : Fin n → E`:
   `‖Σ v_i‖ ≤ Σ ‖v_i‖`, and for every `k`: `2‖v_k‖ − Σ ‖v_i‖ ≤ ‖Σ v_i‖`. In particular a closed
   chain (`R = 0`) requires `max_k b_k ≤ (1/2) Σ b_i`.
   `Formal.Geometry.BackboneKin.chain_reachability_bounds`.
2. (Endpoints.) If `E` has a unit vector `e` and `b_i ≥ 0`, there is a chain with `‖v_i‖ = b_i`
   and `R = Σ b_i`, so the upper bound is always attained; and if `b_k ≥ Σ_{i≠k} b_i`, a chain with
   `‖v_i‖ = b_i` and `R = 2 b_k − Σ b_i`, so the lower bound of Result 1 is attained exactly when
   some bond dominates (`b_k ≥ Σ_{i≠k} b_i`). When no bond dominates, `2 b_k − Σ b_i < 0` and is not
   attained; the true minimum is then `0` (classical; not formalized), as is every intermediate
   value in dimension at least 2.
   `Formal.Geometry.BackboneKin.chain_reachability_endpoints`.
3. (Law of cosines closure; Euclid, Prop. II.12-13.) For `b₁, b₂ > 0`, `R ≥ 0`:
   `∃ θ ∈ [0, π], R² = b₁² + b₂² − 2 b₁ b₂ cos θ` iff `|b₁ − b₂| ≤ R ≤ b₁ + b₂`.
   `Formal.Geometry.BackboneKin.two_link_cosine_closure`.
4. (Three-bond chain with fixed turning angles.) For `b₁, b₃ ≥ 0`, `b₂` real, `θ₁, θ₂ ∈ [0, π]`,
   with bond vectors in the central-bond frame
   `v₁ = (−b₁ sin θ₁, 0, b₁ cos θ₁)`, `v₂ = (0, 0, b₂)`,
   `v₃ = (b₃ sin θ₂ cos φ, b₃ sin θ₂ sin φ, b₃ cos θ₂)` (definition `threeBondSqDist`, `φ` the
   dihedral): `R²(φ) = A − B cos φ` with `B = 2 b₁ b₃ sin θ₁ sin θ₂ ≥ 0`,
   `A = (b₁ sin θ₁)² + (b₃ sin θ₂)² + (b₁ cos θ₁ + b₂ + b₃ cos θ₂)²`; hence
   `R²(0) ≤ R²(φ) ≤ R²(π)` for all `φ`. The result is about this explicit parametrisation.
   `Formal.Geometry.BackboneKin.fixed_angle_torsion_span`.
5. (Discrete Fenchel theorem; Fenchel 1929 for smooth curves in R³, Milnor 1950 for polygons in
   Euclidean space.) Let `n ≥ 2`, `b_i > 0`, `‖u_i‖ = 1`, `Σ b_i u_i = 0` in a real
   inner-product space (any dimension). Then `Σ_{i mod n} arccos⟨u_i, u_{i+1}⟩ ≥ 2π`.
   `Formal.Geometry.BackboneKin.discrete_fenchel_closed`.
6. (Chord of a planar rotation.) If `⟨r_⊥, e⟩ = 0` and `‖e‖ = ‖r_⊥‖`, and
   `r = r_∥ + r_⊥`, `r' = r_∥ + cos Δφ · r_⊥ + sin Δφ · e`, then
   `‖r' − r‖ = 2‖r_⊥‖ |sin(Δφ/2)| ≤ ‖r_⊥‖ |Δφ|`. In `R³`, `e = a × r_⊥` with unit axis `a` gives
   Rodrigues' rotation of `r` about `a` by `Δφ`; the Lean statement takes `e` as a hypothesis-defined
   vector, not the cross product.
   `Formal.Geometry.BackboneKin.torsion_lever_arm_bound`.

## Proofs

**1.** `‖Σ v_i‖ ≤ Σ ‖v_i‖` is the triangle inequality. For the second, `v_k = Σ v_i − Σ_{i≠k} v_i`,
so `‖v_k‖ ≤ R + Σ_{i≠k} ‖v_i‖`, i.e. `2‖v_k‖ − Σ ‖v_i‖ ≤ R`.

**2.** Take `v_i = b_i e`; then `Σ v_i = (Σ b_i) e` has norm `Σ b_i`. For the second take
`v_k = b_k e` and `v_i = −b_i e` for `i ≠ k`; then `Σ v_i = (b_k − Σ_{i≠k} b_i) e`, whose norm is
`b_k − Σ_{i≠k} b_i = 2 b_k − Σ b_i` because that number is `≥ 0`.

**3.** If `R² = b₁² + b₂² − 2b₁b₂ cos θ` then `cos θ ∈ [−1, 1]` gives `(b₁ − b₂)² ≤ R² ≤ (b₁ + b₂)²`,
and `R ≥ 0` gives the displayed bounds. Conversely put `c = (b₁² + b₂² − R²)/(2 b₁ b₂)`; the bounds
give `c ∈ [−1, 1]` and `θ = arccos c ∈ [0, π]` works.

**4.** Expand `|v₁ + v₂ + v₃|²` componentwise: the `x`- and `y`-components give
`(b₃ s₂ cos φ − b₁ s₁)² + (b₃ s₂ sin φ)² = (b₁ s₁)² + (b₃ s₂)² − 2 b₁ b₃ s₁ s₂ cos φ`
by `cos² + sin² = 1`; the `z`-component is `φ`-independent. Since `sin θ_k ≥ 0` on `[0, π]`,
`B ≥ 0`, and `−1 ≤ cos φ ≤ 1` gives `A − B ≤ R² ≤ A + B`, with equality at `φ = 0, π`.

**5.** Write `θ(a, b) = arccos⟨a, b⟩` on the unit sphere. Cauchy-Schwarz on the components
orthogonal to `b` gives the spherical triangle inequality `θ(a, c) ≤ θ(a, b) + θ(b, c)`. Suppose
`L = Σ θ(u_i, u_{i+1}) < 2π`; choose `k` with partial sums `S_k ≤ L/2 ≤ S_{k+1}` and the step
`α = θ(u_k, u_{k+1}) < π` (otherwise the complementary arc has length `≥ π`, contradicting
`L < 2π`). The point `p = (sin(α − δ) u_k + sin δ · u_{k+1})/sin α`, `δ = L/2 − S_k`, is a unit
vector with `θ(u_k, p) = δ`, `θ(p, u_{k+1}) = α − δ`. By the triangle inequality along the half
loop containing `u_i`, `θ(u_0, u_i) + θ(u_i, p) ≤ L/2 < π`, hence
`⟨u_i, u_0 + p⟩ = 2 cos((θ₁+θ₂)/2) cos((θ₁−θ₂)/2) > 0` for every `i`. But
`0 = ⟨Σ b_i u_i, u_0 + p⟩ = Σ b_i ⟨u_i, u_0 + p⟩ > 0`, a contradiction. (This is the
argument of the Lean proof; Fenchel's original uses the tangent indicatrix not lying in an open
hemisphere, Milnor 1950 for polygons.)

**6.** `r' − r = (cos Δφ − 1) r_⊥ + sin Δφ · e`; by orthogonality and `‖e‖ = ‖r_⊥‖`,
`‖r' − r‖² = ‖r_⊥‖²((cos Δφ − 1)² + sin² Δφ) = 4 ‖r_⊥‖² sin²(Δφ/2)`. Then `|sin x| ≤ |x|`.

## Novelty and prior work

Known: the triangle-inequality bounds; the law of cosines; the torsion-angle parametrisation of
chain closure (Coutsias, Seok, Jacobson and Dill 2004, doi:10.1002/jcc.10416); Fenchel 1929,
doi:10.1007/BF01454836 for the total-curvature theorem, Milnor 1950, doi:10.2307/1969467 (total
curvature of knots, includes the polygonal case); Rodrigues' rotation formula. Nothing here is
claimed new. The dimension-free Fenchel proof for an arbitrary real inner-product space is a
direct transcription of the standard hemisphere argument and is recorded as known.

## Verification

`formal/Formal/Geometry/BackboneKin.lean`, see `FORMALIZATION.md`. Python (`solved/backbone_kinematics.py`,
`tests/test_backbone_kinematics.py`): exact `Fraction` checks of the interval and of the three-bond
formula; independent oracles: a planar angle-grid enumeration of end-to-end distances from
coordinates, collinear extremal chains, random integer 3D chains, three-bond distance from
explicit coordinates at 24 dihedral angles, random closed polygons in dimensions 2 to 4 (fixed
seeds, float sanity checks with tolerance, not certificates) including the equality case for
regular planar polygons and the 2-gon, and the chord against an explicit rotation.

## Scope and limitations

Not claimed: that all intermediate end-to-end distances are attained, or that the true minimum is
`0` when no bond dominates (Result 2 covers the upper bound and the dominant-bond lower bound only); any statement about proteins or robotics; hypotheses of Result 6 are those stated
(no cross-product construction).
