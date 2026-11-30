# Formalization Notes: `backbone-kinematics-barriers`

## Lean Module

- **Source:** [`formal/Formal/Geometry/BackboneKin.lean`](../../formal/Formal/Geometry/BackboneKin.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Geometry.BackboneKin.chain_reachability_bounds` | Exact reachability annulus `max_k(2 b_k - ∑ b_i) ≤ ‖∑ v_i‖ ≤ ∑ b_i` for fixed-bond-length chains. |
| `Formal.Geometry.BackboneKin.two_link_cosine_closure` | Exact two-link loop-closure feasibility equivalence `∃ θ ∈ [0, π], R² = b₁² + b₂² - 2 b₁ b₂ cos θ ↔ |b₁ - b₂| ≤ R ≤ b₁ + b₂`. |
| `Formal.Geometry.BackboneKin.fixed_angle_torsion_span` | Exact 3-bond fixed-angle cosine span `R²(φ) = A - B cos φ` with cis minimum and trans maximum. |
| `Formal.Geometry.BackboneKin.discrete_fenchel_closed` | Dimension-free discrete Fenchel total-turning-angle theorem `2π ≤ ∑ arccos ⟪u_i, u_{i+1}⟫` for closed polygonal loops in any real inner-product space. |
| `Formal.Geometry.BackboneKin.torsion_lever_arm_bound` | Exact Rodrigues chord displacement `‖r' - r‖ = 2 ‖r_⊥‖ |sin(Δφ/2)| ≤ ‖r_⊥‖ |Δφ|` under dihedral torsion rotation. |

## Reproducibility

```sh
cd formal && lake build Formal.Geometry.BackboneKin FormalTests.Axioms
python3 -m scripts.verify backbone-kinematics-barriers
python3 -m unittest tests/test_backbone_kinematics.py -v
```
