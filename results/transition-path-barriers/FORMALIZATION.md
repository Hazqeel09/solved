# Formalization Notes: `transition-path-barriers`

## Lean Module

- **Source:** [`formal/Formal/Physics/TransitionPath.lean`](../../formal/Formal/Physics/TransitionPath.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Physics.TransitionPath.committor_dirichlet_min` | Exact Pythagorean Dirichlet variational principle `E(q) = E(q*) + E(q - q*) ≥ E(q*)` for the harmonic committor on reversible networks. |
| `Formal.Physics.TransitionPath.thomson_dual_flux_lower` | Exact Thomson dual variational lower bound `1 ≤ E(q) * D(f)` for any divergence-free unit `A → B` flow `f`. |
| `Formal.Physics.TransitionPath.cutset_conductance_upper` | Exact cut-set bottleneck upper bound `E(q*) ≤ ∑_{i ∈ S, j ∉ S} c i j` for any `A–B` separating cut `S`. |
| `Formal.Physics.TransitionPath.committor_max_principle` | Exact `[0, 1]` clamping invariance `E(clamp(q*)) = E(q*)` and zero energy discrepancy `E(clamp(q*) - q*) = 0`. |
| `Formal.Physics.TransitionPath.remd_acceptance_ceiling` | Exact universal Bhattacharyya bound `min 1 (exp x) ≤ exp (x/2)` and sub-Gaussian REMD swap acceptance ceiling `exp(-Δβ Δμ / 2 + Δβ² v / 8)`. |

## Reproducibility

```sh
cd formal && lake build Formal.Physics.TransitionPath FormalTests.Axioms
python3 -m scripts.verify transition-path-barriers
python3 -m unittest tests/test_transition_path.py -v
```
