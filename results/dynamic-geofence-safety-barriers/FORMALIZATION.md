# Formalization Notes: `dynamic-geofence-safety-barriers`

## Lean Module

- **Source:** [`formal/Formal/Geometry/GeofenceCBF.lean`](../../formal/Formal/Geometry/GeofenceCBF.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Geometry.GeofenceCBF.min_standoff_radius_exact` | Sharp closed-form minimum standoff radius, adversarial sharpness, and strict braking-degradation monotonicity. |
| `Formal.Geometry.GeofenceCBF.discrete_cbf_invariance` | Discrete-time Zeroing CBF forward invariance for $\alpha \in [0, 1]$ and sharp single-step violation for $\alpha > 1$. |
| `Formal.Geometry.GeofenceCBF.intersample_safety_gap` | Endpoint barrier margin $M \Delta t / 2$ guaranteeing continuous inter-sample safety across $[t_0, t_0 + \Delta t]$. |
| `Formal.Geometry.GeofenceCBF.cbf_qp_min_norm_filter` | Closed-form CBF-QP minimum-norm safety projection with exact Pythagorean global optimality. |
| `Formal.Geometry.GeofenceCBF.minkowski_hull_margin` | Exact Minkowski hull inflation guarantee under bounded obstacle localization error $\varepsilon_h$. |

## Reproducibility

```sh
cd formal && lake build Formal.Geometry.GeofenceCBF FormalTests.Axioms
python3 -m scripts.verify dynamic-geofence-safety-barriers
python3 -m unittest tests/test_geofence_cbf.py -v
```
