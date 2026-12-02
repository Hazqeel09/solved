# Formalization Notes: `rotor-inflow-capture-barriers`

## Lean Module

- **Source:** [`formal/Formal/Physics/RotorInflow.lean`](../../formal/Formal/Physics/RotorInflow.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Physics.RotorInflow.actuator_disc_momentum` | Rankine–Froude momentum balance, far-wake area contraction, and exact axial-climb inflow quadratic $v_i(v_i + V_c) = v_h^2$. |
| `Formal.Physics.RotorInflow.stokes_relaxation_envelope` | Exact exponential relaxation and inertial stopping lag $\le \tau_s \|v_0 - u\|$ for a Stokes particle. |
| `Formal.Physics.RotorInflow.slipstream_deflection_wall` | Jet-side non-closing obstruction for $V_a \le v_{\mathrm{jet}}$ and strictly positive Stokes radial deflection under outflow. |
| `Formal.Physics.RotorInflow.upward_suction_magnify` | Strict upper-hemisphere capture magnification $r_{\mathrm{cap}}(V_c) > R$ and exact climb-speed monotonicity. |
| `Formal.Physics.RotorInflow.bluff_body_offset_dom` | 3D spherical bluff-body streamline radial deflection and off-center inflow velocity dominance. |

## Reproducibility

```sh
cd formal && lake build Formal.Physics.RotorInflow FormalTests.Axioms
python3 -m scripts.verify rotor-inflow-capture-barriers
python3 -m unittest tests/test_rotor_inflow.py -v
```
