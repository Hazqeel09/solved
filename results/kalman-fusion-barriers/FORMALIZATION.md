# Formalization Notes: `kalman-fusion-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/KalmanFusion.lean`](../../formal/Formal/Stats/KalmanFusion.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.KalmanFusion.kalman_gain_opt_var` | Exact quadratic optimality of Kalman gain $K^* = P / (P + R)$ and strict variance reduction below $\min(P, R)$. |
| `Formal.Stats.KalmanFusion.dare_steady_state_exact` | Exact closed-form scalar DARE fixed point $P^*$ and steady-state posterior bounds $0 < P^* - Q < R$. |
| `Formal.Stats.KalmanFusion.info_form_sensor_fusion` | Multi-sensor information-form precision additivity and strict variance dominance over every individual sensor. |
| `Formal.Stats.KalmanFusion.delayed_meas_inflation` | Exact linear prediction-variance inflation $(d_2 - d_1) Q$ under unmeasured delay steps. |
| `Formal.Stats.KalmanFusion.nis_mahalanobis_gate` | Exact state-update identity $(\Delta\hat{x})^2 = (P^2 / S)\,\mathrm{NIS}$. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.KalmanFusion FormalTests.Axioms
python3 -m scripts.verify kalman-fusion-barriers
python3 -m unittest tests/test_kalman_fusion.py -v
```
