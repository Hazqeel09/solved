# Formalization Notes: `delayed-intercept-miss-barriers`

## Lean Module

- **Source:** [`formal/Formal/Physics/DelayIntercept.lean`](../../formal/Formal/Physics/DelayIntercept.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Physics.DelayIntercept.latency_sq_miss_floor` | Irreducible worst-case evasive miss floor $\frac{1}{2} a_e \tau^2$ with exact minimax attainment at $p_{\mathrm{nom}}$. |
| `Formal.Physics.DelayIntercept.actuator_lag_penalty` | Exact first-order actuator-lag displacement deficit strictly in $(0, a_p \tau_a t)$ for all $t > 0$. |
| `Formal.Physics.DelayIntercept.zem_capture_feasible` | Exact ZEM capture feasibility equivalence $\tau_{\mathrm{eff}} \le \sqrt{2(R_{\mathrm{cap}} - m_{\mathrm{noise}})/a_e}$. |
| `Formal.Physics.DelayIntercept.maneuver_ratio_wall` | Indefinite escape for $a_p \le a_e$ vs. exact intercept time $\sqrt{2 d_0 / (a_p - a_e)}$ for $a_p > a_e$. |
| `Formal.Physics.DelayIntercept.ballistic_coast_cutoff` | Exact range threshold $d_0 < V_c \sqrt{2 w_{\mathrm{act}} / a_e}$ where terminal coasting lowers worst-case miss. |

## Reproducibility

```sh
cd formal && lake build Formal.Physics.DelayIntercept FormalTests.Axioms
python3 -m scripts.verify delayed-intercept-miss-barriers
python3 -m unittest tests/test_delayed_intercept.py -v
```
