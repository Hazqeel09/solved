# Statement Correspondence — `underactuated-thrust-intercept-barriers`

Formalized in [ThrustIntercept.lean](../../formal/Formal/Physics/ThrustIntercept.lean) under namespace `Formal.Physics.ThrustIntercept`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Thrust–tilt Pareto) | `Formal.Physics.ThrustIntercept.thrust_tilt_pareto` | Climb wall $a_z \le a_{\max} - g$, circle and tilt-cone lateral bounds, and strict monotonic climb–lateral trade-off. |
| Theorem 2 (Attitude slew lag) | `Formal.Physics.ThrustIntercept.slew_miss_penalty` | Positive minimum slew time $2\theta/\omega_{\max}$ and exact quadratic evasive miss inflation. |
| Theorem 3 (Hover-to-sprint TWR) | `Formal.Physics.ThrustIntercept.hover_sprint_twr` | Exact $\sqrt{1 + (a_{xy}/g)^2}$ and $\sec\theta$ minimum thrust-to-weight walls. |
| Theorem 4 (Ceiling suction wall) | `Formal.Physics.ThrustIntercept.ceiling_suction_wall` | Necessary-and-sufficient stick-escape clearance criterion and active-climb runaway upward attraction. |
| Theorem 5 (Tilted inflow cone) | `Formal.Physics.ThrustIntercept.tilted_inflow_cone` | Exact equivalence $V_z \cos\theta + V_x \sin\theta > 0 \iff V_z + V_x \tan\theta > 0$. |
