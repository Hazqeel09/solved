# Statement Correspondence — `funnel-docking-capture-barriers`

Formalized in [FunnelDocking.lean](../../formal/Formal/Geometry/FunnelDocking.lean) under namespace `Formal.Geometry.FunnelDocking`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Friction self-jamming) | `Formal.Geometry.FunnelDocking.friction_jamming_wall` | Exact equivalences for downward sliding ($\tan\beta < 1/\mu$) and permanent static jamming ($\tan\beta \ge 1/\mu$). |
| Theorem 2 (Ballistic rim capture) | `Formal.Geometry.FunnelDocking.ballistic_rim_capture` | Nonnegative exact kinematic free-fall time and monotonic radial drift in drop height. |
| Theorem 3 (Inelastic bounce ceiling) | `Formal.Geometry.FunnelDocking.inelastic_bounce_ceil` | Exact rim-containment criterion $e^2(2 g h_d + v_0^2) < 2 g H_f$ and strict energy contraction. |
| Theorem 4 (Magnetic pull-in basin) | `Formal.Geometry.FunnelDocking.magnetic_pull_in_rad` | Exact self-centering basin radius equivalence $r^2 < C_m/F_{\mathrm{fric}} - d_0^2$. |
| Theorem 5 (Minimum funnel depth) | `Formal.Geometry.FunnelDocking.funnel_depth_tradeoff` | Strict minimum depth bound $\mu R_{\mathrm{eff}} < R_{\mathrm{eff}}/\tan\beta$ under anti-jamming. |
