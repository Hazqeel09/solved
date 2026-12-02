# Statement Correspondence — `lyapunov-stability-control`

Formalized in [LyapunovCtrl.lean](../../formal/Formal/Physics/LyapunovCtrl.lean) under namespace `Formal.Physics.LyapunovCtrl`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) with only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Lyapunov contraction) | `Formal.Physics.LyapunovCtrl.lyapunov_exp_contract` | Strict contraction factor $1 - \alpha < 1$, geometric bound $V(k) \le (1-\alpha)^k V(0)$, and exponential bound $V(k) \le e^{-\alpha k} V(0)$. |
| Theorem 2 (ISS disturbance tube) | `Formal.Physics.LyapunovCtrl.iss_disturbance_tube` | Exact excess contraction, closed-form trajectory tube $V(k) \le R + \rho^k(V(0) - R)$, and positive invariance of $\{V \le R\}$. |
| Theorem 3 (LQR Bellman & Riccati) | `Formal.Physics.LyapunovCtrl.lqr_bellman_riccati_opt` | Exact completion-of-squares Bellman identity, global optimality of $u^* = -K^* x$, and nonnegative Riccati update $p^+$. |
| Theorem 4 (Actuator saturation wall) | `Formal.Physics.LyapunovCtrl.actuator_sat_roa_wall` | Positivity of escape radius $R = u_{\max}/(a - 1)$, exponential lower bound $R + a^k \delta \le |x_k|$, and strict divergence $|x_k| < |x_{k+1}|$ under all bounded controls. |
| Theorem 5 (Deadzone chatter wall) | `Formal.Physics.LyapunovCtrl.deadzone_chatter_bound` | Exact boundary equivalence $|\varepsilon - \eta| \le \varepsilon \iff \eta \le 2\varepsilon$, interior preservation for $\eta \le \varepsilon$, and strict overshoot $\varepsilon - \eta < -\varepsilon$ for $\eta > 2\varepsilon$. |
