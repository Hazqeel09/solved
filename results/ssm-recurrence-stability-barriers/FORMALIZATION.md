# Statement Correspondence — `ssm-recurrence-stability-barriers`

Formalized in [SSMStability.lean](../../formal/Formal/Physics/SSMStability.lean) under namespace `Formal.Physics.SSMStability`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (ZOH vs. Euler) | `Formal.Physics.SSMStability.zoh_vs_euler_stab` | Unconditional $e^{-\lambda\Delta} \in (0, 1)$ vs. Forward Euler instability for $\lambda\Delta \ge 2$. |
| Theorem 2 (Tustin A-stability) | `Formal.Physics.SSMStability.bilinear_tustin_stab` | Unconditional $|(1 - \lambda\Delta/2)/(1 + \lambda\Delta/2)| < 1$ for all $\lambda, \Delta > 0$. |
| Theorem 3 (BIBO $L^1$ gain) | `Formal.Physics.SSMStability.ssm_bibo_l1_gain` | Finite- and infinite-horizon exact $L^1$ BIBO state envelopes for $|a| < 1$. |
| Theorem 4 (Memory horizon) | `Formal.Physics.SSMStability.ssm_memory_horizon` | Exact $\ln(1/\varepsilon)/\ln(1/a)$ and linearized $\ln(1/\varepsilon)/(1 - a)$ retention ceilings. |
| Theorem 5 (State rank floor) | `Formal.Physics.SSMStability.ssm_state_rank_floor` | Exact squared recall error $L - N$ for $N \le L$ retained orthonormal modes. |
