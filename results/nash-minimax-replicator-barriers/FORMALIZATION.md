# Statement Correspondence — `nash-minimax-replicator-barriers`

Formalized in [NashMinimax.lean](../../formal/Formal/Stats/NashMinimax.lean) under namespace `Formal.Stats.NashMinimax`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Weak minimax) | `Formal.Stats.NashMinimax.weak_minimax_ineq` | Universal $\sup_x \inf_y f \le \inf_y \sup_x f$ bound. |
| Theorem 2 (RPS Nash exploit) | `Formal.Stats.NashMinimax.rps_nash_exploit` | Uniform zero-exploitability Nash vs. pure $-1$ counter-strategies. |
| Theorem 3 (2x2 mixed saddle) | `Formal.Stats.NashMinimax.two_by_two_saddle` | Exact closed-form saddle point $(p^*, q^*, v^*)$ in $(0, 1)^2$. |
| Theorem 4 (Exploitability rigidity) | `Formal.Stats.NashMinimax.nash_exploit_nonneg` | Nonnegativity and zero-iff-Nash equivalence. |
| Theorem 5 (KL-Lyapunov zero) | `Formal.Stats.NashMinimax.kl_lyapunov_zero_sum` | Identical vanishing of interior zero-sum replicator KL drift. |
