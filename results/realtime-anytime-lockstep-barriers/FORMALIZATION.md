# Statement Correspondence — `realtime-anytime-lockstep-barriers`

Formalized in [AnytimeLockstep.lean](../../formal/Formal/Physics/AnytimeLockstep.lean) under namespace `Formal.Physics.AnytimeLockstep`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Lockstep grid lag) | `Formal.Physics.AnytimeLockstep.lockstep_grid_lag` | Exact quantization sandwich $t \le \lceil t/\Delta \rceil \Delta < t + \Delta$. |
| Theorem 2 (Anytime optimal stop) | `Formal.Physics.AnytimeLockstep.anytime_opt_stop` | Global Zilberstein stopping time $t^*$ and zero-time cutoff. |
| Theorem 3 (Clamped score Lip) | `Formal.Physics.AnytimeLockstep.clamped_score_lip` | Global $[0, 1]$ bounds and $1/(r - f)$ Lipschitz constant. |
| Theorem 4 (Portfolio swing) | `Formal.Physics.AnytimeLockstep.portfolio_avg_gap` | Exact hidden-task score envelope of width $1 - w$. |
| Theorem 5 (Episode time alloc) | `Formal.Physics.AnytimeLockstep.episode_time_alloc` | Global optimality of proportional allocation $t_i^* = T w_i / W$. |
