# Statement Correspondence — `smooth-pl-nesterov-barriers`

Formalized in [SmoothPLOpt.lean](../../formal/Formal/Stats/SmoothPLOpt.lean) under namespace `Formal.Stats.SmoothPLOpt`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Smooth descent opt) | `Formal.Stats.SmoothPLOpt.smooth_descent_opt` | Completing-the-square optimality of step size $\eta^* = 1/L$. |
| Theorem 2 (PL convergence) | `Formal.Stats.SmoothPLOpt.pl_geom_convergence` | Geometric $(1 - \mu/L)^k$ and exponential $e^{-k\mu/L}$ convergence. |
| Theorem 3 (Quadratic instability) | `Formal.Stats.SmoothPLOpt.quad_step_instab` | Exact $|1 - \eta L| < 1 \iff 0 < \eta < 2/L$ stability boundary. |
| Theorem 4 (Iteration floor) | `Formal.Stats.SmoothPLOpt.cond_iter_floor` | Exact $\kappa \ln(1/\varepsilon)$ iteration threshold. |
| Theorem 5 (Nesterov rate) | `Formal.Stats.SmoothPLOpt.nesterov_accel_rate` | Strict dominance of $(\sqrt{\kappa}-1)/(\sqrt{\kappa}+1)$ over $(\kappa-1)/(\kappa+1)$. |
