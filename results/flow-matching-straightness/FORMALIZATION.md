# Statement Correspondence — `flow-matching-straightness`

Formalized in [FlowMatching.lean](../../formal/Formal/Physics/FlowMatching.lean) under namespace `Formal.Physics.FlowMatching`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Benamou–Brenier action) | `Formal.Physics.FlowMatching.benamou_brenier_action` | Exact discrete kinetic action identity and $\|D\|^2$ straightness floor. |
| Theorem 2 (Rectified flow drop) | `Formal.Physics.FlowMatching.rectified_flow_drop` | Conditional-mean orthogonal projection identity reducing kinetic energy. |
| Theorem 3 (Euler straightness) | `Formal.Physics.FlowMatching.euler_straight_exact` | 1-step vs. $N$-step Euler error ceiling and zero-error straightness. |
| Theorem 4 (Monotone OT coupling) | `Formal.Physics.FlowMatching.ot_monotone_coupling` | Exact 1D crossing penalty $2(x_1 - x_0)(y_1 - y_0) > 0$. |
| Theorem 5 (CFM–FM equivalence) | `Formal.Physics.FlowMatching.cfm_fm_obj_equiv` | Exact quadratic decomposition proving shared minimizer $u^* = \bar v$. |
