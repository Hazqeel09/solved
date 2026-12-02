# Statement Correspondence — `assignment-occlusion-barriers`

Formalized in [AssignOcclusion.lean](../../formal/Formal/Stats/AssignOcclusion.lean) under namespace `Formal.Stats.AssignOcclusion`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 ($2 \times 2$ Hungarian margin) | `Formal.Stats.AssignOcclusion.hungarian_zero_swap` | Strict zero-swap margin $\|x_1 - x_2\| > 2r$ in any inner product space and exact $2r$ tie witness on $\mathbb{R}$. |
| Theorem 2 (Swap Chernoff bound) | `Formal.Stats.AssignOcclusion.gaussian_swap_bound` | Exact equivalence $\frac{1}{2}e^{-\Delta^2/(8\sigma^2)} \le \delta \iff \sqrt{8\ln(1/(2\delta))} \le \Delta/\sigma$. |
| Theorem 3 (Spectral collision rescue) | `Formal.Stats.AssignOcclusion.spectral_collision_sep` | Universal positive joint Mahalanobis floor $\Delta_f/\sigma_f$ and exact value at $\Delta = 0$. |
| Theorem 4 (Safe occlusion horizon) | `Formal.Stats.AssignOcclusion.safe_occlusion_kmax` | Exact equivalence $\kappa\sqrt{P_0 + k Q} \le R_{\mathrm{cap}} \iff k \le ((R_{\mathrm{cap}}/\kappa)^2 - P_0)/Q$. |
| Theorem 5 (Abort optimality) | `Formal.Stats.AssignOcclusion.occlusion_abort_opt` | Strict positive cost penalty of blind continuation whenever $k_{\max} < k_{\mathrm{go}}$. |
