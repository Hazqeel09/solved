# Statement Correspondence — `pocs-alternating-projection-barriers`

Formalized in [POCSProject.lean](../../formal/Formal/Geometry/POCSProject.lean) under namespace `Formal.Geometry.POCSProject`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Fejér contraction) | `Formal.Geometry.POCSProject.fejer_proj_contraction` | Exact variational Fejér inequality $\|p - y\|^2 + \|x - p\|^2 \le \|x - y\|^2$. |
| Theorem 2 (Friedrichs rate) | `Formal.Geometry.POCSProject.friedrichs_alt_proj` | Geometric rate $c^{2k} e_0$ and strict contraction for $k > 0, e_0 > 0$. |
| Theorem 3 (Infeasible gap) | `Formal.Geometry.POCSProject.infeasible_pocs_gap` | Irreducible $\delta > 0$ residual for disjoint constraint sets. |
| Theorem 4 (Firm non-expansive) | `Formal.Geometry.POCSProject.proj_nonexpansive` | Firm non-expansiveness and 1-Lipschitz projection contraction. |
| Theorem 5 (Relaxed POCS rate) | `Formal.Geometry.POCSProject.relaxed_pocs_rate` | Exact $\omega(2 - \omega) = 1 - (\omega - 1)^2 \le 1$ descent bound. |
