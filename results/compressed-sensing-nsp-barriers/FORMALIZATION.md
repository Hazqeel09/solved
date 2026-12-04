# Statement Correspondence — `compressed-sensing-nsp-barriers`

Formalized in [SparseNSP.lean](../../formal/Formal/Geometry/SparseNSP.lean) under namespace `Formal.Geometry.SparseNSP`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Exact NSP recovery) | `Formal.Geometry.SparseNSP.nsp_unique_recovery` | Strict $\ell_1$ optimality $\|x\|_1 < \|x + h\|_1$ under strict NSP. |
| Theorem 2 (Robust $\rho$-NSP) | `Formal.Geometry.SparseNSP.robust_nsp_l1_stab` | Exact Cohen-Dahmen-DeVore $\frac{1+\rho}{1-\rho}\cdot 2\|x_{S^c}\|_1$ bound. |
| Theorem 3 ($2s$-RIP sandwich) | `Formal.Geometry.SparseNSP.rip_two_sided_sand` | Injectivity and $[1 - \delta, 1 + \delta]$ energy ratio bounds. |
| Theorem 4 ($\ell_1/\ell_2$ cap) | `Formal.Geometry.SparseNSP.l1_l2_sparsity_cap` | Cauchy-Schwarz sparsity ratio $\|x_S\|_1 \le \sqrt{|S|}\|x_S\|_2$. |
| Theorem 5 ($2s$-spark wall) | `Formal.Geometry.SparseNSP.min_meas_2s_floor` | Constructive kernel collision $u \neq v, Au = Av$. |
