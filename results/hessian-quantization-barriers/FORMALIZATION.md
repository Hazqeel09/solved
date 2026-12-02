# Statement Correspondence — `hessian-quantization-barriers`

Formalized in [HessianQuant.lean](../../formal/Formal/Stats/HessianQuant.lean) under namespace `Formal.Stats.HessianQuant`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Diagonal Hessian cap) | `Formal.Stats.HessianQuant.diag_hess_quant_ceil` | $\frac{1}{8}\sum h_i s_i^2$ distortion bound and exact $1/4$-per-bit halving law. |
| Theorem 2 (GPTQ Schur compensation) | `Formal.Stats.HessianQuant.gptq_schur_compensate` | Exact completion of squares, Schur minimum, and strict reduction for $h_{12}\delta_1 \ne 0$. |
| Theorem 3 (AM–GM water-filling) | `Formal.Stats.HessianQuant.bit_alloc_waterfill` | Weighted AM–GM distortion floor $d(\prod D_i)^{1/d} \le \sum D_i$. |
| Theorem 4 (Outlier MSE blow-up) | `Formal.Stats.HessianQuant.outlier_range_blowup` | Exact $M/\sigma$ step and $(M/\sigma)^2 > 1$ MSE inflation identities. |
| Theorem 5 (Group-wise quant drop) | `Formal.Stats.HessianQuant.group_quant_var_drop` | Weak and strict worst-case quantization MSE reduction under group scaling. |
