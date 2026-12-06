# Statement Correspondence: `fano-lecam-minimax-barriers`

Module: [FanoLeCam.lean](../../formal/Formal/Stats/FanoLeCam.lean), namespace `Formal.Stats.FanoLeCam`, Lean 4.34.1 with Mathlib. Imports `Formal.Stats.Divergence` (opened as `Solved.Stats`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1. Le Cam two-point | `Formal.Stats.FanoLeCam.lecam_two_point_lb` | $p,q:\iota\to\mathbb R$ nonnegative, sums 1, $\Delta>0$, $e_0,e_1\ge0$, $e_0+e_1\ge1$ pointwise: $\frac\Delta2(1-\mathrm{TV})\le\max(\Delta\sum pe_0,\Delta\sum qe_1)$. |
| 2. Le Cam with Pinsker | `Formal.Stats.FanoLeCam.lecam_pinsker_kl` | $p,q$ nonnegative on a `Fintype`, sums 1, $p\ne0\Rightarrow q>0$, test $\varphi\in[0,1]$: $1-\sqrt{\mathrm{finKL}(p,q)/2}\le\sum(1-\varphi)p+\sum\varphi q$. Uses `two_mul_finTV_sq_le_finKL` and `le_cam_two_point`. |
| 3. Fano | `Formal.Stats.FanoLeCam.fano_inequality` | $M\ge2$, $p:\mathrm{Fin}\,M\to Y\to\mathbb R$ with $p_i\ge0$, $\sum_yp_i(y)=1$, any $\psi:Y\to\mathrm{Fin}\,M$: $1-(\mathrm{mutualInfo}+\ln2)/\ln M\le\mathrm{avgError}$ where `mutualInfo` $=\frac1M\sum_i\mathrm{finKL}(p_i,\text{mixture})$ and `avgError` $=\frac1M\sum_i\sum_yp_i(y)\mathbf 1[\psi(y)\ne i]$. |
| 3 (helper) | `Formal.Stats.FanoLeCam.binKL_ge_mul_log_sub_log_two` | $0\le a\le1$, $0<b<1$: $a\ln b^{-1}-\ln2\le\mathrm{binKL}(a,b)$. |
| 4. Assouad | `Formal.Stats.FanoLeCam.assouad_hypercube` | $P:(\mathrm{Fin}\,d\to\mathrm{Bool})\to Y\to\mathbb R$ nonnegative with sums 1, $\delta\le1-\mathrm{finTV}(P_\omega,P_{\mathrm{flipAt}\,j\,\omega})$ for all $\omega,j$, any $\psi:Y\to(\mathrm{Fin}\,d\to\mathrm{Bool})$: $\exists\omega,\ \frac d2\delta\le\mathrm{hammingRisk}$. |
| 5. $n$-sample Le Cam | `Formal.Stats.FanoLeCam.lecam_iid_pinsker` | $p,q$ as in 2, test $\varphi$ on $\mathrm{Fin}\,n\to\alpha$: $1-\sqrt{n\,\mathrm{finKL}(p,q)/2}\le\sum(1-\varphi)p^{\otimes n}+\sum\varphi q^{\otimes n}$. Uses `finKL_iid`. |
| 5. Sample wall | `Formal.Stats.FanoLeCam.kl_sample_wall` | Additionally $\kappa,\Delta>0$, $\mathrm{finKL}(p,q)\le\kappa\Delta^2$, type I + type II error sum $\le1/2$ (not each error): $1/(2\kappa\Delta^2)\le n$. |

## Modelling assumptions taken as hypotheses

None beyond the stated mathematical hypotheses (finite spaces, mass functions, absolute continuity $p\ne0\Rightarrow q>0$ where KL is used, the separation $\delta$ in Assouad). Pinsker's inequality, Le Cam's inequality, data processing and KL tensorization are proved theorems of `Divergence.lean`, not hypotheses.

## Not formalized

- Infinite observation spaces; randomized decision rules and estimators in Fano and Assouad.
- The sharper Fano form with $h(P_e)+P_e\ln(M-1)$ and the conditional-entropy form.
- Minimax risk as an infimum-supremum over a parameter space; the statements are lower bounds on the risk of every estimator at some parameter value.
- Pinsker 1964, Fano 1961 and Assouad 1983 are cited, not reproduced.

## Trust

Checked by the Lean kernel. The axiom audit in [Axioms.lean](../../formal/FormalTests/Axioms.lean) is generated from the catalogue; the theorems above depend only on `propext`, `Classical.choice` and `Quot.sound`.
