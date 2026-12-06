# Statement Correspondence: `james-stein-shrinkage-dominance`

Module: [JamesStein.lean](../../formal/Formal/Stats/JamesStein.lean), namespace `Formal.Stats.JamesStein`, Lean 4.34.1 with Mathlib. Status: supporting lemmas (the unconditional Stein dominance theorem and Baranchik's theorem are not formalized).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1. EB closed form | `Formal.Stats.JamesStein.emp_bayes_opt_shrink` | $\sigma^2>0$: $0<\alpha_*\le1$, $R(\alpha)=R_*+(\sigma^2+d^2)(\alpha-\alpha_*)^2$, $R_*\le R(\alpha)$, $R_*<\sigma^2$ for the explicit function $R$. |
| 1. Gaussian risk | `Formal.Stats.JamesStein.eb_shrink_gaussian_risk` | $\int((1-\alpha)x+\alpha\mu_0-\theta)^2\,d\,\mathrm{gaussianReal}(\theta,v)=(1-\alpha)^2v+\alpha^2(\theta-\mu_0)^2$. |
| 2. Pointwise truncation | `Formal.Stats.JamesStein.truncate_negative_shrinkage_pointwise` | real inner product space, $y\ne0$, $s<0$, $0\le\langle y,\theta\rangle$: $\|0\cdot y-\theta\|^2<\|sy-\theta\|^2$. |
| 3. Stein's lemma | `Formal.Stats.JamesStein.stein_lemma` | $v\ne0$, `HasDerivAt g (g' x) x` for all $x$, Lebesgue integrability of $\varphi g$, $\varphi g'$, $\varphi(x-\theta)g$: $\int(x-\theta)g\,d\mathcal N(\theta,v)=v\int g'\,d\mathcal N(\theta,v)$. |
| 3 (helpers) | `hasDerivAt_gaussianPDFReal`, `gauss_integrable`, `gauss_integrable_sq`, `gauss_centered_mean`, `gauss_centered_var` | density derivative; $\int(x-\theta)=0$, $\int(x-\theta)^2=v$ for `gaussianReal θ v`. |
| 4. Pointwise expansions | `Formal.Stats.JamesStein.js_pointwise`, `js_divergence_pointwise`, `sqn_eq_zero_imp` | the pointwise identities of the proof (valid at $x=0$ with $1/0=0$). |
| 4. Risk identity (conditional) | `Formal.Stats.JamesStein.js_risk_identity` | probability measure $P$ on `Fin d → ℝ`; hypotheses: integrability of $\sum(x_i-\theta_i)^2$ with integral $dv$, integrability of $1/\mathrm{sqn}$, and for each $i$ the Stein identity (with integrability): $\int\|\delta_{JS}-\theta\|^2dP=dv-(d-2)^2v^2\int1/\mathrm{sqn}\,dP$. |
| 4. Dominance (conditional) | `Formal.Stats.JamesStein.js_dominates_mle_of_stein` | same hypotheses, $d\ge3$, $v>0$, $0<\int1/\mathrm{sqn}\,dP$: risk $<dv$. |
| 4. Gaussian specialization | `Formal.Stats.JamesStein.gaussPi_sq_moment`, `gaussPi_ne_zero_pos`, `integral_inv_sqn_pos`, `js_gaussian_dominates_of_stein` | for $P=\bigotimes N(\theta_i,v)$: $\int\|x-\theta\|^2=dv$ (proved); $P(x\ne0)>0$ (proved); the conclusion of `js_risk_identity` and strict dominance for $d\ge3$ **given** integrability of $1/\mathrm{sqn}$ and the per-coordinate Stein identities as hypotheses. |
| 5. Target encoding | `Formal.Stats.JamesStein.target_encode_mse` | $n,\sigma^2,\tau^2,m>0$: $\mathrm{mse}(m_*)=\mathrm{opt}$, $\mathrm{opt}\le\mathrm{mse}(m)$, $\mathrm{opt}<\sigma^2/n$. |
| 6. Pooling | `Formal.Stats.JamesStein.hier_prior_pooling` | $v_p,\sigma^2,n>0$: $0<v_{post}<v_p$, $v_{post}<\sigma^2/n$. |

## Modelling assumptions taken as hypotheses

- In `js_risk_identity`, `js_dominates_mle_of_stein`, `js_gaussian_dominates_of_stein`: the multivariate Stein identity for $g_i(x)=x_i/\|x\|^2$ with the integrability of both sides, and integrability of $1/\|x\|^2$. These are true for the Gaussian but not proved here.
- In `stein_lemma`: the integrability conditions stated above.

## Not formalized

- The multivariate Stein identity for the James-Stein $g$ and $E[1/\|X\|^2]<\infty$ for $d\ge3$ under the Gaussian; hence unconditional dominance of the MLE by James-Stein.
- Baranchik's positive-part theorem (risk comparison). `truncate_negative_shrinkage_pointwise` is only a pointwise statement.
- Stein 1956 inadmissibility; admissibility for $d\le2$; minimaxity; Stein's unbiased risk estimate for general $g$.

## Trust

Checked by the Lean kernel. The axiom audit in [Axioms.lean](../../formal/FormalTests/Axioms.lean) is generated from the catalogue; the theorems above depend only on `propext`, `Classical.choice` and `Quot.sound`.
