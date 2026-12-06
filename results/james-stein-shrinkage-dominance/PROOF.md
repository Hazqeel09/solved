# Gaussian Shrinkage: Stein's Lemma, the James-Stein Risk Identity, and Scalar Empirical-Bayes Closed Forms

## Setting

Gaussian location model: $X\sim N(\theta,vI_d)$, $v>0$, squared-error loss $\|\delta(X)-\theta\|^2$ and risk $R(\theta,\delta)=E\|\delta(X)-\theta\|^2$. The maximum-likelihood estimator $X$ has risk $dv$. The James-Stein estimator is $\delta_{JS}(x)=(1-\frac{(d-2)v}{\|x\|^2})x$, with the Lean convention $1/0=0$ at $x=0$. In Lean, $\mathbb R^d$ is `Fin d → ℝ` with the product measure $\bigotimes_iN(\theta_i,v)$ (`gaussPi`). $\varphi$ denotes the density of $N(\theta,v)$. Scalar results use real parameters with the stated positivity hypotheses.

**Modelling assumptions taken as hypotheses (Result 4 only):** the multivariate Stein identity for $g_i(x)=x_i/\|x\|^2$ (with the integrability of the quantities in it) and integrability of $1/\|X\|^2$ are hypotheses of the Lean theorems `js_risk_identity` and `js_gaussian_dominates_of_stein`. They are true for the Gaussian (Stein 1981) but are **not proved here**. Hence unconditional Stein dominance is not formalized.

## Results

1. **Closed-form EB shrinkage** (Efron and Morris 1975). For $\sigma^2>0$ and $d_0=\theta-\mu_0$, $R(\alpha)=(1-\alpha)^2\sigma^2+\alpha^2d_0^2=R_*+(\sigma^2+d_0^2)(\alpha-\alpha_*)^2$ with $\alpha_*=\sigma^2/(\sigma^2+d_0^2)\in(0,1]$ and $R_*=\sigma^2d_0^2/(\sigma^2+d_0^2)<\sigma^2$. Lean: `Formal.Stats.JamesStein.emp_bayes_opt_shrink`. **Link to the estimator:** for $X\sim N(\theta,v)$, $E((1-\alpha)X+\alpha\mu_0-\theta)^2=(1-\alpha)^2v+\alpha^2(\theta-\mu_0)^2$, i.e. $R(\alpha)$ above is the actual risk. Lean: `Formal.Stats.JamesStein.eb_shrink_gaussian_risk`.
2. **Pointwise truncation** (a pointwise fact behind positive-part estimators; *not* Baranchik's theorem). In a real inner product space, if $s<0$, $y\ne0$, $\langle y,\theta\rangle\ge0$, then $\|0\cdot y-\theta\|^2<\|sy-\theta\|^2$. Lean: `Formal.Stats.JamesStein.truncate_negative_shrinkage_pointwise`. The hypothesis $\langle y,\theta\rangle\ge0$ cannot be dropped (for $y=1,\theta=-1,s=-1$ the opposite holds).
3. **Stein's lemma** (Stein 1981). Let $v>0$, $g$ differentiable everywhere with derivative $g'$, and $\varphi g$, $\varphi g'$, $\varphi(x-\theta)g$ Lebesgue-integrable. Then $E[(X-\theta)g(X)]=v\,E[g'(X)]$. Lean: `Formal.Stats.JamesStein.stein_lemma`.
4. **James-Stein risk identity, conditional** (James and Stein 1961; Stein 1981). Let $P$ be a probability measure on $\mathbb R^d$ with $E_P\|X-\theta\|^2=dv$ (integrable), $E_P[1/\|X\|^2]<\infty$, and for each $i$ the Stein identity $E[(X_i-\theta_i)X_i/\|X\|^2]=v\,E[1/\|X\|^2-2X_i^2/\|X\|^4]$ (integrable). Then $E\|\delta_{JS}(X)-\theta\|^2=dv-(d-2)^2v^2E[1/\|X\|^2]$. If also $d\ge3$ and $E[1/\|X\|^2]>0$, the risk is strictly below $dv$. For $P=\bigotimes N(\theta_i,v)$ the hypotheses $E\|X-\theta\|^2=dv$ and $P(X\ne0)>0$ are *proved*, leaving only the Stein identity and integrability of $1/\|X\|^2$ as hypotheses. For $d=2$ the case is trivial because $\delta_{JS}=X$; it is not an instance of this result (there $E[1/\|X\|^2]=\infty$). Lean: `Formal.Stats.JamesStein.js_risk_identity`, `js_dominates_mle_of_stein`, `gaussPi_sq_moment`, `gaussPi_ne_zero_pos`, `integral_inv_sqn_pos`, `js_gaussian_dominates_of_stein`.
5. **Smoothed target encoding** (scalar). For $n,\sigma^2,\tau^2,m>0$: $\mathrm{mse}(m)=(\frac n{n+m})^2\frac{\sigma^2}n+(\frac m{n+m})^2\tau^2\ge\frac{\sigma^2\tau^2}{n\tau^2+\sigma^2}$ with equality at $m_*=\sigma^2/\tau^2$, and the minimum is $<\sigma^2/n$. Lean: `Formal.Stats.JamesStein.target_encode_mse`.
6. **Hierarchical precision pooling** (scalar). For $v_p,\sigma^2,n>0$, $v_{post}=1/(1/v_p+n/\sigma^2)$ satisfies $0<v_{post}<v_p$ and $v_{post}<\sigma^2/n$. Lean: `Formal.Stats.JamesStein.hier_prior_pooling`.

## Proofs

**1.** Complete the square: $(1-\alpha)^2\sigma^2+\alpha^2d_0^2=R_*+(\sigma^2+d_0^2)(\alpha-\alpha_*)^2$. For the Gaussian risk, $(1-\alpha)x+\alpha\mu_0-\theta=(1-\alpha)(x-\theta)+\alpha(\mu_0-\theta)$; use $E(X-\theta)=0$, $E(X-\theta)^2=v$ (Mathlib: mean and variance of `gaussianReal`).

**2.** $\|sy-\theta\|^2=s^2\|y\|^2-2s\langle y,\theta\rangle+\|\theta\|^2$ and $-2s\langle y,\theta\rangle\ge0$, $s^2\|y\|^2>0$.

**3.** $\varphi'(x)=-\frac{x-\theta}v\varphi(x)$. Integration by parts on $\mathbb R$ (Mathlib `integral_mul_deriv_eq_deriv_mul_of_integrable`, which needs only integrability of $g\varphi'$, $g'\varphi$, $g\varphi$) gives $\int g\varphi'=-\int g'\varphi$, i.e. $-\frac1v\int\varphi(x-\theta)g=-\int\varphi g'$. Integrals against $N(\theta,v)$ equal Lebesgue integrals against $\varphi$.

**4.** Pointwise (including $x=0$): $\|x-\frac cs x-\theta\|^2=\|x-\theta\|^2-2c\sum_i(x_i-\theta_i)\frac{x_i}s+\frac{c^2}s$ with $s=\|x\|^2$, since $\sum x_i^2=s$. Also $\sum_i(\frac1s-\frac{2x_i^2}{s^2})=(d-2)\frac1s$. With $c=(d-2)v$, take expectations, apply the Stein hypotheses termwise ($\sum_i E[\ldots]=v(d-2)E[1/s]$): the risk is $dv-2(d-2)v\cdot v(d-2)E[1/s]+(d-2)^2v^2E[1/s]=dv-(d-2)^2v^2E[1/s]$. $E\|X-\theta\|^2=\sum_i\mathrm{Var}(X_i)=dv$ uses that the marginal of the product measure is $N(\theta_i,v)$; $P(X\ne0)>0$ because the product of atomless marginals charges no point. A positive integrand with $P(\mathrm{support})>0$ has positive integral.

**5, 6.** Algebraic identities (see Lean statements).

## Novelty and prior work

Known. Stein 1956 (inadmissibility for $d\ge3$), James and Stein 1961 (the estimator and its risk), Baranchik (1964 Stanford technical report 51: positive-part dominance; 1970, Ann. Math. Statist. 41: minimaxity of the family (1-r(F)/F)X), Stein 1981 (the lemma and the unbiased risk identity), Efron and Morris 1975 (empirical-Bayes interpretation). The entry is a partial formalization and re-derivation; target encoding and variance pooling are scalar closed forms. Checked on 2026-12-06: Mathlib has no Stein lemma or James-Stein estimator (text search); no other module of this repository states them.

## Verification

Lean: [JamesStein.lean](../../formal/Formal/Stats/JamesStein.lean). Python: [james_stein.py](../../solved/james_stein.py) with [test_james_stein.py](../../tests/test_james_stein.py):

- exact Stein identity for random rational polynomials $g$ against exact Gaussian moments computed by binomial expansion (independent of the proof);
- numerical quadrature (`mpmath`, non-certificate) for $g=\sin$ and a Gaussian-weighted $g$, and for Gaussian moments and $E[1/\chi^2_d]=1/(d-2)$;
- exact Gaussian expectation of the shrinkage loss against the closed form, grid minimization for EB shrinkage and target encoding;
- seeded Monte Carlo (explicitly **not a certificate**) for the risk identity at and away from the origin, with the loss-minus-formula residual within 5 standard errors.

## Scope and limitations

- Not formalized: the multivariate Stein identity for $x_i/\|x\|^2$ and integrability of $1/\|X\|^2$ under the Gaussian (these need weak differentiability across the origin and a polar-coordinate integral), hence unconditional James-Stein dominance; Baranchik's theorem (risk comparison of the positive-part and plain estimators); Stein's 1956 inadmissibility proof; inadmissibility for $d\le2$ (admissibility of $X$ for $d\le2$ is not claimed).
- Result 2 is pointwise and does not compare risks.
- No sharpness is claimed; the gain $(d-2)^2v^2E[1/\|X\|^2]$ is not shown to be optimal.
