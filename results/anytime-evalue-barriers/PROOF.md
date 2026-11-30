# Anytime-Valid e-Values, Arbitrary-Dependence e-BH FDR, and Winner's-Curse Ceilings

## 1. Statement of the Problem

Sequential evaluation and multi-candidate selection suffer from optional-stopping inflation, multiplicity bias under arbitrary dependence, and selection-induced optimism (the winner's curse). On a finite probability space $(\Omega, p)$ with $p(\omega) \ge 0$ and $\sum_\omega p(\omega) = 1$, we establish five exact finite-sample guarantees:

1. **e-Value Validity and Closure:** Any nonnegative $E$ with $\mathbb{E}[E] \le 1$ obeys $\mathbb{P}(E \ge 1/\alpha) \le \alpha$ for all $\alpha > 0$. Convex mixtures of e-values and products of independent e-values remain valid e-values.
2. **Arbitrary-Dependence e-BH FDR Control:** For $K \ge 1$ hypotheses, null set $H_0$, and arbitrarily dependent nonnegative e-values $E_1, \dots, E_K$ with $\mathbb{E}[E_k] \le 1$ for $k \in H_0$, any self-consistent rejection rule $R(\omega)$ satisfying $k \in R(\omega) \implies E_k(\omega) \ge K / (\alpha |R(\omega)|)$ controls the false discovery rate unconditionally:
   $$\mathbb{E}\!\left[\frac{|R \cap H_0|}{\max(1, |R|)}\right] \le \alpha \frac{|H_0|}{K} \le \alpha.$$
3. **e-Bonferroni Arbitrary-Dependence FWER Control, e-BH Power Dominance, and Correlated-Product Failure:** Rejecting $\{k : E_k \ge K/\alpha\}$ controls the family-wise error rate $\mathbb{P}(\exists k \in H_0,\; E_k \ge K/\alpha) \le \alpha |H_0|/K \le \alpha$ under arbitrary dependence; every e-Bonferroni rejection set satisfies the e-BH self-consistency threshold (so e-BH is at least as powerful); whereas unlike convex mixtures, naive multiplication of two dependent e-values can violate validity (explicit 2-outcome witness with $\mathbb{E}[E_1] = \mathbb{E}[E_2] = 1$ and $\mathbb{E}[E_1 E_2] = 2 > 1$).
4. **Sharp Distribution-Free Winner's-Curse Ceiling (Arnold–Groeneveld):** For any $K \ge 1$ arbitrarily correlated zero-mean random variables $Z_1, \dots, Z_K$ with $\mathbb{E}[Z_k^2] \le \sigma^2$,
   $$\mathbb{E}\!\left[\max_{1 \le k \le K} Z_k\right] \le \sigma \sqrt{K - 1},$$
   attained sharply for every $K \ge 1$.
5. **Sub-Gaussian Selection-Deflation Ceiling (Pisier–Massart):** If $\mathbb{E}[e^{t Z_k}] \le e^{t^2 \sigma^2 / 2}$ for all $t > 0$ and $k \in \{1, \dots, K\}$ ($\sigma > 0$), then
   $$\mathbb{E}\!\left[\max_{1 \le k \le K} Z_k\right] \le \sigma \sqrt{2 \ln K}.$$

## 2. Proofs

### 2.1 e-Value Closure, e-BH, and e-Bonferroni FWER
Markov's inequality gives $\frac{1}{\alpha}\mathbb{P}(E \ge 1/\alpha) \le \mathbb{E}[E] \le 1$; mixture and product closure follow by swapping finite sums. For e-BH, on any outcome $\omega$ with $|R(\omega)| \ge 1$, summing the self-consistency condition $1/|R(\omega)| \le (\alpha/K) E_k(\omega)$ over $k \in R(\omega) \cap H_0$ yields the pointwise bound $\mathrm{FDP}(\omega) \le (\alpha/K)\sum_{k \in H_0} E_k(\omega)$; taking expectations yields $\mathrm{FDR} \le \alpha |H_0|/K \le \alpha$ regardless of dependence. For e-Bonferroni, whenever some $k_0 \in H_0$ satisfies $E_{k_0}(\omega) \ge K/\alpha$, nonnegativity yields $1 \le (\alpha/K)\sum_{k \in H_0} E_k(\omega)$, bounding FWER by $\alpha |H_0|/K$; since $|R_{\mathrm{eBonf}}| \ge 1$ whenever $k \in R_{\mathrm{eBonf}}$, we have $K/(\alpha |R_{\mathrm{eBonf}}|) \le K/\alpha \le E_k$. On a uniform 2-outcome space, $E_1 = E_2 = (2, 0)$ satisfies $\mathbb{E}[E_1] = \mathbb{E}[E_2] = 1$ yet $\mathbb{E}[E_1 E_2] = 2 > 1$.

### 2.2 Sharp Distribution-Free and Sub-Gaussian Selection Ceilings
Let $M(\omega) = \max_k Z_k(\omega)$ and $\bar{Z}(\omega) = \frac{1}{K}\sum_k Z_k(\omega)$. Picking a maximizer $k^*$, Cauchy–Schwarz on the remaining $K - 1$ centered coordinates gives $(M - \bar{Z})^2 = (\sum_{k \ne k^*} (Z_k - \bar{Z}))^2 \le (K - 1)\sum_{k \ne k^*}(Z_k - \bar{Z})^2$, whence $K(M - \bar{Z})^2 \le (K - 1)\sum_k (Z_k - \bar{Z})^2 \le (K - 1)\sum_k Z_k^2$. Since $\mathbb{E}[\bar{Z}] = 0$, Cauchy–Schwarz gives $(\mathbb{E}[M])^2 = (\mathbb{E}[M - \bar{Z}])^2 \le \mathbb{E}[(M - \bar{Z})^2] \le (K - 1)\sigma^2$. For the sub-Gaussian ceiling, $1 + u \le e^u$ applied to $u = t(M - \mathbb{E}[M])$ yields $e^{t\mathbb{E}[M]} \le \mathbb{E}[e^{tM}] \le \sum_k \mathbb{E}[e^{t Z_k}] \le K e^{t^2 \sigma^2 / 2}$, and optimizing $t = \sqrt{2\ln K}/\sigma$ (for $K \ge 2$, or sending $t \to 0^+$ for $K = 1$) gives $\mathbb{E}[M] \le \sigma\sqrt{2\ln K}$.

## 3. Literature Context

The e-BH procedure and its arbitrary-dependence FDR guarantee are due to Wang and Ramdas (2022, *J. R. Stat. Soc. B* 84:822–852, [doi:10.1111/rssb.12489](https://doi.org/10.1111/rssb.12489)). E-value merging and calibration under arbitrary dependence are established in Vovk and Wang (2021, *Ann. Stat.* 49:1736–1754, [doi:10.1214/20-AOS2020](https://doi.org/10.1214/20-AOS2020)). The sharp distribution-free $\sigma\sqrt{K - 1}$ ceiling for maxima of dependent variables is due to Arnold and Groeneveld (1979, *Ann. Stat.* 7:220–223, [doi:10.1214/aos/1176344567](https://doi.org/10.1214/aos/1176344567)).
