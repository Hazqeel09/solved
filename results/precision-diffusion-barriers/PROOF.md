# Floating-Point Precision, Hybrid Trunk-Denoiser Drift, Sub-ULP Stagnation, and Double-Rounding Barriers

## 1. Statement of the Problem

Mixed-precision numerical pipelines and iterative refinement/denoising schemes suffer cumulative rounding drift, sub-ULP update absorption, and double-rounding amplification. We establish five exact non-asymptotic bounds:

1. **Higham's Multiplicative Rounding Error Bound (Lemma 3.1):** If relative rounding perturbations satisfy $|\delta_k| \le u$ for $k = 1, \dots, K$ with $u \ge 0$ and $K u < 1$, then
   $$\Bigl|\prod_{k=1}^K (1 + \delta_k) - 1\Bigr| \le \frac{K u}{1 - K u}.$$
2. **Hybrid Trunk + Iterative-Denoiser Precision Drift Decomposition:** In a two-stage pipeline with stage-1 error $e_0 \le \varepsilon_1$ followed by $S$ iterative steps obeying $e_{s+1} \le L_s e_s + u_2 M_s$ ($L_s \ge 0$), the final error obeys
   $$e_S \le \varepsilon_1 \prod_{j=0}^{S-1} L_j + u_2 \sum_{s=0}^{S-1} M_s \prod_{j=s+1}^{S-1} L_j.$$
   Thus stage-1 precision error propagates multiplicatively through $\prod L_j$, whereas stage-2 rounding unit $u_2$ accumulates linearly across suffix products.
3. **Sub-ULP Update Stagnation Wall:** On a uniform floating-point grid of spacing $u > 0$ around a representable value $w$, any update $\Delta$ satisfying $|\Delta| < u / 2$ leaves $w + \Delta$ strictly closer to $w$ than to every other grid point $w + k u$ ($k \in \mathbb{Z} \setminus \{0\}$). Hence round-to-nearest absorbs every sub-half-ULP update identically to zero.
4. **Contractive Fixed-Point Iterative Noise Ceiling:** If $0 \le \rho < 1$, $\eta \ge 0$, and $e_{k+1} \le \rho e_k + \eta$ for all $k$, then for every $K \ge 0$,
   $$e_K \le \rho^K e_0 + \frac{1 - \rho^K}{1 - \rho}\eta \le \rho^K e_0 + \frac{\eta}{1 - \rho}.$$
5. **Double Rounding vs. Single Rounding Sharp Degradation:** Single rounding to spacing $\Delta > 0$ always achieves error $\le \Delta / 2$, whereas two-stage rounding through spacing $\delta > 0$ obeys $|x_2 - x| \le (\Delta + \delta) / 2$ and admits an explicit exact witness $x = (\Delta - \delta)/2, x_1 = \Delta/2, x_2 = \Delta$ attaining $|x_2 - x| = (\Delta + \delta)/2 > \Delta / 2$.

## 2. Proofs

Theorem 1 proceeds by induction on $K$, factoring $P_{K+1} - 1 = (P_K - 1)(1 + \delta_K) + \delta_K$, observing the exact algebraic cancellation $\frac{K u}{1 - K u}(1 + u) + u = \frac{(K + 1) u}{1 - K u}$, and bounding the denominator below by $1 - (K + 1) u > 0$. Theorem 2 proceeds by induction on $S$ using suffix-product reindexing. Theorem 3 uses $|k| \ge 1$ for $k \in \mathbb{Z} \setminus \{0\}$ and the reverse triangle inequality $|(w + \Delta) - (w + k u)| = |k u - \Delta| \ge |k| u - |\Delta| \ge u - |\Delta| > |\Delta|$. Theorem 4 unfolds the geometric series inductively and uses $\rho^K \ge 0$. Theorem 5 uses $\mathrm{round}(x / \Delta)$ for single rounding, the triangle inequality for two-stage rounding, and direct evaluation at $x = (\Delta - \delta)/2$.

## 3. Literature Context

Multiplicative rounding-error analysis ($\gamma_n = n u / (1 - n u)$) and floating-point backward/forward stability are established in Higham (2002, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, [doi:10.1137/1.9780898718027](https://doi.org/10.1137/1.9780898718027)).
