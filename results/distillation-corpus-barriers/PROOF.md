# Knowledge-Distillation Risk Decomposition, Corpus Coverage Walls, and Retrieval Variance Reduction

## 1. Statement of the Problem

Transferring representations from a large teacher to a compact student over a finite distillation corpus encounters fundamental risk-decomposition, coverage, retrieval-fusion, and compression barriers. We prove five exact theorems:

1. **Teacher–Student Cross-Entropy Decomposition:** For positive distributions $p, q_T, q_S$, $H(p, q_S) = H(p) + D_{\mathrm{KL}}(p \| q_S)$ with $D_{\mathrm{KL}}(p \| q_S) \ge 0$ and $H(p, q_S) - H(p, q_T) = D_{\mathrm{KL}}(p \| q_S) - D_{\mathrm{KL}}(p \| q_T)$. Matching the teacher ($q_S = q_T$) leaves exact irreducible excess risk $D_{\mathrm{KL}}(p \| q_T)$.
2. **Finite-Corpus Coverage Generalization Floor:** With seen-family coverage $p_{\mathrm{seen}} \in [0, 1]$, in-corpus risk $R_{\mathrm{in}} \ge 0$, and unseen risk $R_{\mathrm{ood}} \ge R_{\mathrm{in}}$, total risk $R_{\mathrm{tot}} = p_{\mathrm{seen}} R_{\mathrm{in}} + (1 - p_{\mathrm{seen}}) R_{\mathrm{ood}} \ge (1 - p_{\mathrm{seen}}) R_{\mathrm{ood}}$. Scaling student width to drive $R_{\mathrm{in}} \to 0$ cannot breach the corpus-coverage wall $(1 - p_{\mathrm{seen}}) R_{\mathrm{ood}}$.
3. **Retrieval-Augmented Optimal Linear Variance Reduction:** Combining a standalone predictor (MSE $\sigma_0^2$) with a retrieved neighbor predictor (MSE $\sigma_r^2$, error correlation $\rho \in (-1, 1)$) at optimal weight $w^* = (\sigma_0^2 - \rho\sigma_0\sigma_r)/(\sigma_0^2 + \sigma_r^2 - 2\rho\sigma_0\sigma_r)$ achieves exact global minimum MSE
   $$V(w^*) = \frac{\sigma_0^2 \sigma_r^2 (1 - \rho^2)}{\sigma_0^2 + \sigma_r^2 - 2\rho\sigma_0\sigma_r} \le \min(\sigma_0^2, \sigma_r^2),$$
   with exact quadratic excess $V(w) = V(w^*) + D(w - w^*)^2$.
4. **Distillation Temperature Scaling Order Preservation & Gap Contraction:** Positive temperatures $0 < T_1 < T_2$ preserve exact pairwise logit ordering while strictly contracting distinct pairwise logit gaps $|z_1/T_2 - z_2/T_2| < |z_1/T_1 - z_2/T_1|$.
5. **Pigeonhole Rate-Distortion Compression Floor:** Mapping $M$ distinct points separated by $\ge \delta$ into $K < M$ codewords forces at least one point to suffer reconstruction error $\ge \delta / 2$.

## 2. Proofs

Theorem 1 splits $\ln(p_i / q_i) = \ln p_i - \ln q_i$ and proves $D_{\mathrm{KL}} \ge 0$ via $\ln t \le t - 1$. Theorem 2 is convex-combination arithmetic. Theorem 3 completes the quadratic in $w$ using denominator positivity $D = (\sigma_0 - \sigma_r)^2 + 2(1 - \rho)\sigma_0\sigma_r > 0$. Theorem 4 divides by $T_1, T_2 > 0$. Theorem 5 applies the pigeonhole principle on `Fin M → Fin K` (`K < M`) and the triangle inequality.

## 3. Literature Context

Knowledge distillation with temperature-scaled teacher probabilities was introduced by Hinton, Vinyals, and Dean (2015, [https://arxiv.org/abs/1503.02531](https://arxiv.org/abs/1503.02531)).
