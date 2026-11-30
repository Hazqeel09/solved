# Discrete Optimal Transport, Sinkhorn Entropic Sandwiches, and Score-Matching Blindness

## 1. Statement of the Problem

Comparing and transporting probability distributions via optimal transport (OT) or score matching encounters fundamental duality, entropic-regularization bias, and multimodality barriers. We prove five exact non-asymptotic results:

1. **Kantorovich Weak Duality & Complementary Slackness:** For marginals $a \in \mathbb{R}^m, b \in \mathbb{R}^n$, cost matrix $C$, coupling $\pi \in \Pi(a, b)$ ($\pi_{ij} \ge 0$), and dual potentials $u_i + v_j \le C_{ij}$,
   $$\sum_i a_i u_i + \sum_j b_j v_j \le \sum_{i,j} \pi_{ij} C_{ij},$$
   with equality if and only if $\pi_{ij} > 0 \implies u_i + v_j = C_{ij}$.
2. **Two-Sided Sinkhorn Entropic Regularization Bias Sandwich:** For positive probability marginals $a, b$, any coupling $\pi \in \Pi(a, b)$, and $\varepsilon \ge 0$, the mutual information $I(\pi) = D_{\mathrm{KL}}(\pi \| a \otimes b)$ satisfies $0 \le I(\pi) \le \min(H(a), H(b))$, giving the sharp sandwich
   $$\langle C, \pi\rangle \le \langle C, \pi\rangle + \varepsilon I(\pi) \le \langle C, \pi\rangle + \varepsilon \min(H(a), H(b)).$$
3. **Sinkhorn Gibbs-Kernel Optimality & KL Uniqueness:** If a feasible coupling $\pi^* \in \Pi(a, b)$ has the Sinkhorn scaling form $\pi^*_{ij} = a_i b_j \exp((u_i + v_j - C_{ij})/\varepsilon)$ ($\varepsilon > 0$), then every $\pi \in \Pi(a, b)$ satisfies the exact Bregman–KL identity
   $$\mathcal{F}_\varepsilon(\pi) - \mathcal{F}_\varepsilon(\pi^*) = \varepsilon D_{\mathrm{KL}}(\pi \| \pi^*) \ge 0.$$
4. **Wasserstein–Total-Variation Metric Sandwich:** On a finite space with cost $d_{ii} = 0$, $d_{\min} \le d_{ij}$ ($i \ne j$), and $d_{ij} \le D_{\max}$, every coupling $\pi \in \Pi(a, b)$ obeys $d_{\min}\,\mathrm{TV}(a, b) \le \langle d, \pi\rangle$, while the explicit maximal-overlap coupling $\pi^*$ achieves $\langle d, \pi^*\rangle \le D_{\max}\,\mathrm{TV}(a, b)$.
5. **Non-Asymptotic Score-Matching Mode-Weight Blindness:** For two 1D unit-variance symmetric Gaussian mixtures $p_w = w\mathcal{N}(-\mu, 1) + (1 - w)\mathcal{N}(+\mu, 1)$ and $p_{w'}$ ($w, w' \in (0, 1)$), the score difference satisfies the exact cancellation identity $s_w(x) - s_{w'}(x) = \frac{2\mu(w' - w)}{A(x) A'(x)}$, and for every $x \in \mathbb{R}$ the Fisher-divergence integrand obeys
   $$p_w(x)\bigl(s_w(x) - s_{w'}(x)\bigr)^2 \le \frac{\mu^2 (w' - w)^2}{2\sqrt{w(1 - w)}\,w'(1 - w')}\,e^{-\mu^2/2}\,\frac{e^{-x^2/2}}{\sqrt{2\pi}}.$$
   Integrating over $x \in \mathbb{R}$ shows the Fisher divergence decays as $O(\mu^2 e^{-\mu^2/2})$ even when $|w - w'|$ is order unity.

## 2. Proofs

Theorem 1 writes $\langle C, \pi\rangle - (\langle a, u\rangle + \langle b, v\rangle) = \sum_{i,j} \pi_{ij}(C_{ij} - u_i - v_j)$ as a sum of nonnegative terms. Theorem 2 proves $D_{\mathrm{KL}}(p \| q) \ge 0$ via $\ln t \le t - 1$, then splits $I(\pi) = H(b) + \sum_{i,j} \pi_{ij}\ln(\pi_{ij}/a_i) \le H(b)$ since $\pi_{ij} \le a_i$ (and symmetrically $\le H(a)$). Theorem 3 substitutes $\ln(\pi^*_{ij}/(a_i b_j)) = (u_i + v_j - C_{ij})/\varepsilon$ to reduce $\mathcal{F}_\varepsilon(\gamma)$ to $\langle a, u\rangle + \langle b, v\rangle + \varepsilon D_{\mathrm{KL}}(\gamma \| \pi^*)$. Theorem 4 bounds diagonal mass by $\sum_i \min(a_i, b_i) = 1 - \mathrm{TV}(a, b)$ and explicitly constructs $\pi^*_{ij} = \delta_{ij}\min(a_i, b_i) + \frac{(a_i - b_i)_+(b_j - a_j)_+}{\mathrm{TV}(a, b)}$. For Theorem 5, expanding the score difference cancels all $e^{\pm 2\mu x}$ terms identically, leaving $2\mu(w' - w)/(A A')$; applying AM–GM $a e^{\mu x} + b e^{-\mu x} \ge 2\sqrt{ab}$ to $A$ and $A'^2$ yields the uniform Gaussian envelope with factor $e^{-\mu^2/2}$.

## 3. Literature Context

Computational optimal transport, Kantorovich duality, and entropic Sinkhorn regularization are presented in Peyré and Cuturi (2019, *Foundations and Trends in Machine Learning* 11:355–607, [doi:10.1561/2200000073](https://doi.org/10.1561/2200000073)). Exponential statistical inefficiency and mode-weight blindness of score matching on well-separated mixtures are analyzed by Koehler, Heckett, and Risteski (2023, *ICLR 2023*, [https://arxiv.org/abs/2210.00726](https://arxiv.org/abs/2210.00726)).
