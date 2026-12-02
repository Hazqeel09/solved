# Diffusion Log-SNR Schedules, Tweedie Score Identity, I-MMSE, and Discretization Optimality

## Problem Statement

Establish five exact quantitative laws governing Gaussian diffusion channels, score-based denoising, and noise-schedule discretization:

1. **VP Schedule Log-SNR Monotonicity and Logistic Bijection.** For a variance-preserving signal retention coefficient $\alpha \in (0, 1)$, $\mathrm{SNR}(\alpha) = \alpha / (1 - \alpha)$ and $\lambda(\alpha) = \ln(\alpha / (1 - \alpha))$ are strictly increasing in $\alpha$, and $\sigma(\lambda) = 1 / (1 + e^{-\lambda})$ is the exact two-sided inverse of $\lambda(\cdot)$.
2. **Exact Finite-Mixture Tweedie Score Identity.** For any $K \ge 1$ component Gaussian mixture $p_\sigma(x) = \sum_{i=1}^K w_i \exp(-(x - \mu_i)^2 / (2\sigma^2))$ ($w_i > 0, \sigma > 0$), $p_\sigma$ is differentiable everywhere and obeys Tweedie's formula
   $$\frac{p'_\sigma(x)}{p_\sigma(x)} = \frac{\bigl(\sum_{i=1}^K q_i(x)\,\mu_i\bigr) - x}{\sigma^2}, \qquad q_i(x) = \frac{w_i \exp(-(x - \mu_i)^2/(2\sigma^2))}{p_\sigma(x)}, \quad \sum_{i=1}^K q_i(x) = 1.$$
3. **Gaussian Linear-Channel Wiener MMSE Envelope.** For signal variance $v > 0$ and $\mathrm{SNR}\ s > 0$, $\mathrm{mmse}(v, s) = v / (1 + v s)$ satisfies $0 < \mathrm{mmse}(v, s) < \min(v, 1 / s)$ and is strictly decreasing in $s$.
4. **Exact Gaussian I-MMSE Derivative Identity (Guo–Shamai–Verdú).** For $v > 0$ and $s \ge 0$, Gaussian channel mutual information $I(s) = \frac{1}{2}\ln(1 + v s)$ obeys
   $$\frac{d}{ds}\left[\frac{1}{2}\ln(1 + v s)\right] = \frac{1}{2}\,\frac{v}{1 + v s} = \frac{1}{2}\,\mathrm{mmse}(v, s).$$
5. **Log-SNR Discretization Quadratic Error Lower Floor.** For $K \ge 1$ schedule steps $\Delta_0, \dots, \Delta_{K-1}$ summing to $\Lambda = \sum_k \Delta_k$,
   $$\sum_{k=0}^{K-1} \Delta_k^2 = \frac{\Lambda^2}{K} + \sum_{k=0}^{K-1} \left(\Delta_k - \frac{\Lambda}{K}\right)^2 \ge \frac{\Lambda^2}{K},$$
   with unique equality at uniform log-SNR spacing $\Delta_k = \Lambda / K$.

## Proof Summary

- **Theorem 1.** For $0 < \alpha_1 < \alpha_2 < 1$, cross-multiplying by $(1-\alpha_1)(1-\alpha_2) > 0$ gives $\alpha_1(1-\alpha_2) < \alpha_2(1-\alpha_1)$, so $\mathrm{SNR}(\alpha_1) < \mathrm{SNR}(\alpha_2)$ and strict monotonicity of $\ln$ gives $\lambda(\alpha_1) < \lambda(\alpha_2)$. Direct algebraic substitution verifies $\sigma(\lambda(\alpha)) = \alpha$ and $\lambda(\sigma(\lambda)) = \lambda$.
- **Theorem 2.** Differentiating each Gaussian kernel $\exp(-(t-\mu_i)^2/(2\sigma^2))$ via the chain rule yields $g'_i(x) = g_i(x)(\mu_i - x)/\sigma^2$. Summing over $i \in \{1, \dots, K\}$ and dividing by $p_\sigma(x) > 0$ separates the posterior mean $\sum_i q_i(x)\mu_i$ from $-x \sum_i q_i(x) = -x$.
- **Theorem 3.** Positivity of $1 + v s$ and $v s > 0$ immediately yield $v < v(1 + v s)$ and $v s < 1 + v s$; for $s_1 < s_2$, $v(1 + v s_1) < v(1 + v s_2)$.
- **Theorem 4.** Chain rule on $t \mapsto \frac{1}{2}\ln(1 + v t)$ at $t = s$ with $1 + v s > 0$.
- **Theorem 5.** Expanding $\sum_k (\Delta_k - \bar\Delta)^2 = \sum_k \Delta_k^2 - 2\bar\Delta \Lambda + K\bar\Delta^2 = \sum_k \Delta_k^2 - \Lambda^2/K \ge 0$ gives the exact variance-decomposition identity and uniform optimality.

## Literature Context

- D. Guo, S. Shamai, and S. Verdú (2005), *Mutual information and minimum mean-square error in Gaussian channels*, IEEE Trans. Information Theory 51(4):1261–1282, <https://doi.org/10.1109/TIT.2005.844072>.
- B. Efron (2011), *Tweedie's formula and selection bias*, J. Amer. Statist. Assoc. 106(496):1602–1614.

## Verification

- Lean 4.34.1 / Mathlib formalization: [DiffusionSNR.lean](../../formal/Formal/Physics/DiffusionSNR.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Exact rational and floating-point oracle: [diffusion_snr.py](../../solved/diffusion_snr.py); tests: [test_diffusion_snr.py](../../tests/test_diffusion_snr.py).
