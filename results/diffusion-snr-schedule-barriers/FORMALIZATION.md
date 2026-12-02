# Statement Correspondence — `diffusion-snr-schedule-barriers`

Formalized in [DiffusionSNR.lean](../../formal/Formal/Physics/DiffusionSNR.lean) under namespace `Formal.Physics.DiffusionSNR`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) with only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (VP log-SNR bijection) | `Formal.Physics.DiffusionSNR.vp_ve_log_snr_monotone` | Strict monotonicity of $\mathrm{SNR}(\alpha)$ and $\ln\mathrm{SNR}(\alpha)$ on $(0, 1)$, plus exact two-sided logistic inverse $\sigma(\lambda(\alpha)) = \alpha$ and $\lambda(\sigma(\ell)) = \ell$. |
| Theorem 2 (Tweedie mixture score) | `Formal.Physics.DiffusionSNR.tweedie_gaussian_score` | Strict positivity, normalized posterior weights $\sum q_i = 1$, exact `HasDerivAt` of finite Gaussian mixture $p_\sigma$, and exact score identity $p'_\sigma(x)/p_\sigma(x) = (\sum q_i \mu_i - x)/\sigma^2$. |
| Theorem 3 (Gaussian Wiener MMSE) | `Formal.Physics.DiffusionSNR.gaussian_mmse_snr_bound` | Positivity, sharp upper bounds $\mathrm{mmse} < v$ and $\mathrm{mmse} < 1/s$, and strict anti-monotonicity in SNR $s$. |
| Theorem 4 (Gaussian I-MMSE identity) | `Formal.Physics.DiffusionSNR.immse_gaussian_capacity` | Exact `HasDerivAt` identity $\frac{d}{ds}[\frac{1}{2}\ln(1 + v s)] = \frac{1}{2}\frac{v}{1 + v s}$ for $v > 0, s \ge 0$. |
| Theorem 5 (Uniform log-SNR optimality) | `Formal.Physics.DiffusionSNR.schedule_discretize_err` | Exact quadratic variance decomposition $\sum_k \Delta_k^2 = \Lambda^2/K + \sum_k (\Delta_k - \Lambda/K)^2 \ge \Lambda^2/K$. |
