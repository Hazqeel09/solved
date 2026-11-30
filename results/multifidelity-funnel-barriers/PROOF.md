# Optimal Screening Cascades, Multi-Fidelity Control Variates, Right-Censoring, and VoI Stopping

## Problem Statement and Prior Literature

Multi-stage computational and experimental screening pipelines combine sequential elimination filters, cheap low-fidelity surrogates paired with expensive high-fidelity oracles, right-censored assay measurements, and Bayesian value-of-information (VoI) stopping decisions.

Primary foundations in the literature include:
- **Optimal sequential testing order (Smith's rule):** Mitten (1960), *An analytic solution to the least cost testing sequence problem*, J. Ind. Eng. 11(1):17; see also Garey (1973), *Optimal Task Sequencing with Precedence Constraints*, Discrete Math. 4(1):37–56 ([DOI:10.1016/0012-365X(73)90113-1](https://doi.org/10.1016/0012-365X(73)90113-1)).
- **Optimal multi-fidelity Monte Carlo estimation:** Peherstorfer, Willcox, and Gunzburger (2016), *Optimal Model Management for Multifidelity Monte Carlo Estimation*, SIAM J. Sci. Comput. 38(5):A3163–A3194 ([DOI:10.1137/15M1046472](https://doi.org/10.1137/15M1046472)).

### What Is Proved Here (Exact Optimality Laws and Phase Transitions)

Every claim below is machine-checked from first principles in Lean 4.34.1 / Mathlib with zero `sorry`s and standard axioms only (`[propext, Classical.choice, Quot.sound]`):

1. **Global $K!$-Permutation Optimality of Sequential Screening Cascades (`smith_cascade_optimality`):**
   For $K$ independent sequential filters with costs $c_k > 0$ and pass rates $r_k \in (0, 1)$, swapping adjacent stages $(a, b)$ changes expected total cost by $P_{\mathrm{prefix}}\bigl(c_b(1 - r_a) - c_a(1 - r_b)\bigr)$. By exact permutation induction (`List.Perm`), **every** ordering sorted by increasing cost-per-elimination ratio $c_k / (1 - r_k)$ globally minimizes total expected screening cost across all $K!$ orderings.

2. **Multi-Fidelity Control-Variate Minimax Variance & Sharp Cost-Ratio Phase Transition (`multifidelity_cv_threshold`):**
   Combining a high-fidelity estimator ($c_X, \sigma_X^2$) with a correlated low-fidelity proxy ($c_Y, \rho \in (-1, 1) \setminus \{0\}$) under budget $n_1 c_X + n_2 c_Y = B$ yields minimum achievable variance $\frac{\sigma_X^2}{B}\bigl(\sqrt{c_X(1 - \rho^2)} + \sqrt{c_Y \rho^2}\bigr)^2$, attained by $n_2^*/n_1^* = \sqrt{\frac{c_X \rho^2}{c_Y(1 - \rho^2)}}$. Multi-fidelity estimation strictly beats pure high-fidelity Monte Carlo ($\sigma_X^2 c_X / B$) **if and only if**:
   $$\frac{c_Y}{c_X} < \frac{1 - \sqrt{1 - \rho^2}}{1 + \sqrt{1 - \rho^2}}.$$

3. **Right-Censoring Bias & Strict 1-Lipschitz Variance Contraction (`right_censoring_distortion`):**
   Truncating observations at an upper assay limit $c$ ($\tilde{y} = \min(y, c)$) produces exact bias $\mathbb{E}[y] - \mathbb{E}[\tilde{y}] = \mathbb{E}[\max(y - c, 0)] \ge 0$ and contracts variance ($\mathrm{Var}(\tilde{y}) \le \mathrm{Var}(y)$) via the exact pairwise identity $\mathrm{Var}(f) = \frac{1}{2}\sum_{i,j} w_i w_j (f_i - f_j)^2$, with **strict contraction** whenever supported points straddle $c$.

4. **Bayesian Variance Reduction & Distribution-Free VoI Stopping Horizon (`bayesian_voi_stopping`):**
   A Gaussian observation of noise $\tau^2$ on prior variance $\sigma^2$ yields exact variance reduction $\tilde{\sigma}^2 = \frac{\sigma^4}{\sigma^2 + \tau^2} < \min(\sigma^2, \sigma^4/\tau^2)$. For **any** mean-zero signal $Z$ with variance $\tilde{\sigma}^2$ and gap $\Delta \ge 0$, expected improvement obeys the sharp distribution-free ceiling:
   $$\mathbb{E}[\max(Z - \Delta, 0)] \le \frac{\sqrt{\Delta^2 + \tilde{\sigma}^2} - \Delta}{2} = \frac{\tilde{\sigma}^2}{2\bigl(\sqrt{\Delta^2 + \tilde{\sigma}^2} + \Delta\bigr)} \le \frac{\tilde{\sigma}}{2},$$
   certifying immediate stopping whenever measurement cost exceeds this threshold.

5. **Multi-Stage Cascade Yield Compounding & Bottleneck Ceilings (`cascade_yield_compounding`):**
   Across stages with pass rates $p_k \in (0, 1]$ and false-positive rates $q_k > 0$, total enrichment factorizes as $\prod (p_k/q_k)$ and total yield obeys
   $$1 - \sum_k (1 - p_k) \;\le\; \prod_k p_k \;\le\; \min\Bigl(\min_k p_k,\; \exp\!\bigl(-\sum_k (1 - p_k)\bigr)\Bigr).$$

## Verification

- **Lean 4.34.1 / Mathlib:** All five theorems are formally verified in [`Formal/Stats/MultiFidelity.lean`](../../formal/Formal/Stats/MultiFidelity.lean) and audited in [`FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
- **Exact rational & floating-point certificates:** Implemented in [`solved/multifidelity_funnel.py`](../../solved/multifidelity_funnel.py) and tested in [`tests/test_multifidelity_funnel.py`](../../tests/test_multifidelity_funnel.py).
