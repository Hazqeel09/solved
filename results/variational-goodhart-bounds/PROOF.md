# Variational Goodhart Theory, Heavy-Tail Rényi/$\chi^2$ Rescue, and Gibbs Phase Transitions

**Status:** proof-draft (complete Lean 4 / Mathlib formalization; independent mathematical review pending)

## Problem Statement and Context

In computational optimization, sequential Monte Carlo / Feynman–Kac steering, reinforcement learning from feedback, and virtual screening, one optimizes a **proxy score** $g : X \to \mathbb{R}$ in place of an unobservable **true utility** $u : X \to \mathbb{R}$, with proxy error $\varepsilon = g - u$, by reweighting or tilting a reference distribution $P_0$ to a selected distribution $Q$.

KL-divergence regularization ($D_{\mathrm{KL}}(Q \| P_0) \le B$) is the standard safeguard against **Goodhart's Law** (over-optimization of $g$ degrading $u$). Recent theoretical work by El-Mhamdi and Hoang (2024) and Kwa, Thomas, and Garriga-Alonso (*NeurIPS* 2024, *Catastrophic Goodhart*) proved that KL regularization breaks down catastrophically when the proxy error $\varepsilon$ is heavy-tailed.

Here we develop and machine-verify a **complete non-asymptotic variational Goodhart theory** on finite probability spaces $(X, P_0)$ ($P_0(x) > 0$, $\sum_x P_0(x) = 1$), unifying:
1. Exact Gibbs–Donsker–Varadhan free-energy duality and fluctuation–dissipation identities along the tilting curve $P_\beta \propto P_0 e^{\beta g}$;
2. The complete **tail-regime Goodhart hierarchy** — exact Sanov / Bernoulli-KL for bounded errors, sharp $\sigma\sqrt{2 D_{\mathrm{KL}}}$ for sub-Gaussian errors, **exact distribution-free $\chi^2$ / Kish-ESS rescue** $\sigma\sqrt{1/\mathrm{ESS}_{\mathrm{rel}} - 1}$ requiring only finite variance (with exact attainment for every $Q \ne P_0$), and general $L^s$ / Rényi-$r$ Hölder rescue;
3. An explicit **non-asymptotic Catastrophic Goodhart impossibility theorem for KL** under unit-variance error, paired with exact $\chi^2$ detection;
4. A **non-Gaussian finite-space Goodhart phase-transition theorem** establishing exact zero-covariance stationarity $\mathrm{Cov}_{P_{\beta^*}}(u, g) = 0$ at the interior optimum and guaranteed collapse beyond a finite threshold $\beta_{\mathrm{coll}}$;
5. **Multi-proxy consensus variance reduction** and the **irreducible echo-chamber floor** $\rho\sigma^2$;
6. **CVaR / top-$\alpha$ selection duality** linking $\alpha$-bounded tilts ($Q \le \alpha^{-1} P_0$) to both KL ($\ln(1/\alpha)$) and $\chi^2$ ($1/\alpha - 1$) ceilings and the Rockafellar–Uryasev–Chernoff free-energy bound.

---

## Main Theorems

Let $P_0(x) > 0$ ($\sum_{x \in X} P_0(x) = 1$) be a base distribution on a finite set $X$, and let $Q(x) \ge 0$ ($\sum_x Q(x) = 1$) be any tilted distribution. Write $\Lambda_g(\beta) = \ln\sum_x P_0(x)e^{\beta g(x)}$, $P_\beta(x) = P_0(x)e^{\beta g(x) - \Lambda_g(\beta)}$, $\chi^2(Q \| P_0) = \sum_x P_0(x)(Q(x)/P_0(x) - 1)^2$, $\mathrm{ESS}_{\mathrm{rel}}(Q \| P_0) = (\sum_x Q(x)^2/P_0(x))^{-1}$, and $D_r(Q \| P_0) = \frac{1}{r - 1}\ln\sum_x P_0(x)(Q(x)/P_0(x))^r$ ($r > 1$).

### Theorem 1 (Gibbs–Donsker–Varadhan Free-Energy Identity & Fluctuation–Dissipation)
1. **(Free-energy identity & uniqueness):** For every $\beta > 0$ and every distribution $Q$,
   $$
   \mathbb{E}_Q[g] - \frac{1}{\beta} D_{\mathrm{KL}}(Q \| P_0) \;=\; \frac{1}{\beta}\Lambda_g(\beta) - \frac{1}{\beta} D_{\mathrm{KL}}(Q \| P_\beta) \;\le\; \frac{1}{\beta}\Lambda_g(\beta),
   $$
   with equality **if and only if** $Q = P_\beta$. Consequently $\mathbb{E}_Q[g] \le (\Lambda_g(\beta) + D_{\mathrm{KL}}(Q \| P_0))/\beta$.
2. **(Exact tilted derivatives):** For every $\beta \in \mathbb{R}$ and every observable $u : X \to \mathbb{R}$,
   $$
   \frac{d}{d\beta}\Lambda_g(\beta) = \mathbb{E}_{P_\beta}[g], \quad
   \frac{d}{d\beta}\mathbb{E}_{P_\beta}[u] = \mathrm{Cov}_{P_\beta}(u, g), \quad
   \frac{d}{d\beta}\mathbb{E}_{P_\beta}[g] = \mathrm{Var}_{P_\beta}(g) \ge 0, \quad
   \frac{d}{d\beta} D_{\mathrm{KL}}(P_\beta \| P_0) = \beta\,\mathrm{Var}_{P_\beta}(g).
   $$

### Theorem 2 (Tail-Regime Goodhart Hierarchy, Heavy-Tail Rescue, & KL Impossibility)
1. **(Bounded error — exact Sanov / Bernoulli-KL & Pinsker corollary):** If $a \le \varepsilon(x) \le b$ ($a < b$) with $a < \mathbb{E}_{P_0}[\varepsilon] < b$, then
   $$
   d_{\mathrm{kl}}\!\left(\frac{\mathbb{E}_Q[\varepsilon] - a}{b - a} \;\Big\|\; \frac{\mathbb{E}_{P_0}[\varepsilon] - a}{b - a}\right) \le D_{\mathrm{KL}}(Q \| P_0),
   \qquad
   \bigl|\mathbb{E}_Q[\varepsilon] - \mathbb{E}_{P_0}[\varepsilon]\bigr| \le (b - a)\sqrt{\frac{D_{\mathrm{KL}}(Q \| P_0)}{2}}.
   $$
2. **(Sub-Gaussian error):** If $\Lambda_{\pm(\varepsilon - \mu_\varepsilon)}(\lambda) \le \frac{1}{2}\sigma^2\lambda^2$ for all $\lambda > 0$ ($\sigma \ge 0$), then
   $$
   \bigl|\mathbb{E}_Q[\varepsilon] - \mathbb{E}_{P_0}[\varepsilon]\bigr| \le \sigma\sqrt{2\,D_{\mathrm{KL}}(Q \| P_0)}.
   $$
3. **(Divergence hierarchy):** $0 \le D_{\mathrm{KL}}(Q \| P_0) \le D_2(Q \| P_0) = \ln\bigl(1 + \chi^2(Q \| P_0)\bigr) \le \chi^2(Q \| P_0)$.
4. **(Heavy-tail-safe $\chi^2$ / Kish-ESS rescue & exact attainment):** With **zero** sub-Gaussian or MGF assumptions,
   $$
   \bigl|\mathbb{E}_Q[\varepsilon] - \mathbb{E}_{P_0}[\varepsilon]\bigr| \le \sqrt{\mathrm{Var}_{P_0}(\varepsilon)}\,\sqrt{\chi^2(Q \| P_0)} = \sqrt{\mathrm{Var}_{P_0}(\varepsilon)}\,\sqrt{\frac{1}{\mathrm{ESS}_{\mathrm{rel}}(Q \| P_0)} - 1}.
   $$
   For every $Q$, the centered extremal error $\varepsilon^*(x) = Q(x)/P_0(x) - 1$ satisfies $\mathbb{E}_{P_0}[\varepsilon^*] = 0$, $\mathrm{Var}_{P_0}(\varepsilon^*) = \chi^2(Q \| P_0)$, and attains **exact equality**.
5. **(General $L^s$ / Rényi-$r$ rescue):** For conjugate exponents $r, s > 1$ ($\frac{1}{r} + \frac{1}{s} = 1$),
   $$
   \bigl|\mathbb{E}_Q[\varepsilon]\bigr| \le \bigl(\mathbb{E}_{P_0}[|\varepsilon|^s]\bigr)^{1/s}\,\exp\!\left(\frac{1}{s} D_r(Q \| P_0)\right).
   $$
6. **(Catastrophic Goodhart impossibility under KL):** For **every** KL budget $B > 0$, **every** variance scale $\sigma > 0$, and **every** damage threshold $M > 0$, there exist a 2-state probability space $(P_0, Q)$ and centered error $\varepsilon$ with $\mathbb{E}_{P_0}[\varepsilon] = 0$, $\mathrm{Var}_{P_0}(\varepsilon) = \sigma^2$, and $D_{\mathrm{KL}}(Q \| P_0) \le B$, yet $\mathbb{E}_Q[\varepsilon] \ge M$ (while $\chi^2$ detects the exact damage: $\mathbb{E}_Q[\varepsilon] = \sigma\sqrt{\chi^2(Q \| P_0)}$).

### Theorem 3 (Non-Gaussian Finite-Space Goodhart Phase-Transition Theorem)
Suppose $\mathrm{Cov}_{P_0}(u, g) > 0$ and the proxy-maximizing slice $M_g = \{x \in X : g(x) = \max_y g(y)\}$ is a Goodhart trap: $\mathbb{E}_{P_0}[u \mid M_g] < \mathbb{E}_{P_0}[u]$. Then along $\beta \mapsto P_\beta$:
1. $\lim_{\beta \to +\infty} \mathbb{E}_{P_\beta}[u] = \mathbb{E}_{P_0}[u \mid M_g]$;
2. There exists $\beta_{\mathrm{coll}} > 0$ such that $\mathbb{E}_{P_\beta}[u] < \mathbb{E}_{P_0}[u]$ for **all** $\beta \ge \beta_{\mathrm{coll}}$;
3. There exists an interior global maximizer $\beta^* \in (0, \beta_{\mathrm{coll}})$ of $\mathbb{E}_{P_\beta}[u]$ on $[0, \infty)$ satisfying $\mathbb{E}_{P_{\beta^*}}[u] > \mathbb{E}_{P_0}[u]$ and exact zero-covariance stationarity $\mathrm{Cov}_{P_{\beta^*}}(u, g) = 0$.

### Theorem 4 (Multi-Proxy Consensus Goodhart Reduction & Echo-Chamber Floor)
For $K$ proxies with errors $\varepsilon_1, \dots, \varepsilon_K$ and weights $w_1, \dots, w_K$ ($\sum_k w_k = 1$), $\bar{\varepsilon}_w = \sum_k w_k \varepsilon_k$ obeys
$$
\bigl|\mathbb{E}_Q[\bar{\varepsilon}_w] - \mathbb{E}_{P_0}[\bar{\varepsilon}_w]\bigr| \le \sqrt{\sum_{j,k} w_j w_k \mathrm{Cov}_{P_0}(\varepsilon_j, \varepsilon_k)}\,\sqrt{\chi^2(Q \| P_0)}.
$$
If the proxies are equicorrelated ($\mathrm{Var}_{P_0}(\varepsilon_k) = \sigma^2$, $\mathrm{Cov}_{P_0}(\varepsilon_j, \varepsilon_k) = \rho\sigma^2$ for $j \ne k$), then:
- $\mathrm{Var}_{P_0}(\bar{\varepsilon}_w) = \sigma^2\bigl(\rho + (1 - \rho)\sum_k w_k^2\bigr)$,
- For $\rho \le 1$, uniform weighting $w_k = 1/K$ achieves the global minimum $\sigma^2(\rho + (1 - \rho)/K)$,
- **(Echo-chamber floor):** For $0 \le \rho \le 1$, **every** weighting and **every** $K \ge 1$ obeys $\mathrm{Var}_{P_0}(\bar{\varepsilon}_w) \ge \rho\sigma^2$.

### Theorem 5 (CVaR / Top-$\alpha$ Selection Duality & Escape-Resilience Bridge)
For any tail level $\alpha \in (0, 1]$ and any $\alpha$-bounded tilt $Q$ ($Q(x) \le \alpha^{-1} P_0(x)$ for all $x$):
1. $D_{\mathrm{KL}}(Q \| P_0) \le \ln(1/\alpha)$ and $\chi^2(Q \| P_0) \le \frac{1}{\alpha} - 1$, with **exact simultaneous equality** for the conditional distribution $Q_E = P_0(\cdot \mid E)$ on any event $E$ of mass $P_0(E) = \alpha$;
2. Consequently, $|\mathbb{E}_Q[\varepsilon] - \mathbb{E}_{P_0}[\varepsilon]| \le \sqrt{\mathrm{Var}_{P_0}(\varepsilon)}\sqrt{\frac{1}{\alpha} - 1}$ (heavy-tailed), $|\mathbb{E}_Q[\varepsilon] - \mathbb{E}_{P_0}[\varepsilon]| \le \sigma\sqrt{2\ln(1/\alpha)}$ (sub-Gaussian), and $\mathbb{E}_Q[L] \le \frac{\Lambda_L(\beta) + \ln(1/\alpha)}{\beta}$ for every loss $L$ and $\beta > 0$ (Rockafellar–Uryasev–Chernoff ceiling).

---

## Proof Outlines

- **Theorem 1:** Direct algebraic expansion of $D_{\mathrm{KL}}(Q \| P_\beta) = D_{\mathrm{KL}}(Q \| P_0) - \beta\mathbb{E}_Q[g] + \Lambda_g(\beta)$ combines with Gibbs' inequality $D_{\mathrm{KL}}(Q \| P_\beta) \ge 0$; strictness of $\ln u \le u - 1$ ($u > 0$, equality iff $u = 1$) characterizes $Q = P_\beta$. Differentiating $M_g(\beta)$ and $N_u(\beta)/M_g(\beta)$ by the quotient rule produces $\mathbb{E}_{P_\beta}[g]$, $\mathrm{Cov}_{P_\beta}(u, g)$, $\mathrm{Var}_{P_\beta}(g)$, and $\frac{d}{d\beta}(\beta\mathbb{E}_{P_\beta}[g] - \Lambda_g(\beta)) = \beta\mathrm{Var}_{P_\beta}(g)$.
- **Theorem 2:**
  - (1) Applying data processing (`binKL_le_finKL` from `Formal/Stats/Divergence.lean`) to $\varphi(x) = (\varepsilon(x) - a)/(b - a) \in [0, 1]$ yields the Sanov bound, and binary Pinsker (`two_mul_sq_le_binKL`) yields the $(b - a)\sqrt{\mathrm{KL}/2}$ corollary.
  - (2) Optimizing Donsker–Varadhan over $\lambda = \sqrt{2 D_{\mathrm{KL}}}/\sigma > 0$ (with boundary handling for $\sigma = 0$ and $D_{\mathrm{KL}} = 0$) gives $\sigma\sqrt{2 D_{\mathrm{KL}}}$.
  - (3)–(5) $\ln u \le u - 1$ applied to $(Q/P_0)/(\sum Q^2/P_0)$ proves $D_{\mathrm{KL}} \le D_2 \le \chi^2$. Rewriting $\mathbb{E}_Q[\varepsilon] - \mathbb{E}_{P_0}[\varepsilon] = \sum_x (\sqrt{P_0}(\varepsilon - \mu_\varepsilon))(\sqrt{P_0}(Q/P_0 - 1))$ and applying Cauchy–Schwarz gives the $\chi^2$ / ESS rescue; Hölder's inequality on $(P_0^{1/r} Q/P_0)(P_0^{1/s}|\varepsilon|)$ gives the general Rényi-$r$ rescue.
  - (6) Take $T = \max(4, 2B, 64 M/(\sigma B) + 4, 8/B)$, $p_1 = e^{-T}$, $q_1 = B/(2T) \le 1/4$, $P_0 = \mathrm{Bern}(p_1)$, $Q = \mathrm{Bern}(q_1)$, and $\varepsilon = (\sigma\sqrt{(1-p_1)/p_1}, -\sigma\sqrt{p_1/(1-p_1)})$. Then $\mathbb{E}_{P_0}[\varepsilon] = 0$, $\mathrm{Var}_{P_0}(\varepsilon) = \sigma^2$, $D_{\mathrm{KL}}(Q \| P_0) \le q_1 T = B/2 \le B$, while $e^{T/2} \ge T^2/8$ forces $\mathbb{E}_Q[\varepsilon] = \sigma\frac{q_1 - p_1}{\sqrt{p_1(1-p_1)}} \ge \frac{\sigma B T}{32} \ge M$ and equals $\sigma\sqrt{\chi^2(Q \| P_0)}$.
- **Theorem 3:** Factoring $e^{\beta g_{\max}}$ from numerator and denominator sends all non-maximizing weights $e^{\beta(g(x) - g_{\max})} \to 0$, proving $\mathbb{E}_{P_\beta}[u] \to \mathbb{E}_{P_0}[u \mid M_g] < \mathbb{E}_{P_0}[u]$ and yielding $\beta_{\mathrm{coll}} > 0$. Since $\frac{d}{d\beta}\mathbb{E}_{P_\beta}[u]\big|_0 = \mathrm{Cov}_{P_0}(u, g) > 0$, some $\beta_1 \in (0, \beta_{\mathrm{coll}})$ satisfies $\mathbb{E}_{P_{\beta_1}}[u] > \mathbb{E}_{P_0}[u]$. Continuity on compact $[0, \beta_{\mathrm{coll}}]$ gives a global maximizer $\beta^* \in (0, \beta_{\mathrm{coll}})$ (strictly interior since both endpoints are strictly suboptimal), so Fermat's theorem gives $\mathrm{Cov}_{P_{\beta^*}}(u, g) = 0$.
- **Theorem 4 & Theorem 5:** Expanding $\mathrm{Var}_{P_0}(\sum w_k \varepsilon_k)$ gives the covariance quadratic form; Cauchy–Schwarz $(\sum w_k)^2 \le K\sum w_k^2$ establishes the uniform minimum and echo-chamber floor. For $Q \le \alpha^{-1} P_0$, pointwise monotonicity of $\ln(Q/P_0) \le \ln(1/\alpha)$ and $Q^2/P_0 \le Q/\alpha$ proves both divergence bounds, with exact algebraic evaluation on $Q_E$. $\square$

---

## Quantitative Illustrations

Computed via `solved/goodhart_bounds.py`:

### Top-$\alpha$ Selection: Sub-Gaussian vs. Heavy-Tailed ($\sigma_\varepsilon = 1$)

| Selection fraction $\alpha$ | Max KL $\ln(1/\alpha)$ | Sub-Gaussian ceiling $\sqrt{2\ln(1/\alpha)}$ | Heavy-tail $\chi^2$/ESS ceiling $\sqrt{1/\alpha - 1}$ | Heavy-tail / Sub-Gaussian ratio |
|---:|---:|---:|---:|---:|
| 0.500 | 0.693 | 1.177 | 1.000 | 0.85$\times$ |
| 0.200 | 1.609 | 1.794 | 2.000 | 1.11$\times$ |
| 0.100 | 2.303 | 2.146 | 3.000 | 1.40$\times$ |
| 0.050 | 2.996 | 2.448 | 4.359 | 1.78$\times$ |
| 0.010 | 4.605 | 3.035 | 9.950 | 3.28$\times$ |
| 0.001 | 6.908 | 3.717 | 31.607 | 8.50$\times$ |

### Echo-Chamber Consensus Multiplier $\sqrt{\rho + (1-\rho)/K}$

| Correlation $\rho$ | Irreducible floor $\sqrt{\rho}$ | $K=1$ | $K=2$ | $K=4$ | $K=8$ | $K=32$ |
|---:|---:|---:|---:|---:|---:|---:|
| 0.00 | 0.0000 | 1.0000 | 0.7071 | 0.5000 | 0.3536 | 0.1768 |
| 0.25 | 0.5000 | 1.0000 | 0.7906 | 0.6614 | 0.5863 | 0.5229 |
| 0.50 | 0.7071 | 1.0000 | 0.8660 | 0.7906 | 0.7500 | 0.7181 |
| 0.80 | 0.8944 | 1.0000 | 0.9487 | 0.9220 | 0.9083 | 0.8979 |

### Non-Gaussian Goodhart Phase Transition ($P_0 = (0.60, 0.35, 0.05)$, $g = (0, 1, 2)$, $u = (0, 1, -2)$)

Baseline $\mathbb{E}_{P_0}[u] = +0.2500$, $\mathrm{Cov}_{P_0}(u, g) = +0.0375 > 0$, trap limit $\mathbb{E}_{P_0}[u \mid M_g] = -2.0000$:

| Tilt $\beta$ | $\mathbb{E}_{P_\beta}[u]$ | $\mathbb{E}_{P_\beta}[g]$ | $\mathrm{Cov}_{P_\beta}(u, g)$ | $D_{\mathrm{KL}}(P_\beta \| P_0)$ |
|---:|---:|---:|---:|---:|
| 0.0000 | $+0.2500$ | $0.4500$ | $+0.0375$ | $0.0000$ |
| **0.1490** ($\beta^*$) | **$+0.2529$** | $0.5039$ | **$0.0000$** | $0.0041$ |
| 0.5000 | $+0.2325$ | $0.6465$ | $-0.1249$ | $0.0510$ |
| 2.0000 | $-0.4857$ | $1.3600$ | $-0.7480$ | $0.9424$ |
| 5.0000 | $-1.8639$ | $1.9539$ | $-0.1309$ | $2.7188$ |

---

## Primary Literature & Novelty Boundary

- M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process expectations for large time, I*, Comm. Pure Appl. Math. **28** (1975), 1–47.
- R. T. Rockafellar and S. Uryasev, *Optimization of conditional value-at-risk*, J. Risk **2** (2000), 21–41.
- E.-M. El-Mhamdi and L. N. Hoang, *On Goodhart's law, with an application to value alignment*, arXiv:2410.09638 (2024).
- T. Kwa, D. Thomas, and A. Garriga-Alonso, *Catastrophic Goodhart: Regularizing RLHF with KL divergence does not mitigate heavy-tailed reward misspecification*, NeurIPS (2024), arXiv:2407.13303.

**Novelty scope:** Theorem 1 formalizes classical Gibbs–Donsker–Varadhan duality and exponential-family fluctuation–dissipation on finite probability spaces. Theorems 2–5 synthesize and machine-verify a unified non-asymptotic Goodhart framework: the exact Sanov Bernoulli-KL bounded-error bound, the elementary 2-state finite-variance Catastrophic Goodhart impossibility theorem for KL paired with its exact $\chi^2$/Kish-ESS and Rényi-$r$ Hölder rescues, the non-Gaussian finite-space Goodhart phase-transition theorem with exact zero-covariance optimality $\mathrm{Cov}_{P_{\beta^*}}(u, g) = 0$, the equicorrelated echo-chamber floor, and the simultaneous KL/$\chi^2$ CVaR duality bridge.
