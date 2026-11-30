# Surrogate-Paradox Correlation Geometry, Simpson Reversal Cones, and Partial-Identification Bounds

## Problem Statement and Prior Literature

Surrogate endpoints and computational scoring proxies frequently show positive correlation with both an intervention and a true clinical or physical outcome, yet fail to preserve the direction of the intervention's net effect on the true outcome—a phenomenon formalized as the **surrogate paradox**. Closely related causal-identification barriers govern stratum-confounded aggregation (Simpson's paradox) and missing-data partial identification.

Primary foundations in the literature include:
- **The surrogate paradox and consistent-surrogate criteria:** Chen, Geng, and Jia (2007), *Criteria for surrogate end points*, J. R. Stat. Soc. Ser. B 69(5):919–932 ([DOI:10.1111/j.1467-9868.2007.00617.x](https://doi.org/10.1111/j.1467-9868.2007.00617.x)).
- **Nonparametric partial identification under missing data:** Manski (1990), *Nonparametric Bounds on Treatment Effects*, Am. Econ. Rev. 80(2):319–323 ([https://www.jstor.org/stable/2006592](https://www.jstor.org/stable/2006592)).

### What Is Proved Here (Exact Geometric Boundaries and Constructive Witnesses)

Every claim below is machine-checked from first principles in Lean 4.34.1 / Mathlib with zero `sorry`s and standard axioms only (`[propext, Classical.choice, Quot.sound]`):

1. **Exact $3 \times 3$ Correlation-Cone Surrogate Paradox Barrier (`surrogate_paradox_cone`):**
   On any finite weighted probability space with unit-variance variables $(T, S, Y)$:
   $$(\rho_{TY} - \rho_{TS}\rho_{SY})^2 \le (1 - \rho_{TS}^2)(1 - \rho_{SY}^2).$$
   Consequently, $\rho_{TS} > 0$ and $\rho_{SY} > 0$ guarantee $\rho_{TY} > 0$ **if and only if** $\rho_{TS}^2 + \rho_{SY}^2 > 1$. Whenever $\rho_{TS}^2 + \rho_{SY}^2 \le 1$ (e.g., $\rho_{TS} = \rho_{SY} = 0.7$, $\rho_{TS}^2 + \rho_{SY}^2 = 0.98 < 1$), an explicit 4-point uniform probability witness attains $\rho_{TY} = \rho_{TS}\rho_{SY} - \sqrt{(1 - \rho_{TS}^2)(1 - \rho_{SY}^2)} \le 0$ (strictly negative whenever $\rho_{TS}^2 + \rho_{SY}^2 < 1$).

2. **Exact Linear Mediation / Prentice Decomposition (`mediation_prentice_decomp`):**
   For centered weighted orthogonal projections with $\mathrm{Var}(T) > 0$, $\beta_{YT} = \beta_{YS\cdot T}\beta_{ST} + \beta_{YT\cdot S}$. The Prentice criterion ($\beta_{YT\cdot S} = 0$) guarantees sign preservation, while sign reversal occurs iff $\beta_{YT\cdot S} < -\beta_{YS\cdot T}\beta_{ST}$.

3. **Exact Two-Stratum Simpson Reversal Cone (`simpson_reversal_cone`):**
   With positive within-stratum treatment effects $\delta_1, \delta_2 > 0$, baselines $b_1, b_2$, and treated/control stratum shares $p, q \in [0, 1]$,
   $$\Delta_{\mathrm{agg}} = p\delta_1 + (1 - p)\delta_2 + (p - q)(b_1 - b_2).$$
   Balanced assignment ($p = q$) rules out reversal ($\Delta_{\mathrm{agg}} \ge \min(\delta_1, \delta_2) > 0$), while reversal ($\Delta_{\mathrm{agg}} < 0$) forces $b_1 \neq b_2$ and $|p - q| > \frac{\min(\delta_1, \delta_2)}{|b_1 - b_2|}$, attained at $p = 0, q = 1$ whenever $b_1 - b_2 > \delta_2$.

4. **Exact Manski Partial-Identification Sandwich & 50%-Missingness Wall (`manski_partial_id_bounds`):**
   For bounded outcomes $Y \in [a, b]$ with missingness rates $q_1, q_0 \in [0, 1]$, the sharp ATE identification interval has width $(b - a)(q_1 + q_0)$, positive ATE is nonparametrically identified **if and only if** $(1 - q_1)(\mu_{\mathrm{obs},1} - a) + (1 - q_0)(b - \mu_{\mathrm{obs},0}) > b - a$, and **whenever $q_1 + q_0 \ge 1$, strict positive sign identification is universally impossible regardless of the observed data**.

5. **Unmeasured-Confounding Sensitivity Floor (`confounding_bias_threshold`):**
   Under $\tau_{\mathrm{naive}} = \tau + \gamma \rho_{TU}$ with $|\rho_{TU}| \le 1$, explaining away an observed positive effect $\tau_{\mathrm{naive}} > 0$ ($\tau \le 0$) requires both $\gamma \rho_{TU} \ge \tau_{\mathrm{naive}}$ and $|\gamma| \ge \tau_{\mathrm{naive}}$.

## Verification

- **Lean 4.34.1 / Mathlib:** All five theorems are formally verified in [`Formal/Stats/SurrogateParadox.lean`](../../formal/Formal/Stats/SurrogateParadox.lean) and audited in [`FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
- **Exact rational & floating-point certificates:** Implemented in [`solved/surrogate_paradox.py`](../../solved/surrogate_paradox.py) and tested in [`tests/test_surrogate_paradox.py`](../../tests/test_surrogate_paradox.py).
