# Assay Reproducibility Attenuation, Optional Stopping, and Anytime-Valid $e$-Value Barriers

## Problem Statement

Establish five sharp quantitative laws governing experimental measurement reliability, predictive benchmarking ceilings under noisy targets, and safe sequential hypothesis testing:

1. Prove the exact Shrout–Fleiss $\mathrm{ICC}(1, k)$ Spearman–Brown prophecy formula, exact minimum-replicate inversion for a target reliability $\rho^*$, and strict diminishing marginal returns.
2. Prove the exact assay-noise $R^2$ attenuation identity $R^2(\hat{Y}, Y_{\mathrm{obs}}) = \rho_Y \cdot R^2(\hat{Y}, Y_{\mathrm{true}}) \le \rho_Y$ and irreducible MSE floor $\mathrm{MSE} \ge \mathrm{Var}(\varepsilon)$ for noisy experimental targets $Y_{\mathrm{obs}} = Y_{\mathrm{true}} + \varepsilon$.
3. Prove **Doob's Optional Stopping Theorem** and **Ville's Maximal Inequality** from first principles on finite discrete-time filtrations for nonnegative supermartingales.
4. Prove $e$-value convex-mixture merging, Growth-Rate Optimal (GRO / Kelly) exact likelihood-ratio optimality $\mathbb{E}_Q[\ln E] \le \mathrm{KL}(Q \| P)$, and the **exact logarithmic hindsight regret bound** for convex mixtures of $e$-values.
5. Construct an explicit 2-step optional-stopping counterexample showing exact Type-I error inflation from $\alpha$ to $2\alpha - \alpha^2 > \alpha$ for naive fixed-horizon $p$-values.

## Literature Context and Novelty Boundaries

- Intraclass correlation and Spearman–Brown prophecy (Shrout and Fleiss, *Psychol. Bull.* **86** (1979), 420–428), correlation attenuation under measurement error (Spearman, *Am. J. Psychol.* **15** (1904), 72–101), Ville's maximal inequality (Ville, 1939), and anytime-valid $e$-values / GRO optimality (Grünwald, de Heide, and Koolen, *JRSS-B* **86** (2024), 1091–1128; Ramdas et al., *Statist. Sci.* **38** (2023), 576–601) are primary references.
- **What is unified and machine-checked in this entry:**
  1. Complete first-principles Lean 4 formalization of **Doob's optional stopping theorem and Ville's maximal inequality** on arbitrary finite discrete-time filtrations without measure-theoretic axioms beyond Mathlib's core logic.
  2. Unified quantitative link between **assay-noise $R^2$ attenuation** (Theorem 22.2), **Spearman–Brown replicate budgeting** (Theorem 22.1), and **anytime-valid $e$-value mixture regret** $\max_m(\mathbb{E}_Q[\ln E_m] + \ln w_m) \le \mathbb{E}_Q[\ln E_{\mathrm{mix}}] \le \mathrm{KL}(Q \| P)$ (Theorem 22.4).

## Main Theorems

### Theorem 22.1 (Spearman–Brown $\mathrm{ICC}(1, k)$ Inversion & Diminishing Returns)

For $\sigma_b^2, \sigma_w^2 > 0$, $\rho = \sigma_b^2/(\sigma_b^2 + \sigma_w^2) \in (0, 1)$, and $k \ge 1$:

$$\mathrm{ICC}(1, k) = \frac{k\rho}{1 + (k - 1)\rho}, \qquad \mathrm{ICC}(1, k) \ge \rho^* \iff k \ge \frac{\rho^*(1 - \rho)}{\rho(1 - \rho^*)},$$

with strictly decreasing positive increments $\mathrm{ICC}(1, k+1) - \mathrm{ICC}(1, k) = \frac{\rho(1-\rho)}{(1+(k-1)\rho)(1+k\rho)}$.

### Theorem 22.2 (Assay-Noise $R^2$ Attenuation Ceiling & MSE Floor)

For $Y_{\mathrm{obs}} = Y_{\mathrm{true}} + \varepsilon$ with $\mathrm{Cov}(Y_{\mathrm{true}}, \varepsilon) = \mathrm{Cov}(\hat{Y}, \varepsilon) = 0$ and $\rho_Y = \mathrm{Var}(Y_{\mathrm{true}})/(\mathrm{Var}(Y_{\mathrm{true}}) + \mathrm{Var}(\varepsilon))$:

$$R^2(\hat{Y}, Y_{\mathrm{obs}}) = \rho_Y \cdot R^2(\hat{Y}, Y_{\mathrm{true}}) \le \rho_Y = R^2(Y_{\mathrm{true}}, Y_{\mathrm{obs}}),$$

and when $\mathbb{E}[\varepsilon] = 0$, $\mathbb{E}[(\hat{Y} - Y_{\mathrm{obs}})^2] = \mathbb{E}[(\hat{Y} - Y_{\mathrm{true}})^2] + \mathrm{Var}(\varepsilon) \ge \mathrm{Var}(\varepsilon)$.

### Theorem 22.3 (Optional Stopping & Ville's Maximal Inequality)

For any nonnegative supermartingale $M_0, \dots, M_T \ge 0$ on a finite filtration and any threshold $c > 0$, letting $\tau(\omega) = \min\{t \le T : M_t(\omega) \ge c\}$ (or $T$):

$$\mathbb{E}_P[M_\tau] \le \mathbb{E}_P[M_0], \qquad P\bigl(\exists t \le T,\, M_t \ge c\bigr) \le \frac{\mathbb{E}_P[M_0]}{c}.$$

### Theorem 22.4 ($e$-Value Merging, GRO Optimality & Logarithmic Mixture Regret)

For positive $e$-values $E_1, \dots, E_M$ ($\mathbb{E}_P[E_m] \le 1$) and weights $w_m > 0$ ($\sum w_m = 1$), $E_{\mathrm{mix}} = \sum w_m E_m$ is a valid $e$-value and satisfies:

$$\forall m,\quad \mathbb{E}_Q[\ln E_m] + \ln w_m \le \mathbb{E}_Q[\ln E_{\mathrm{mix}}] \le \mathrm{KL}(Q \| P) = \mathbb{E}_Q[\ln(Q / P)].$$

### Theorem 22.5 (Sequential Peeking $p$-Value Inflation)

Peeking across two independent level-$\alpha$ stages ($\alpha \in (0, 1)$) inflates Type-I error from $\alpha$ to $2\alpha - \alpha^2 > \alpha$ strictly.

## Verification

- Formal Lean 4.34.1 / Mathlib proofs: [`Formal.Stats.Reliability`](../../formal/Formal/Stats/Reliability.lean) (audited strictly against `[propext, Classical.choice, Quot.sound]` in [`FormalTests.Axioms`](../../formal/FormalTests/Axioms.lean)).
- Exact rational certificates and tests: [`solved/reliability.py`](../../solved/reliability.py) and [`tests/test_reliability.py`](../../tests/test_reliability.py).
