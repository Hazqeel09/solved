# Feynman–Kac / Sequential Monte Carlo Particle Steering, Importance-Sampling Collapse, and Optimal Annealing Barriers

**Status:** `proof-draft` (all eight theorems machine-checked in Lean 4 / Mathlib in `formal/Formal/Physics/FeynmanKacSMC.lean`, with zero `sorry`, zero `admit`, and axioms audited to `[propext, Classical.choice, Quot.sound]`).

---

## 1. Problem Statement and Setting

Sequential Monte Carlo (SMC), Annealed Importance Sampling (AIS), and Feynman–Kac particle steering evolve weighted ensembles under Markov transition kernels $M_t$ and positive potential tilting functions $G_t > 0$ on a state space $\alpha$, aiming to sample a tilted target $Q$ or estimate its normalizing constant $Z = \mathbb{E}_P[g]$.

This entry establishes exact, non-asymptotic identities and impossibility barriers governing:
1. the discrete-time Feynman–Kac recursion and telescoping normalizing constant,
2. Kish's empirical effective sample size (ESS) envelope and uniformity/collapse rigidity,
3. exponential ESS collapse in unresampled Sequential Importance Sampling (SIS),
4. a non-asymptotic finite-sample Chatterjee–Diaconis KL sample-size barrier for importance sampling,
5. the sharp $D_2 \le V\Delta^2$ tempering bridge bound proving $T$-step SMC annealing collapses exponential Rényi-2 cost to $O(V\beta^2/T)$ together with the Cauchy–Schwarz optimal schedule, and
6. exact multinomial resampling variance, Law of Total Variance (Rao–Blackwellization), and exact $N$-sample importance-sampling relative variance $\chi^2(Q \| P)/N$.

---

## 2. Main Theorems

### Theorem 1 (`fk_telescoping_normalizer` — Exact Feynman–Kac Recursion & Telescoping Normalizer)
Given a finite initial distribution $\mu_0$ ($\sum \mu_0 = 1$), positive potentials $G_t > 0$, and Markov transition kernels $M_t \ge 0$ ($\sum_y M_t(x, y) = 1$), define $\gamma_0 = \mu_0$, $\gamma_{t+1}(y) = \sum_x \gamma_t(x) G_t(x) M_t(x, y)$, normalized predictive law $\eta_t(x) = \gamma_t(x) / \sum_z \gamma_t(z)$, and step normalizer $Z_t = \sum_x \eta_t(x) G_t(x)$. Then for every $t \ge 0$:
1. $\sum_x \gamma_t(x) > 0$ and $\sum_x \gamma_t(x) = \prod_{k=0}^{t-1} Z_k$,
2. $\sum_x \eta_t(x) = 1$ and $\eta_{t+1}(y) = \sum_x \frac{\eta_t(x) G_t(x)}{Z_t} M_t(x, y)$.

### Theorem 2 (`empirical_ess_bounds` — Kish Empirical ESS Sandwich & Rigidity)
For any $N \ge 1$ nonnegative weights $w_1, \dots, w_N \ge 0$ with $S = \sum_i w_i > 0$, define $\mathrm{ESS}(w) = S^2 / \sum_i w_i^2$ and $\mathrm{CV}^2(w) = \frac{1}{N}\sum_i (w_i / (S/N) - 1)^2$. Then:
1. $1 \le \mathrm{ESS}(w) \le N$,
2. $\mathrm{ESS}(w) = \frac{N}{1 + \mathrm{CV}^2(w)}$,
3. $\mathrm{ESS}(w) = N \iff \forall i,\, w_i = S/N$ (uniform weights),
4. $\mathrm{ESS}(w) = 1 \iff \exists i_0,\, \forall j \neq i_0,\, w_j = 0$ (complete single-particle collapse).

### Theorem 3 (`sis_exponential_ess_collapse` — Exponential ESS Collapse of Unresampled SIS)
For product trajectory laws $P^{\otimes T}(x) = \prod_{t=1}^T P_t(x_t)$ ($P_t > 0$) and $Q^{\otimes T}(x) = \prod_{t=1}^T Q_t(x_t)$:
1. $1 + \chi^2(Q^{\otimes T} \| P^{\otimes T}) = \prod_{t=1}^T (1 + \chi^2(Q_t \| P_t))$,
2. $D_2(Q^{\otimes T} \| P^{\otimes T}) = \sum_{t=1}^T D_2(Q_t \| P_t)$,
3. $\mathrm{relESS}(Q^{\otimes T} \| P^{\otimes T}) = \exp\bigl(-\sum_{t=1}^T D_2(Q_t \| P_t)\bigr)$,
4. If every step satisfies $D_2(Q_t \| P_t) \ge \delta$, then $\mathrm{relESS}(Q^{\otimes T} \| P^{\otimes T}) \le e^{-\delta T}$.

### Theorem 4 (`chatterjee_diaconis_kl_barrier` — Non-Asymptotic Chatterjee–Diaconis KL Barrier)
For finite $P > 0$, $Q \ge 0$, any sample count $N \ge 0$, and deviation $t > 0$, set $L := e^{\mathrm{KL}(Q \| P) - t}$, typical set $A_L := \{x : Q(x)/P(x) \ge L\}$, varentropy $V_Q := \mathrm{Var}_Q(\ln(Q/P))$, and $N$-sample importance estimator $\hat{Z}_N(\mathbf{1}_{A_L}) = \frac{1}{N}\sum_{i=1}^N \frac{Q(X_i)}{P(X_i)}\mathbf{1}_{A_L}(X_i)$. Then:
1. $Q(A_L) \ge 1 - V_Q / t^2$,
2. $P^{\otimes N}(\forall i,\, X_i \notin A_L) \ge 1 - N\,e^{t - \mathrm{KL}(Q \| P)}$,
3. $\mathbb{E}_{P^{\otimes N}}\bigl[|\hat{Z}_N(\mathbf{1}_{A_L}) - Q(A_L)|\bigr] \ge \max(0, 1 - V_Q / t^2)\cdot\max(0, 1 - N\,e^{t - \mathrm{KL}(Q \| P)})$.

In particular, setting $t = \sqrt{2 V_Q}$ proves that $N \le \frac{1}{2}\exp(\mathrm{KL}(Q \| P) - \sqrt{2 V_Q})$ forces $L^1$ estimation error $\ge 1/4$: **importance sampling strictly requires $N = \Omega(\exp(\mathrm{KL}(Q \| P) - \sqrt{2 V_Q}))$ samples**.

### Theorem 5 (`smc_annealing_bridge_collapse` — Sharp Tempering Rényi-2 Collapse & Optimal Schedule)
Let $P_\gamma(x) \propto P_0(x) e^{-\gamma U(x)}$ be the Gibbs tempering curve ($P_0 > 0$) with $\sup_\gamma \mathrm{Var}_{P_\gamma}(U) \le V$:
1. **Sharp per-step Rényi-2 bound (exact on Gaussians):** For all $\gamma \in \mathbb{R}$ and $\Delta \ge 0$,
$$
D_2(P_{\gamma + \Delta} \| P_\gamma) = \Lambda(\gamma + 2\Delta) + \Lambda(\gamma) - 2\Lambda(\gamma + \Delta) \le V\,\Delta^2.
$$
2. **$T$-step SMC annealing collapse:** Along uniform spacing $\beta_k = k \beta / T$ ($\beta \ge 0$, $T \ge 1$), cumulative Rényi-2 cost collapses as $1/T$:
$$
\sum_{k=0}^{T-1} D_2(P_{\beta_{k+1}} \| P_{\beta_k}) \le \frac{V \beta^2}{T}.
$$
3. **Cauchy–Schwarz optimal schedule:** For positive local variance weights $v_1, \dots, v_T > 0$ and $\sum_{t=1}^T \Delta_t = \beta$,
$$
\sum_{t=1}^T v_t\,\Delta_t^2 \ge \frac{\beta^2}{\sum_{t=1}^T v_t^{-1}},
$$
attained uniquely by $\Delta_t^* = \beta\, v_t^{-1} / \sum_j v_j^{-1}$.

### Theorem 6 (`multinomial_resampling_variance` — Exact Multinomial Resampling Penalty)
Drawing $M \ge 1$ i.i.d. indices from normalized particle weights $w \in \Delta(\mathrm{Fin}\,N)$ preserves expectation $\mathbb{E}_{w^{\otimes M}}[\hat{f}_{\mathrm{res}}] = \mathbb{E}_w[f]$ and adds exact conditional variance $\mathrm{Var}_{w^{\otimes M}}(\hat{f}_{\mathrm{res}}) = \mathrm{Var}_w(f)/M \ge 0$.

### Theorem 7 (`rao_blackwell_variance_drop` — Exact Law of Total Variance / Rao–Blackwellization)
For any nonnegative weights $p$ on $\alpha$, statistic $T : \alpha \to \gamma$, and function $f : \alpha \to \mathbb{R}$ with conditional expectation $\hat{f}(x) = \mathbb{E}_p[f \mid T = T(x)]$:
$$
\mathbb{E}_p[\hat{f}] = \mathbb{E}_p[f], \qquad \mathrm{Var}_p(f) = \mathrm{Var}_p(\hat{f}) + \mathbb{E}_p\bigl[(f - \hat{f})^2\bigr], \qquad \mathrm{Var}_p(\hat{f}) \le \mathrm{Var}_p(f).
$$

### Theorem 8 (`is_normalizer_variance_identity` — Exact IS Normalizer Relative Variance = $\chi^2 / N$)
For $N \ge 1$ i.i.d. draws from $P > 0$, weights $g$ with $Z = \mathbb{E}_P[g] > 0$, target $Q(x) = P(x) g(x)/Z$, and estimator $\hat{Z}_N = \frac{1}{N}\sum_{i=1}^N g(X_i)$:
$$
\mathbb{E}_{P^{\otimes N}}[\hat{Z}_N] = Z, \qquad \frac{\mathrm{Var}_{P^{\otimes N}}(\hat{Z}_N)}{Z^2} = \frac{\chi^2(Q \| P)}{N},
$$
so relative variance $\le \varepsilon^2 \iff N \ge \chi^2(Q \| P)/\varepsilon^2$.

---

## 3. Exact Worked Examples (`solved/feynman_kac_smc.py`)

### 3.1 Exponential SIS Collapse vs. Polynomial SMC Annealing Bridge

**Unresampled SIS** with per-step $P_t = (1/2, 1/2)$, $Q_t = (3/4, 1/4)$ ($\chi^2 = 1/4$, $D_2 = \ln(5/4) \approx 0.2231$):

| Horizon $T$ | $1 + \chi^2(Q^{\otimes T} \| P^{\otimes T})$ | $D_2(Q^{\otimes T} \| P^{\otimes T})$ | $\mathrm{relESS}$ |
|---:|---:|---:|---:|
| $1$ | $1.2500$ | $0.2231$ | $8.000 \times 10^{-1}$ |
| $4$ | $2.4414$ | $0.8926$ | $4.096 \times 10^{-1}$ |
| $8$ | $5.9605$ | $1.7851$ | $1.678 \times 10^{-1}$ |
| $16$ | $35.5271$ | $3.5703$ | $2.815 \times 10^{-2}$ |
| $32$ | $1262.1774$ | $7.1406$ | $7.923 \times 10^{-4}$ |

**$T$-step SMC annealing bridge** on $P_0 = (\tfrac{1}{4}, \tfrac{1}{4}, \tfrac{1}{4}, \tfrac{1}{4})$, $U = (0, 1, 2, 4)$, $\beta = 4.0$ (Popoviciu variance ceiling $V = 4.0$):

| Steps $T$ | $\max_k D_2(\text{step } k)$ | $\min_k \mathrm{relESS}(\text{step } k)$ | $\sum_k D_2$ | Ceiling $V\beta^2 / T$ |
|---:|---:|---:|---:|---:|
| $1$ | $1.34967$ | $0.25933$ | $1.34967$ | $64.00000$ |
| $2$ | $1.11833$ | $0.32683$ | $1.22707$ | $32.00000$ |
| $4$ | $0.69008$ | $0.50153$ | $0.95486$ | $16.00000$ |
| $8$ | $0.31288$ | $0.73134$ | $0.63242$ | $8.00000$ |
| $16$ | $0.10733$ | $0.89823$ | $0.36941$ | $4.00000$ |
| $32$ | $0.03081$ | $0.96966$ | $0.19998$ | $2.00000$ |

### 3.2 Non-Asymptotic Chatterjee–Diaconis Oracle

On $P = (0.99, 0.01)$ vs. $Q = (0.05, 0.95)$ ($\mathrm{KL} = 4.1769$, $V_Q = 2.7001$, $t = 2.0$, $L = 8.82$, $Q(A_L) = 0.950 \ge 0.325$):
- $N = 1$: lower bound $0.2881 \le \text{exact } L^1\text{ error } 1.8810$,
- $N = 2$: lower bound $0.2513 \le \text{exact } L^1\text{ error } 1.8622$,
- $N = 4$: lower bound $0.1776 \le \text{exact } L^1\text{ error } 1.8251$,
- $N = 8$: lower bound $0.0302 \le \text{exact } L^1\text{ error } 1.7532$.

---

## 4. Primary Literature & Attribution

- **Del Moral (2004)**, *Feynman–Kac Formulae: Genealogical and Interacting Particle Systems with Applications* (Springer); **Del Moral, Doucet & Jasra (2012)**, *Bernoulli* 18(1), 252–278: Feynman–Kac particle models and adaptive ESS resampling (Theorems 1, 2, 6).
- **Neal (2001)**, *Statistics and Computing* 11, 125–139: Annealed Importance Sampling (Theorems 3, 5).
- **Chatterjee & Diaconis (2018)**, *Annals of Applied Probability* 28(2), 1099–1135: sample size required in importance sampling via KL divergence and varentropy (Theorem 4).
- **Sivak & Crooks (2012)**, *Physical Review Letters* 108, 190602; **Syed, Bouchard-Côté, Deligiannidis & Doucet (2022)**, *JRSS-B* 84(2): thermodynamic length and optimal annealing schedules (Theorem 5).
- **Kish (1965)**, *Survey Sampling* (Wiley); **Rao (1945)** / **Blackwell (1947)**: effective sample size and Rao–Blackwell conditioning (Theorems 2, 7, 8).

**Novelty label:** Certified unifying formalization. The finite-sample closed-form Chatterjee–Diaconis Chebyshev/Markov $L^1$ barrier (Theorem 4), the exact symmetric second-difference tempering proof $D_2(P_{\gamma+\Delta}\|P_\gamma) \le V\Delta^2$ with Gaussian-sharp constant $1$ (Theorem 5), and the complete Feynman–Kac / ESS / resampling / Rao–Blackwell suite are consolidated here in one axiom-audited Lean 4 / Mathlib kernel development.
