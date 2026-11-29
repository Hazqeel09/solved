# Exact Non-Asymptotic Free-Energy Perturbation, Bennett Acceptance Ratio, and Jarzynski Bias Barriers

**Status:** proof-draft (complete Lean 4 / Mathlib formalization; independent mathematical review pending)

## Problem Statement and Context

Computing free-energy differences $\Delta F = F_1 - F_0 = -\beta^{-1}\ln(Z_1 / Z_0)$ between thermodynamic ensembles $P_0(x) \propto e^{-\beta U_0(x)}$ and $P_1(x) \propto e^{-\beta U_1(x)}$ is the mathematical backbone of alchemical free-energy perturbation (Zwanzig 1954), nonequilibrium work relations (Jarzynski 1997; Crooks 1999), bidirectional bridge sampling (Bennett 1976; Shirts–Chodera 2008), thermodynamic integration, and Feynman–Kac / sequential Monte Carlo steering.

In finite samples, the exponential Zwanzig / Jarzynski estimator $\widehat{\Delta F}_N = -\beta^{-1}\ln\bigl(\frac{1}{N}\sum_{i=1}^N e^{-\beta W_i}\bigr)$ exhibits systematic positive bias $\mathrm{Bias}_N = \mathbb{E}[\widehat{\Delta F}_N] - \Delta F \ge 0$ (Gore–Ritort–Bustamante *PNAS* 2003; Rohwer–Angeletti–Touchette *PRE* 2015), while unidirectional importance sampling suffers variance blow-up governed by $\chi^2(P_1 \| P_0)$.

Here we formalize and machine-verify in Lean 4 / Mathlib a unified, exact non-asymptotic foundation on finite state spaces covering:
1. Zwanzig's identity, exact forward/reverse dissipated work as KL divergences, the two-sided free-energy bracket, and Jeffreys hysteresis;
2. The Crooks fluctuation ratio and general Bennett bridge identity;
3. Strict monotonicity and uniqueness of the Bennett Acceptance Ratio (BAR) Fermi root $C = \Delta F$;
4. Exact Cauchy–Schwarz minimax variance optimality of Bennett's bridge weight $w_{\mathrm{BAR}} = P_0 / (P_0 + P_1)$ and universal dominance of bidirectional BAR over both forward and reverse unidirectional FEP;
5. Exact non-negativity, 1-sample dissipated-work identity, and **non-asymptotic leave-one-out monotone decay** $\mathrm{Bias}_{N+1} \le \mathrm{Bias}_N$ for **all** $N \ge 1$ and **all** positive work distributions;
6. Exact thermodynamic integration, Helmholtz free-energy concavity $F''(\lambda) = -\beta\mathrm{Var}_{P_\lambda}(\Delta U) \le 0$, per-window KL quadratic scaling, and equal-spacing $1/M^2$ alchemical staging collapse.

---

## Main Theorems

Let $X$ be a finite non-empty state space, $\beta > 0$, $U_0, U_1 : X \to \mathbb{R}$, $\Delta U = U_1 - U_0$, $P_k(x) = e^{-\beta U_k(x)} / Z_k$, $F_k = -\beta^{-1}\ln Z_k$, and $\Delta F = F_1 - F_0$.

### Theorem 1 (Zwanzig FEP, Second Law, Two-Sided Bracket, & Jeffreys Hysteresis)
1. $\mathbb{E}_{P_0}[e^{-\beta\Delta U}] = e^{-\beta\Delta F}$;
2. $\beta\bigl(\mathbb{E}_{P_0}[\Delta U] - \Delta F\bigr) = D_{\mathrm{KL}}(P_0 \| P_1) \ge 0$ and $\beta\bigl(\Delta F - \mathbb{E}_{P_1}[\Delta U]\bigr) = D_{\mathrm{KL}}(P_1 \| P_0) \ge 0$;
3. $\mathbb{E}_{P_1}[\Delta U] \le \Delta F \le \mathbb{E}_{P_0}[\Delta U]$ and $\beta\bigl(\mathbb{E}_{P_0}[\Delta U] - \mathbb{E}_{P_1}[\Delta U]\bigr) = D_{\mathrm{KL}}(P_0 \| P_1) + D_{\mathrm{KL}}(P_1 \| P_0)$.

### Theorem 2 (Crooks Fluctuation Ratio & General Bennett Bridge Identity)
For every $x \in X$ and every positive bridge function $w : X \to \mathbb{R}_{>0}$:
$$
\frac{P_0(x)}{P_1(x)} = e^{\beta(\Delta U(x) - \Delta F)}, \qquad
\ln\frac{P_0(x)}{P_1(x)} = \beta(\Delta U(x) - \Delta F), \qquad
e^{-\beta\Delta F} = \frac{\mathbb{E}_{P_0}[w\,e^{-\beta\Delta U}]}{\mathbb{E}_{P_1}[w]}.
$$

### Theorem 3 (Exact BAR Fermi Equation & Unique Root)
With $f(u) = (1 + e^u)^{-1}$, the BAR residual
$$
R(C) \;=\; \mathbb{E}_{P_0}\bigl[f(\beta(\Delta U - C))\bigr] - \mathbb{E}_{P_1}\bigl[f(\beta(C - \Delta U))\bigr]
$$
is strictly increasing on $\mathbb{R}$ and satisfies $R(C) = 0 \iff C = \Delta F$.

### Theorem 4 (Minimax Variance Optimality of Bennett's Bridge Weight)
Define the Bennett harmonic overlap $O_{\mathrm{BAR}}(p, q) = \sum_x \frac{2 p(x) q(x)}{p(x) + q(x)}$ and bridge variance factor $V(p, q; w) = \frac{\sum_x w(x)^2 q(x)(p(x) + q(x))/p(x)}{(\sum_x w(x) q(x))^2} - 2$. For every positive $w$:
$$
V(p, q; w) \;\ge\; \frac{2}{O_{\mathrm{BAR}}(p, q)} - 2 \;=\; V\!\left(p, q; \frac{p}{p + q}\right).
$$

### Theorem 5 (Overlap Sandwich & Bidirectional BAR Dominance over Unidirectional FEP)
With Bhattacharyya affinity $B(p, q) = \sum_x \sqrt{p(x) q(x)}$:
$$
1 - \mathrm{TV}(p, q) \;\le\; O_{\mathrm{BAR}}(p, q) \;\le\; B(p, q) \;\le\; 1,
\qquad
0 \;\le\; \frac{2}{O_{\mathrm{BAR}}(p, q)} - 2 \;\le\; \min\bigl(\chi^2(q \| p),\; \chi^2(p \| q)\bigr).
$$

### Theorem 6 (Finite-Sample Jarzynski Bias: Non-Negativity, 1-Sample KL, & Leave-One-Out Monotonicity)
For any $N \ge 1$, base distribution $p$, and positive importance weight $Y : X \to \mathbb{R}_{>0}$, define
$$
\mathrm{Bias}_N(p, Y) \;=\; -\sum_{\mathbf{x} \in X^N} p^{\otimes N}(\mathbf{x})\,\ln\!\left(\frac{1}{N}\sum_{i=1}^N Y(x_i)\right).
$$
1. If $\mathbb{E}_p[Y] = 1$, then $\mathrm{Bias}_N(p, Y) \ge 0$ for every $N \ge 1$;
2. For $N = 1$ and $Y = q / p$, $\mathrm{Bias}_1(p, q/p) = D_{\mathrm{KL}}(p \| q)$ (exact dissipated work);
3. **(Exact Leave-One-Out Monotone Decay):** For **every** $N \ge 1$ and **every** positive $Y : X \to \mathbb{R}_{>0}$ (with zero moment or tail restrictions),
   $$
   \mathrm{Bias}_{N+1}(p, Y) \;\le\; \mathrm{Bias}_N(p, Y).
   $$

### Theorem 7 (Thermodynamic Integration, Helmholtz Concavity, & Alchemical Staging Collapse)
Along the linear alchemical path $U_\lambda(x) = U_0(x) + \lambda\Delta U(x)$ with $P_\lambda = \mathrm{boltzPMF}(\beta, U_\lambda)$ and $F(\lambda) = -\beta^{-1}\ln Z(\lambda)$:
1. $F'(\lambda) = \mathbb{E}_{P_\lambda}[\Delta U]$ and $\frac{d}{d\lambda}\mathbb{E}_{P_\lambda}[\Delta U] = -\beta\,\mathrm{Var}_{P_\lambda}(\Delta U) \le 0$;
2. $F(1) - F(0) = \int_0^1 \mathbb{E}_{P_\lambda}[\Delta U]\,d\lambda$;
3. If $\mathrm{Var}_{P_\lambda}(\beta\Delta U) \le V$ on $[\lambda_1, \lambda_2]$ ($\lambda_1 \le \lambda_2$), then $D_{\mathrm{KL}}(P_{\lambda_2} \| P_{\lambda_1}) \le \frac{1}{2} V(\lambda_2 - \lambda_1)^2$;
4. Across $M \ge 1$ stages with step widths $\sum_{k=1}^M \delta_k = 1$, the total staging KL bound $\frac{1}{2} V \sum_k \delta_k^2$ is minimized at uniform spacing $\delta_k = 1/M$, collapsing total KL to $\le V/(2M)$ and per-window KL to $\le V/(2M^2)$.

---

## Proof Outlines

- **Theorems 1–3:** Direct Boltzmann algebra establishes $\mathbb{E}_{P_0}[e^{-\beta\Delta U}] = Z_1 / Z_0 = e^{-\beta\Delta F}$, $\ln(P_0/P_1) = \beta(\Delta U - \Delta F)$, and the bridge identity. Since $f(u) = (1 + e^u)^{-1}$ is strictly decreasing, $C \mapsto \mathbb{E}_{P_0}[f(\beta(\Delta U - C))] - \mathbb{E}_{P_1}[f(\beta(C - \Delta U))]$ is strictly increasing, and the Crooks ratio implies term-by-term equality $P_0(x)f(\beta(\Delta U(x) - \Delta F)) = P_1(x)f(\beta(\Delta F - \Delta U(x)))$.
- **Theorems 4–5:** Cauchy–Schwarz on $a(x) = \sqrt{pq/(p+q)}$ and $b(x) = w\sqrt{q(p+q)/p}$ proves $V(p, q; w) \ge (\sum \frac{pq}{p+q})^{-1} - 2 = \frac{2}{O_{\mathrm{BAR}}} - 2$, with equality at $w = p/(p+q)$. Evaluating $V$ at the constant bridge $w \equiv 1$ gives $V(p, q; 1) = \chi^2(q \| p)$, and symmetry of $O_{\mathrm{BAR}}$ yields $\frac{2}{O_{\mathrm{BAR}}} - 2 \le \min(\chi^2(q \| p), \chi^2(p \| q))$.
- **Theorem 6:** Applying $\ln u \le u - 1$ pointwise and coordinating via `Fin.succAbove` proves $\mathrm{Bias}_N \ge 0$. For Theorem 6(3), each $(N+1)$-sample average equals the uniform average of its $N+1$ leave-one-out $N$-sample averages $\bar{Y}_N^{(-k)}$; applying $\ln(\bar{Y}_N^{(-k)} / \bar{Y}_{N+1}) \le \bar{Y}_N^{(-k)}/\bar{Y}_{N+1} - 1$ and summing over $k$ yields $\frac{1}{N+1}\sum_k \ln \bar{Y}_N^{(-k)} \le \ln \bar{Y}_{N+1}$, and integrating over $p^{\otimes(N+1)}$ via the coordinate-splitting bijection `Fin (N+1) → X ≃ X × (Fin N → X)` proves $\mathrm{Bias}_{N+1} \le \mathrm{Bias}_N$.
- **Theorem 7:** Identifying $P_\lambda = \mathrm{gibbsTilt}(P_0, -\beta\Delta U, \lambda)$ directly invokes `gibbs_fluctuation_dissipation` from [`Formal/Stats/GoodhartBounds.lean`](../../formal/Formal/Stats/GoodhartBounds.lean), the Fundamental Theorem of Calculus gives Thermodynamic Integration, the Mean Value Theorem on $s \mapsto \frac{1}{2} V s^2 - D_{\mathrm{KL}}(P_{\lambda_1 + s} \| P_{\lambda_1})$ gives the per-window quadratic KL bound, and Cauchy–Schwarz $(\sum \delta_k)^2 \le M \sum \delta_k^2$ gives equal-spacing optimality. $\square$

---

## Quantitative Illustrations

Computed via `solved/jarzynski_fep.py`:

### Bidirectional BAR vs. Unidirectional FEP on Asymmetric Shift $P_0 = (1-\epsilon, \epsilon) \to P_1 = (\tfrac{1}{2}, \tfrac{1}{2})$

| $\epsilon$ | Harmonic overlap $O_{\mathrm{BAR}}$ | Optimal BAR variance factor | Forward FEP $\chi^2(P_1 \| P_0)$ | Reverse FEP $\chi^2(P_0 \| P_1)$ |
|---:|---:|---:|---:|---:|
| 0.500 | 1.0000 | 0.000 | 0.000 | 0.000 |
| 0.100 | 0.8095 | 0.471 | 1.778 | 0.640 |
| 0.010 | 0.6840 | 0.924 | 24.253 | 0.960 |
| 0.001 | 0.6684 | **0.992** | **249.250** | 0.996 |

### Exact Leave-One-Out Monotone Decay of Jarzynski Bias ($P_0 = (0.8, 0.2)$, $P_1 = (0.2, 0.8)$)

| $N$ | 1 ($= D_{\mathrm{KL}}$) | 2 | 3 | 4 | 5 | 6 | 8 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $\mathrm{Bias}_N$ | 0.831777 | 0.590570 | 0.445880 | 0.350787 | 0.284751 | 0.237024 | 0.174153 | 0.135729 |

### Multi-Window Alchemical Staging KL Collapse ($U_0 = (0, 1, 3)$, $U_1 = (4, 1, 0)$, $\beta = 1$)

| Windows $M$ | Max per-window KL ($\propto M^{-2}$) | Total staged KL ($\propto M^{-1}$) | $M e^{\max \mathrm{KL}}$ |
|---:|---:|---:|---:|
| 1 | 2.133796 | 2.133796 | 8.447 |
| 2 | 0.756889 | 1.166269 | 4.263 |
| 4 | 0.190828 | 0.593096 | 4.841 |
| 8 | 0.049627 | 0.299141 | 8.407 |
| 16 | 0.012399 | 0.150216 | 16.200 |

---

## Primary Literature & Novelty Boundary

- R. W. Zwanzig, *High-temperature equation of state by a perturbation method. I. Nonpolar gases*, J. Chem. Phys. **22** (1954), 1420–1426.
- C. H. Bennett, *Efficient estimation of free energy differences from Monte Carlo data*, J. Comput. Phys. **22** (1976), 245–268.
- C. Jarzynski, *Nonequilibrium equality for free energy differences*, Phys. Rev. Lett. **78** (1997), 2690–2693.
- G. E. Crooks, *Entropy production fluctuation theorem and the nonequilibrium work relation for free energy differences*, Phys. Rev. E **60** (1999), 2721–2726.
- J. Gore, F. Ritort, and C. Bustamante, *Bias and error in estimates of equilibrium free-energy differences from nonequilibrium measurements*, Proc. Natl. Acad. Sci. USA **100** (2003), 12564–12569.
- M. R. Shirts and J. D. Chodera, *Statistically optimal analysis of samples from multiple equilibrium states*, J. Chem. Phys. **129** (2008), 124105.

**Novelty scope:** Theorems 1–4 and 7 formalize foundational statistical-physics results (Zwanzig FEP, Crooks ratio, Bennett BAR uniqueness and variance optimality, thermodynamic integration, and quadratic staging KL) in Lean 4 / Mathlib. Theorems 5 and 6 provide clean, self-contained, distribution-free finite-sample proofs of the exact bidirectional BAR vs. unidirectional $\chi^2$ dominance inequality and the universal leave-one-out monotone decay $\mathrm{Bias}_{N+1} \le \mathrm{Bias}_N$ for all positive work distributions.
