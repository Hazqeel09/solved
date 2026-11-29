# Quantitative Barriers in Allosteric Cooperativity and Multi-Domain Coupling

## Problem Statement

Establish sharp, parameter-exact thermodynamic and algebraic laws governing cooperative ligand binding and long-range allosteric signal transmission across concerted (Monod–Wyman–Changeux, MWC), sequential (Koshland–Némethy–Filmer, KNF), and multi-domain Ensemble Allosteric Models (EAM):

1. Decompose the exact $n$-site MWC logarithmic Hill slope $n_H(x) = x\bar{Y}'(x)/(\bar{Y}(x)(1-\bar{Y}(x)))$ into within-state and between-state variance, establish strict positive-cooperativity rigidity, and prove the exact global ceiling over all $(L, x) \in (0, \infty)^2$ together with its exact two-defect remainder and unique maximizer.
2. Prove the exact structural separation between 2-site KNF and MWC models via negative cooperativity ($n_H < 1$).
3. Prove the exact 4-state EAM effector population-shift factorization and sharp thermodynamic ceiling in terms of coupling free energy $\Delta G_{\mathrm{int}} = -RT \ln \gamma$, including the exact factor $1/4$ and unique symmetric-poising attainment condition.
4. Generalize to an $m$-link serial allosteric domain chain, proving multiplicative cascade attenuation and proving that uniform coupling free-energy allocation maximizes long-range signal transmission under a fixed total interface energy budget.

## Literature Context and Novelty Boundaries

- Concerted MWC cooperativity (Monod, Wyman, and Changeux, *J. Mol. Biol.* **12** (1965), 88–118; Rubin and Changeux, *J. Mol. Biol.* **21** (1966), 265–274) and sequential KNF negative cooperativity (Koshland, Némethy, and Filmer, *Biochemistry* **5** (1966), 365–385) are classical foundations, as is the Ensemble Allosteric Model (Hilser and Thompson, *PNAS* **104** (2007), 8311–8315).
- What this entry proves with complete machine-checked algebraic precision (beyond standard asymptotic or numerical textbook treatments) are:
  1. The **exact two-defect polynomial remainder** for the MWC Hill slope showing $W(1-\sqrt{c})^2 - 4\sqrt{c}B = (1-\sqrt{c})^2(Ra - Tb)^2 + RT((1-c)(1-\sqrt{c}x))^2 x / ((1+x)^2(1+cx)^2)$, which simultaneously yields the sharp closed-form universal ceiling $n_H(x) \le 1 + (n-1)\bigl(\frac{1-\sqrt{c}}{1+\sqrt{c}}\bigr)^2$ and its **unique global rigidity** at $(x^*, L^*) = (c^{-1/2}, c^{-n/2})$.
  2. The **exact factor-$1/4$ EAM thermodynamic ceiling** $|\Delta P_B| \le \tanh(|\Delta G_{\mathrm{int}}|/(4RT))$ (sharpening common informal factor-$1/2$ heuristics by a factor of $2$) with unique attainment at symmetric intrinsic poising $K_B^* = \gamma^{-1/2}$.
  3. The **serial multi-domain cascade attenuation law** $|\Delta P_{\mathrm{out}}| \le \prod_{j=1}^m \tanh(|J_j|/4)$ with simultaneous exact attainment at $K_j^* = e^{-J_j/2}$, coupled with the **uniform inter-domain coupling budget optimality theorem** $\prod_{j=1}^m \tanh(u_j) \le (\tanh \bar{u})^m$ proved via strict convexity of $-\ln\tanh(u)$ on $(0, \infty)$.

## Main Theorems

### Theorem 16.1 (MWC Variance Decomposition, Universal Hill Ceiling & Rigidity)

For any $n \ge 1$, $L > 0$, $c > 0$, and $x > 0$, let $R = \frac{(1+x)^n}{(1+x)^n + L(1+cx)^n}$, $T = 1 - R$, $p_R = \frac{x}{1+x}$, $p_T = \frac{cx}{1+cx}$, $W = R p_R(1-p_R) + T p_T(1-p_T)$, and $B = R T(p_R - p_T)^2$. Then:

$$n_H(x) = 1 + (n - 1)\frac{B}{W + B}, \qquad 1 \le n_H(x) \le 1 + (n - 1)\left(\frac{1 - \sqrt{c}}{1 + \sqrt{c}}\right)^2.$$

When $n \ge 2$ and $c \neq 1$, $1 < n_H(x) < n$ strictly everywhere (so MWC can never display negative cooperativity), and the ceiling is attained **if and only if** $x = c^{-1/2}$ and $L = c^{-n/2}$.

### Theorem 16.2 (2-Site KNF vs. MWC Structural Separation)

For the 2-site KNF sequential model with interaction factor $\omega > 0$ and $Z(x) = 1 + 2x + \omega x^2$:

$$n_H^{\mathrm{KNF}}(x) = 1 + \frac{(\omega - 1)x}{(1 + x)(1 + \omega x)}.$$

Its unique global extremum occurs at $x^* = \omega^{-1/2}$ with value $\frac{2\sqrt{\omega}}{1+\sqrt{\omega}}$. For $0 < \omega < 1$, $\frac{2\sqrt{\omega}}{1+\sqrt{\omega}} \le n_H^{\mathrm{KNF}}(x) < 1$ everywhere, strictly separating sequential KNF from the entire concerted MWC family of any oligomer size $n \ge 1$.

### Theorem 16.3 (4-State EAM Coupling-Energy Population-Shift Ceiling)

In the 4-state EAM with $K_A, K_B, \gamma > 0$ and effector activity $\alpha \ge 0$,

$$P_B(\alpha) - P_B(0) = \bigl(P_A(\alpha) - P_A(0)\bigr)\!\left(\frac{K_B \gamma}{1 + K_B \gamma} - \frac{K_B}{1 + K_B}\right),$$

and

$$\bigl|P_B(\alpha) - P_B(0)\bigr| \le \left|\frac{K_B \gamma}{1 + K_B \gamma} - \frac{K_B}{1 + K_B}\right| \le \tanh\!\left(\frac{|\ln \gamma|}{4}\right),$$

with equality in the link ceiling (for $\gamma \neq 1$) if and only if $K_B = \gamma^{-1/2}$.

### Theorem 16.4 (Multi-Domain Allosteric Cascade Attenuation)

Across an $m$-link serial binary Markov allosteric chain with renormalized equilibria $K_j > 0$ and couplings $\gamma_j = e^{J_j}$, the end-to-end conditional shift $\Delta P_{\mathrm{out}} = \prod_{j=1}^m \mathrm{linkShift}(K_j, e^{J_j})$ obeys

$$|\Delta P_{\mathrm{out}}| \le \prod_{j=1}^m \tanh\!\left(\frac{|J_j|}{4}\right),$$

attained simultaneously at every interface by the symmetrically poised equilibria $K_j^* = e^{-J_j/2}$.

### Theorem 16.5 (Uniform Coupling Budget Optimality)

Because $u \mapsto -\ln\tanh(u)$ is convex on $(0, \infty)$ (with derivative $-1/(\sinh u \cosh u)$ strictly increasing), Jensen's inequality gives, for any $m \ge 1$ and positive coupling strengths $u_j = |J_j|/4 > 0$ with average $\bar{u} = \frac{1}{m}\sum_{j=1}^m u_j$:

$$\prod_{j=1}^m \tanh(u_j) \le \bigl(\tanh(\bar{u})\bigr)^m.$$

Hence uniform allocation of a fixed inter-domain coupling free-energy budget maximizes long-range allosteric signal transmission.

## Verification

- Formal Lean 4.34.1 / Mathlib proofs: [`Formal.Biophysics.Allostery`](../../formal/Formal/Biophysics/Allostery.lean) (audited against `[propext, Classical.choice, Quot.sound]` in [`FormalTests.Axioms`](../../formal/FormalTests/Axioms.lean)).
- Exact rational certificates and tests: [`solved/allostery.py`](../../solved/allostery.py) and [`tests/test_allostery.py`](../../tests/test_allostery.py).
