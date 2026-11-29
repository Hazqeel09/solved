# Exact Kinetic Proofreading Error–Dissipation and Multi-Stage Yield–Error Barriers

**Status:** proof-draft (complete Lean 4 / Mathlib formalization; independent mathematical review pending)

## Problem Statement and Context

In equilibrium molecular recognition, discriminating a cognate substrate $R$ from a non-cognate substrate $W$ whose binding free energy differs by $\Delta E = k_B T \ln\gamma$ ($\gamma > 1$) is strictly bounded by the equilibrium error floor $\eta_{\mathrm{eq}} = 1/\gamma$. Hopfield (1974) and Ninio (1975) showed that driving a reaction cycle out of equilibrium via chemical fuel (cycle affinity $\mathcal{F} = \Delta\mu / k_B T = \ln a > 0$) allows a 1-stage kinetic proofreading network to approach $\eta \to 1/\gamma^2$ in the infinite-dissipation, zero-speed limit, and an $M$-checkpoint cascade to reach $\eta \to 1/\gamma^M$.

Subsequent stochastic-thermodynamics studies (Ehrenberg–Blomberg 1980; Murugan–Huse–Leibler *PNAS* 2012, *PRX* 2014; Sartori–Pigolotti *PRX* 2015; Banerjee–Kolomeisky–Igoshin *PNAS* 2017; Chiuchiù–Mondal–Pigolotti 2023) established the qualitative trade-offs between error, dissipation, speed, and yield, including the asymptotic limits $\eta \ge \gamma^{-2}$ and $\eta \ge \gamma^{-1} e^{-\mathcal{F}}$.

Completing the mathematical-biophysics trilogy alongside [`equilibrium-hopfield-barrier`](../equilibrium-hopfield-barrier/PROOF.md) and [`nonequilibrium-nonlinear-response`](../nonequilibrium-nonlinear-response/PROOF.md), we establish and machine-verify in Lean 4 / Mathlib:
1. The **exact finite-dissipation and finite-speed 1-stage error floor** $\eta \ge \frac{1}{\gamma}\bigl(\frac{\sqrt{a} + \sqrt{\gamma}}{1 + \sqrt{a\gamma}}\bigr)^2$ directly from the reversible $2 \times 2$ Hopfield–Ninio chemical master equations, proving it is **strictly sharper** than both $\gamma^{-2}$ and $\gamma^{-1} e^{-\mathcal{F}}$ for all $\gamma, a > 1$, **exact as an infimum**, and invertible to the exact minimum cycle affinity $\mathcal{F}_{\min}$;
2. The **exact $M$-checkpoint yield–error Pareto frontier** $\eta \ge \bigl(\gamma - (\gamma - 1)Y^{1/M}\bigr)^{-M}$ with strict equal-allocation optimality and exact finite-$M$ cognate yield and futile-cycling waste bounds;
3. The **universal stage-independent yield–error conservation law** $\eta \ge Y^{\gamma - 1}$ (equivalently $Y \le \eta^{1/(\gamma - 1)}$ and futile-cycling multiplier $1/Y \ge \eta^{-1/(\gamma - 1)}$), valid for **every** number of checkpoints $M \ge 1$ and **asymptotically sharp** as $M \to \infty$.

---

## Main Theorems

### Part 1: Reversible 1-Stage Hopfield–Ninio Network

Consider the reversible 1-stage proofreading cycle with free-enzyme-normalized substrate concentration $S > 0$, initial binding $(k_{\mathrm{on}}, k_{\mathrm{off}})$, activation/leak $(m_+, m_-)$, discard/reverse-discard $(d_+, d_-)$, catalytic rate $v \ge 0$, and non-cognate off/discard scaling $k_{\mathrm{off}, W} = \gamma k_{\mathrm{off}}$, $d_{+, W} = \gamma d_+$ ($\gamma > 1$). Define the thermodynamic cycle affinity factor $a = e^{\mathcal{F}} = \frac{k_{\mathrm{on}} m_+ d_+}{k_{\mathrm{off}} m_- d_-}$ and dimensionless kinetic parameters $x = m_+/k_{\mathrm{off}} > 0$, $y = d_+/m_- > 0$, $w = v/m_- \ge 0$.

#### Theorem 1 (First-Principles Steady State & Dimensionless Error Reduction)
The exact steady-state intermediate concentrations $(C_0, C_1)$ obey the rate-balance equations $(k_{\mathrm{off}} + m_+) C_0 - m_- C_1 = k_{\mathrm{on}} S$ and $-m_+ C_0 + (m_- + d_+ + v) C_1 = d_- S$, and the steady-state product error ratio $\eta = [C_{1, W}] / [C_{1, R}]$ equals
$$
\eta(\gamma, a; x, y, w) \;=\; \frac{a + y(\gamma + x)}{a + y(1 + x)} \cdot \frac{(1 + x)(y + w) + 1}{(\gamma + x)(\gamma y + w) + \gamma}.
$$

#### Theorem 2 (Detailed-Balance Rigidity) & Theorem 3 (Speed–Accuracy Monotonicity)
1. Under detailed balance ($a = 1$), $\eta(\gamma, 1; x, y, 0) = 1/\gamma$ identically for all $x, y > 0$, while any positive catalytic speed $w > 0$ strictly increases error above $1/\gamma$.
2. For all $\gamma > 1$, $a > 0$, $x, y > 0$, and $0 \le w_1 < w_2$, finite catalytic speed strictly degrades accuracy: $\eta(\gamma, a; x, y, w_1) < \eta(\gamma, a; x, y, w_2)$.

#### Theorem 4 (Exact Finite-Dissipation Error Floor) & Theorem 5 (Exact Sharpness)
Define $\eta_{\min}(\gamma, a) := \frac{1}{\gamma}\left(\frac{\sqrt{a} + \sqrt{\gamma}}{1 + \sqrt{a\gamma}}\right)^2$. For all $\gamma > 1$, $a \ge 1$, $x, y > 0$, and $w \ge 0$:
1. $\eta(\gamma, a; x, y, w) \ge \eta_{\min}(\gamma, a)$, with **strict** inequality whenever $a > 1$ or $w > 0$;
2. For all $\gamma > 1$ and $a > 1$, $\eta_{\min}(\gamma, a) > \max\!\bigl(\frac{1}{\gamma^2}, \frac{1}{\gamma a}\bigr)$ strictly;
3. Setting $y^* = \sqrt{a/\gamma}$ and $w = 0$, $\lim_{x \to 0^+} \eta(\gamma, a; x, \sqrt{a/\gamma}, 0) = \eta_{\min}(\gamma, a)$.

#### Theorem 6 (Hopfield Impossibility & Exact Minimum Cycle Affinity)
If a 1-stage network with $\gamma > 1$ and cycle affinity $\mathcal{F} \ge 0$ ($a = e^{\mathcal{F}}$) achieves error $\eta \le \eta_{\mathrm{req}} < 1/\gamma$, then:
$$
\eta_{\mathrm{req}} > \frac{1}{\gamma^2}
\qquad\text{and}\qquad
\mathcal{F} > 2\ln\frac{\sqrt{\gamma} - \sqrt{\gamma\eta_{\mathrm{req}}}}{\gamma\sqrt{\eta_{\mathrm{req}}} - 1}.
$$

---

### Part 2: Multi-Stage $M$-Checkpoint Cascades & Universal $Y^{\gamma - 1}$ Conservation Law

Consider an irreversible $M$-checkpoint proofreading cascade ($M \ge 1$) with per-stage cognate forward-commitment probabilities $f_1, \dots, f_M \in (0, 1]$, total cognate yield $Y = \prod_{j=1}^M f_j$, cognate futile-cycling waste per product $W_{\mathrm{futile}} = 1/Y - 1$, and exact cascade error ratio
$$
\eta(f) \;=\; \prod_{j=1}^{M} \frac{1}{\gamma - (\gamma - 1) f_j}.
$$

#### Theorem 7 (Exact $M$-Checkpoint Yield–Error Pareto Frontier & Equal-Allocation Optimality)
For all $M \ge 1$, $\gamma > 1$, and $f_1, \dots, f_M \in (0, 1]$ with $Y = \prod_{j=1}^M f_j$:
$$
\eta(f) \;\ge\; \frac{1}{\bigl(\gamma - (\gamma - 1) Y^{1/M}\bigr)^M},
$$
with **exact equality if and only if** $f_1 = f_2 = \dots = f_M = Y^{1/M}$.

#### Theorem 8 (Exact Finite-$M$ Cognate Yield Ceiling & Minimum Futile-Cycling Waste)
If an $M$-checkpoint cascade achieves $\eta(f) \le \eta_{\mathrm{req}}$ with $\gamma^{-M} < \eta_{\mathrm{req}} \le 1$, then:
$$
Y \;\le\; \left(\frac{\gamma - \eta_{\mathrm{req}}^{-1/M}}{\gamma - 1}\right)^M,
\qquad
W_{\mathrm{futile}} = \frac{1}{Y} - 1 \;\ge\; \left(\frac{\gamma - 1}{\gamma - \eta_{\mathrm{req}}^{-1/M}}\right)^M - 1.
$$

#### Theorem 9 (Universal Stage-Independent Yield–Error Conservation Law) & Theorem 10 (Asymptotic Sharpness)
For **every** $M \ge 1$, **every** $\gamma > 1$, and **every** $f_1, \dots, f_M \in (0, 1]$ with $Y = \prod_{j=1}^M f_j$:
$$
\eta(f) \;\ge\; \frac{1}{\bigl(\gamma - (\gamma - 1)Y^{1/M}\bigr)^M} \;\ge\; Y^{\gamma - 1},
\qquad
Y \;\le\; \eta(f)^{\frac{1}{\gamma - 1}},
\qquad
\frac{1}{Y} \;\ge\; \eta(f)^{-\frac{1}{\gamma - 1}}.
$$
Moreover, the stage-independent bound is **asymptotically sharp**: for every $\gamma > 1$ and $Y \in (0, 1]$,
$$
\lim_{M \to \infty} \frac{1}{\bigl(\gamma - (\gamma - 1) Y^{1/M}\bigr)^M} \;=\; Y^{\gamma - 1}.
$$

---

## Proof Outlines

- **Theorems 1–3:** Direct rational algebra checks both steady-state master equations and reduces $[C_{1, W}]/[C_{1, R}]$ to $\eta(\gamma, a; x, y, w)$. The cross-difference in $w$ factors identically as $(w_2 - w_1)(\gamma - 1)\bigl((1 + x)(\gamma + x)y + x\bigr) > 0$.
- **Theorems 4–6:** Setting $w = 0$, $A = y(1 + x)$, $B = y(\gamma + x) < \gamma A$ yields $\eta = \frac{1}{\gamma}\frac{(1 + A)(a + B)}{(a + A)(1 + B)}$. Monotonicity in $B < \gamma A$ reduces to $\frac{(1 + A)(a + \gamma A)}{(a + A)(1 + \gamma A)}$, and the exact polynomial square identity
  $$
  (1 + A)(a + \gamma A)(1 + \sqrt{a\gamma})^2 - (\sqrt{a} + \sqrt{\gamma})^2(a + A)(1 + \gamma A) = (a - 1)(\gamma - 1)(\sqrt{a} - \sqrt{\gamma}\,A)^2 \ge 0
  $$
  proves the exact floor (with equality at $A^* = \sqrt{a/\gamma}$, approached as $x \to 0^+$ at $y^* = \sqrt{a/\gamma}$). Inverting $\eta_{\min}(\gamma, e^{\mathcal{F}}) < \eta_{\mathrm{req}}$ produces both $\eta_{\mathrm{req}} > \gamma^{-2}$ and $\mathcal{F}_{\min}$.
- **Theorems 7–8:** Substituting $f_j = e^{t_j}$ ($t_j \le 0$) and $h(t) = \ln(\gamma - (\gamma - 1)e^t)$, the derivative $h'(t) = -(\gamma - 1)e^t / (\gamma - (\gamma - 1)e^t)$ is strictly decreasing on $(-\infty, 0]$, yielding the strict tangent inequality $h(t) \le h(t_0) + h'(t_0)(t - t_0)$ (strict for $t \ne t_0$) by the Mean Value Theorem. Summing at $t_0 = \frac{1}{M}\ln Y$ proves the Pareto frontier and strict equal-allocation characterization; algebraic inversion yields Theorem 8.
- **Theorems 9–10:** Writing $x = -\frac{\ln Y}{M} \ge 0$ so $Y^{1/M} = e^{-x}$, the elementary bounds $1 - e^{-x} \le x$ and $1 + (\gamma - 1)x \le e^{(\gamma - 1)x}$ give $\gamma - (\gamma - 1)Y^{1/M} \le e^{(\gamma - 1)x}$, whose $-M$-th power is $Y^{\gamma - 1}$. As $M \to \infty$, $M\ln(\gamma - (\gamma - 1)e^{(\ln Y)/M})$ is the right difference quotient of $z \mapsto \ln(\gamma - (\gamma - 1)e^{(\ln Y)z})$ at $z = 0$, converging to $-(\gamma - 1)\ln Y$, whence the $-M$-th power converges to $Y^{\gamma - 1}$. $\square$

---

## Quantitative Illustrations

Computed via `solved/kinetic_proofreading.py`:

### 1-Stage Exact Error Floor vs. Classical Limits ($\gamma = 100$, $\Delta E = 4.605\,k_B T$)

| Cycle affinity $\mathcal{F}$ ($k_B T$) | Exact floor $\eta_{\min}$ | $\max(\gamma^{-2}, \gamma^{-1} e^{-\mathcal{F}})$ | Tightening factor |
|---:|---:|---:|---:|
| 0.0 | $1.000 \times 10^{-2}$ | $1.000 \times 10^{-2}$ | 1.000$\times$ |
| 2.0 | $2.037 \times 10^{-3}$ | $1.353 \times 10^{-3}$ | 1.505$\times$ |
| 4.0 | $5.391 \times 10^{-4}$ | $1.832 \times 10^{-4}$ | **2.944$\times$** |
| 6.0 | $2.221 \times 10^{-4}$ | $1.000 \times 10^{-4}$ | 2.221$\times$ |
| 10.0 | $1.138 \times 10^{-4}$ | $1.000 \times 10^{-4}$ | 1.138$\times$ |
| 20.0 | $1.001 \times 10^{-4}$ | $1.000 \times 10^{-4}$ | 1.001$\times$ |

### Minimum Cycle Affinity $\mathcal{F}_{\min}$ ($\gamma = 100$, equilibrium $10^{-2}$, Hopfield $10^{-4}$)

| Target error $\eta_{\mathrm{req}}$ | Exact $\mathcal{F}_{\min}$ ($k_B T$) | Naive $\ln(1/(\gamma\eta_{\mathrm{req}}))$ ($k_B T$) | Excess required ($k_B T$) |
|---:|---:|---:|---:|
| $5.0 \times 10^{-3}$ | 0.8514 | 0.6931 | $+0.1583$ |
| $1.0 \times 10^{-3}$ | 2.9986 | 2.3026 | $+0.6960$ |
| $5.0 \times 10^{-4}$ | 4.1361 | 2.9957 | $+1.1403$ |
| $2.0 \times 10^{-4}$ | 6.3394 | 3.9120 | $+2.4274$ |
| $1.1 \times 10^{-4}$ | 10.6238 | 4.5099 | **$+6.1139$** |

### Universal Yield–Error Conservation Law ($\eta_{\mathrm{req}} = 10^{-4}$, arbitrary $M \ge 1$)

| Discrimination $\gamma$ | Universal yield cap $Y_{\max} = \eta^{1/(\gamma - 1)}$ | Minimum futile discards per product $W_{\min} = 1/Y_{\max} - 1$ |
|---:|---:|---:|
| 5.0 | 0.1000 | 9.000 |
| 10.0 | 0.3594 | 1.783 |
| 20.0 | 0.6158 | 0.624 |
| 100.0 | 0.9112 | 0.097 |

---

## Primary Literature & Novelty Boundary

- J. J. Hopfield, *Kinetic proofreading: a new mechanism for reducing errors in biosynthetic processes requiring high specificity*, Proc. Natl. Acad. Sci. USA **71** (1974), 4135–4139.
- J. Ninio, *Kinetic amplification of enzyme discrimination*, Biochimie **57** (1975), 587–595.
- A. Murugan, D. A. Huse, and S. Leibler, *Speed, dissipation, and error in kinetic proofreading*, Proc. Natl. Acad. Sci. USA **109** (2012), 12034–12039; *Discriminatory proofreading regimes in nonequilibrium systems*, Phys. Rev. X **4** (2014), 021016.
- P. Sartori and S. Pigolotti, *Thermodynamics of error correction*, Phys. Rev. X **5** (2015), 041039.
- K. Banerjee, A. B. Kolomeisky, and O. A. Igoshin, *Elucidating interplay of speed and accuracy in biological error correction*, Proc. Natl. Acad. Sci. USA **114** (2017), 5183–5188.

**Novelty scope:** Theorems 1–3 formalize the exact steady state, detailed-balance limit, and speed–accuracy monotonicity of the classical reversible Hopfield–Ninio model. Theorems 4–10 establish and machine-verify in Lean 4 the exact closed-form finite-dissipation 1-stage floor $\gamma^{-1}((\sqrt{a} + \sqrt{\gamma})/(1 + \sqrt{a\gamma}))^2$ with its exact inverse minimum affinity, the exact $M$-checkpoint yield–error Pareto frontier with strict equal-allocation characterization, and the universal stage-independent conservation law $\eta \ge Y^{\gamma - 1}$ with exact asymptotic attainment as $M \to \infty$.
