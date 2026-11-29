# Sharp Nonlinear Thermodynamic Response Bounds for Nonequilibrium Markov Networks

**Status:** proof-draft (complete Lean 4 / Mathlib formalization; independent mathematical review pending)

## Problem Statement and Context

Equilibrium biochemical networks obeying detailed balance are strictly limited by the Hopfield barrier (see [equilibrium-hopfield-barrier](../equilibrium-hopfield-barrier/PROOF.md)): changing a single ligand concentration or transition-state energy cannot move steady-state occupancy faster than the equilibrium Boltzmann limit, and perturbing a symmetric barrier height $B_e \mapsto B_e + \Delta B$ (scaling forward and backward rates $k_{e}^{\pm} \mapsto e^{-\Delta B} k_{e}^{\pm}$ identically on an edge $e$) has **zero** effect on an equilibrium stationary distribution.

Driving a Markov network out of equilibrium with thermodynamic cycle affinity $\mathcal{F} \ne 0$ unlocks kinetic control via symmetric barrier perturbations. In the **infinitesimal** (linear-response) regime, Owen, Gingrich, and Horowitz (*PRX* 2020) proved that perturbing a single symmetric edge barrier $B_e$ changes the steady-state occupancy $r_A = \sum_{i \in A} \pi_i$ of any state subset $A$ at rate
$$
\left| \frac{\partial r_A}{\partial B_e} \right| \le r_A(1 - r_A)\,\tanh\!\left(\frac{\mathcal{F}_{\max}}{4}\right) \le \frac{1}{4}\tanh\!\left(\frac{\mathcal{F}_{\max}}{4}\right).
$$
Recently, Aslyamov and Esposito (*PRL* 2024–2025) and Bao and Liang (*arXiv:2412.19602*, 2024–2026) initiated the study of **finite-amplitude** (nonlinear) perturbations in nonequilibrium steady states. Integrating the linear OGH bound over a finite barrier shift $\Delta = |\ln c| > 0$ yields the log-odds bound $\Delta\tanh(\mathcal{F}/4)$, which fails to saturate at $\mathcal{F}$ when $\Delta \gg \mathcal{F}$ and is strictly loose for every $\Delta, \mathcal{F} > 0$.

Here we establish the **exact, sharp, $(\Delta \leftrightarrow \mathcal{F})$-symmetric finite-perturbation nonlinear response theory** for any rank-1 tree-partitioned steady-state observable, together with its multi-edge sequential composition law, exact inverse thermodynamic cost, and a **first-principles continuous-time Markov $N$-ring proof** connecting the microscopic master equation directly to the macroscopic nonlinear bounds without invoking the matrix-tree theorem as an axiom.

### Model Setup

By the Kirchhoff–Hill–Schnakenberg spanning-tree theorem, scaling a symmetric edge barrier by $s > 0$ ($k_e^{\pm} \mapsto s\,k_e^{\pm}$) partitions the spanning-tree weights of any state subset $A$ and its complement $A^{\mathsf{c}}$ into trees omitting edge $e$ ($a_0, b_0 > 0$) and trees containing edge $e$ ($a_1, b_1 > 0$), giving the rank-1 steady-state occupancy
$$
r(s) = \frac{a_0 + a_1 s}{(a_0 + b_0) + (a_1 + b_1)s} \in (0, 1).
$$
By the thermodynamic cycle-affinity bound (proved from first principles for all $N$-state Markov rings in Theorem 6 below, and holding for general Markov networks with maximum cycle affinity $\mathcal{F} \ge 0$), the cross-product satisfies
$$
e^{-\mathcal{F}}\, a_0 b_1 \le a_1 b_0 \le e^{\mathcal{F}}\, a_0 b_1.
$$
Given any baseline $s > 0$ and finite perturbation factor $c > 0$, write $\Delta = |\ln c| \ge 0$, $u = \max(\sqrt{c}, 1/\sqrt{c}) = e^{\Delta/2} \ge 1$, and $t = e^{\mathcal{F}/2} \ge 1$.

---

## Main Theorems

### Theorem 1 (Exact Finite-Perturbation Nonlinear Odds-Ratio Ceiling)
For all $a_0, b_0, a_1, b_1, s, c > 0$ and $\mathcal{F} \ge 0$ satisfying $e^{-\mathcal{F}} a_0 b_1 \le a_1 b_0 \le e^{\mathcal{F}} a_0 b_1$,
$$
r(cs)\bigl(1 - r(s)\bigr) \;\le\; \left(\frac{1 + u t}{u + t}\right)^2 r(s)\bigl(1 - r(cs)\bigr),
$$
where $u = \max(\sqrt{c}, 1/\sqrt{c}) = e^{\Delta/2}$ and $t = e^{\mathcal{F}/2}$. Equivalently, the log-odds shift is bounded by the exact symmetric function
$$
\left|\ln\frac{r(cs)/(1-r(cs))}{r(s)/(1-r(s))}\right| \;\le\; 2\ln\frac{1 + e^{(\Delta + \mathcal{F})/2}}{e^{\Delta/2} + e^{\mathcal{F}/2}}.
$$

### Theorem 2 (Strict Sub-Linear Dominance, Two-Tanh Occupancy Shift, and Simultaneous Attainment)
1. **(Strict dominance over integrated linear response and equilibrium/affinity caps):** For all $\Delta > 0$ and $\mathcal{F} > 0$,
   $$
   2\ln\frac{1 + e^{(\Delta + \mathcal{F})/2}}{e^{\Delta/2} + e^{\mathcal{F}/2}} \;<\; \Delta\tanh\!\left(\frac{\mathcal{F}}{4}\right),
   \qquad
   2\ln\frac{1 + e^{(\Delta + \mathcal{F})/2}}{e^{\Delta/2} + e^{\mathcal{F}/2}} \;<\; \min(\Delta, \mathcal{F}).
   $$
2. **(Two-tanh occupancy-shift ceiling):** Under the hypotheses of Theorem 1,
   $$
   |r(cs) - r(s)| \;\le\; \tanh\!\left(\frac{|\ln c|}{4}\right)\tanh\!\left(\frac{\mathcal{F}}{4}\right).
   $$
3. **(Exact simultaneous attainment):** For every $u = e^{\Delta/2} \ge 1$ and $t = e^{\mathcal{F}/2} \ge 1$, the positive weights $(a_0, b_0, a_1, b_1) = (u, ut, t, 1)$ at baseline $s = 1$ satisfy $a_1 b_0 / (a_0 b_1) = t^2 = e^{\mathcal{F}}$ and attain **exact equality** in both Theorem 1 and Theorem 2(2) simultaneously, with
   $$
   r(1) = \frac{u + t}{(u+1)(t+1)}, \qquad r(u^2) = \frac{1 + u t}{(u+1)(t+1)}.
   $$

### Theorem 3 (Infinitesimal Owen–Gingrich–Horowitz Limit)
For all $a_0, b_0, a_1, b_1, s > 0$ and $\mathcal{F} \ge 0$ satisfying $e^{-\mathcal{F}} a_0 b_1 \le a_1 b_0 \le e^{\mathcal{F}} a_0 b_1$, $r$ is differentiable at $s$ with derivative $r'(s) = (a_1 b_0 - a_0 b_1) / \bigl((a_0 + b_0) + (a_1 + b_1)s\bigr)^2$ and obeys
$$
|s\,r'(s)| \;\le\; r(s)\bigl(1 - r(s)\bigr)\,\tanh\!\left(\frac{\mathcal{F}}{4}\right) \;\le\; \frac{1}{4}\tanh\!\left(\frac{\mathcal{F}}{4}\right).
$$

### Theorem 4 (Multi-Edge Sequential Composition Law)
Let $r_0, r_1, \dots, r_m \in (0, 1)$ be a trajectory of steady-state occupancies produced by sequentially perturbing $m$ symmetric barriers with per-step square-root odds-ratio bounds $K_k \ge 1$ ($r_{k+1}(1 - r_k) \le K_k^2\,r_k(1 - r_{k+1})$ and $r_k(1 - r_{k+1}) \le K_k^2\,r_{k+1}(1 - r_k)$). Then:
$$
r_m(1 - r_0) \;\le\; \left(\prod_{k=0}^{m-1} K_k\right)^2 r_0(1 - r_m),
\qquad
|r_m - r_0| \;\le\; \tanh\!\left(\frac{1}{2}\sum_{k=0}^{m-1} \ln K_k\right).
$$

### Theorem 5 (Kinetic Impossibility & Minimum Thermodynamic Cycle Affinity)
If a single-edge barrier perturbation of magnitude $\Delta = |\ln c| > 0$ ($u = e^{\Delta/2} > 1$) achieves an odds ratio $R_{\mathrm{req}} > 1$ ($r(cs)(1 - r(s)) \ge R_{\mathrm{req}}\,r(s)(1 - r(cs))$), then:
1. **(Hard kinetic ceiling):** $\sqrt{R_{\mathrm{req}}} < u$ (equivalently $R_{\mathrm{req}} < e^{\Delta}$): no finite cycle affinity can ever overcome the barrier-height cap $e^{\Delta}$.
2. **(Minimum thermodynamic cost):**
   $$
   \mathcal{F} \;\ge\; 2\ln\frac{u\sqrt{R_{\mathrm{req}}} - 1}{u - \sqrt{R_{\mathrm{req}}}}.
   $$

### Theorem 6 (First-Principles Continuous-Time Markov $N$-Ring Theory)
Consider any continuous-time Markov chain on the directed $N$-ring ($N = n + 2 \ge 2$) with arbitrary positive forward rates $k_f(r) > 0$ ($r \to r+1 \pmod N$) and backward rates $k_b(r) > 0$ ($r+1 \to r \pmod N$), and cycle affinity $\mathcal{F} = \ln\bigl(\prod_r k_f(r) / \prod_r k_b(r)\bigr)$. Define the spanning-tree weight $w(T_m \to i) = \prod_{r \ne m} (\text{if }\mathrm{pos}_m(r) < \mathrm{pos}_m(i)\text{ then }k_f(r)\text{ else }k_b(r))$ and $\rho(i) = \sum_m w(T_m \to i)$. Then:
1. **(Exact constant flux & master-equation stationarity):** Every edge carries the identical net probability current $\rho(r) k_f(r) - \rho(r+1) k_b(r) = \prod_q k_f(q) - \prod_q k_b(q)$, so $J_{i-1} - J_i = 0$ for every state $i$.
2. **(Exact cycle-affinity partition bound):** For every subset $A \subseteq \mathrm{Fin}(N)$, the edge-0 partition $(a_0, b_0, a_1, b_1)$ satisfies $e^{-|\mathcal{F}|} a_0 b_1 \le a_1 b_0 \le e^{|\mathcal{F}|} a_0 b_1$.
3. **(End-to-end $N$-ring nonlinear response):** Scaling edge $0$ uniformly by any $c > 0$ ($k_f'(0) = c\,k_f(0)$, $k_b'(0) = c\,k_b(0)$) changes the steady-state occupancy $r_A = \sum_{i \in A} \rho(i) / \sum_i \rho(i)$ of every non-trivial state subset $A$ ($\emptyset \ne A \ne \mathrm{Fin}(N)$) by at most the exact nonlinear odds-ratio ceiling (Theorem 1) and two-tanh occupancy-shift ceiling (Theorem 2(2)) with affinity $|\mathcal{F}|$.

---

## Proof Outlines

### Proof of Theorem 1
Rescaling $(a_1, b_1) \mapsto (a_1 s, b_1 s)$ reduces to baseline $s = 1$. If $0 < c \le 1$, swapping indices $(a_0, b_0) \leftrightarrow (a_1, b_1)$ replaces $c$ by $1/c \ge 1$ and $e^{\mathcal{F}}$ by $e^{-\mathcal{F}}$, reducing both cases to $c = u^2$ with $u \ge 1$ and $a_1 b_0 \le t^2 a_0 b_1$.

Writing $x = a_1/a_0 > 0$, $y = b_0/b_1 > 0$, and $K = xy = (a_1 b_0)/(a_0 b_1) \le t^2$, the odds ratio is
$$
\frac{r(u^2)(1-r(1))}{r(1)(1-r(u^2))} = \frac{(1 + u^2 x)(1 + y)}{(1 + x)(1 + u^2 y)} = \frac{1 + u^2 K + (x + u^2 y)}{u^2 + K + (x + u^2 y)}.
$$
- If $K \le 1$, then $1 + u^2 K \le u^2 + K$, so the ratio is $\le 1 \le \bigl(\frac{1 + ut}{u + t}\bigr)^2$.
- If $K > 1$, let $s_K = \sqrt{K} \in (1, t]$. By AM–GM, $x + u^2 y \ge 2 u s_K$, which gives the exact polynomial factorization
  $$
  (1 + u s_K)^2 (u^2 + K + x + u^2 y) - (u + s_K)^2 (1 + u^2 K + x + u^2 y) = (u^2 - 1)(K - 1)(x + u^2 y - 2 u s_K) \ge 0.
  $$
  Finally, $(1 + u t)(u + s_K) - (1 + u s_K)(u + t) = (u^2 - 1)(t - s_K) \ge 0$ implies $\frac{1 + u s_K}{u + s_K} \le \frac{1 + u t}{u + t}$. $\square$

### Proof of Theorem 2
1. Set $g(x) = 2\ln\frac{1 + e^{(x+\mathcal{F})/2}}{e^{x/2} + e^{\mathcal{F}/2}}$ and $h(x) = x\tanh(\mathcal{F}/4) - g(x)$. Then $h(0) = 0$ and for every $x > 0$ (writing $e_x = e^{x/2} > 1$, $e_{\mathcal{F}} = e^{\mathcal{F}/2} > 1$):
   $$
   h'(x) = \frac{e_{\mathcal{F}} - 1}{e_{\mathcal{F}} + 1} - \left(\frac{e_x e_{\mathcal{F}}}{1 + e_x e_{\mathcal{F}}} - \frac{e_x}{e_x + e_{\mathcal{F}}}\right) = \frac{(e_{\mathcal{F}} - 1)\,e_{\mathcal{F}}\,(e_x - 1)^2}{(e_{\mathcal{F}} + 1)(1 + e_x e_{\mathcal{F}})(e_x + e_{\mathcal{F}})} > 0.
   $$
   By the Mean Value Theorem on $[0, \Delta]$, $h(\Delta) > 0$, i.e. $g(\Delta) < \Delta\tanh(\mathcal{F}/4) < \Delta$. Since $g$ is symmetric in $(\Delta, \mathcal{F})$, $g(\Delta) < \mathcal{F}$ follows identically (or directly from $1 + ut < t(u + t)$).
2. Any two numbers $p, q \in [0, 1]$ obeying $q(1 - p) \le K^2 p(1 - q)$ ($K \ge 1$) satisfy $(q - p)\bigl(1 + (K^2 - 1)p\bigr) \le (K^2 - 1)p(1 - p)$, and the exact quadratic identity
   $$
   (K - 1)\bigl(1 + (K^2 - 1)p\bigr) - (K + 1)(K^2 - 1)p(1 - p) = (K - 1)\bigl(1 - (K + 1)p\bigr)^2 \ge 0
   $$
   immediately yields $q - p \le \frac{K - 1}{K + 1}$ (and symmetrically $p - q \le \frac{K - 1}{K + 1}$). Substituting $K = \frac{1 + u t}{u + t}$ yields
   $$
   \frac{K - 1}{K + 1} = \frac{(1 + ut) - (u + t)}{(1 + ut) + (u + t)} = \frac{(u - 1)(t - 1)}{(u + 1)(t + 1)} = \tanh\!\left(\frac{\Delta}{4}\right)\tanh\!\left(\frac{\mathcal{F}}{4}\right).
   $$
3. Direct algebraic evaluation on $(u, ut, t, 1)$ verifies both equalities simultaneously. $\square$

### Proof of Theorem 3, 4, and 5
- **Theorem 3:** Write $N = a_0 + a_1 s$, $M = b_0 + b_1 s$, $Z = N + M$, and $D = a_1 b_0 - a_0 b_1$. If $D \ge 0$, then $a_1 b_0 \le t^2 a_0 b_1$ implies $D \le (t^2 - 1)a_0 b_1$. By AM–GM, $a_0 b_0 + a_1 b_1 s^2 \ge 2 s \sqrt{a_0 b_0 a_1 b_1}$, while $a_1 b_0 + a_0 b_1 \ge (t + t^{-1})\sqrt{a_0 b_0 a_1 b_1}$ on the boundary; more directly, $(t + 1) N M - (t - 1) s D \ge 0$ follows from the explicit square $(t\,\sqrt{a_0 b_1} - \sqrt{a_1 b_0})^2 \ge 0$ and $(a_0 b_0 - a_1 b_1 s^2)^2 \ge 0$, yielding $s|D| \le \frac{t - 1}{t + 1} N M = \tanh(\mathcal{F}/4)\,N M$. Dividing by $Z^2$ gives $|s r'(s)| \le r(s)(1 - r(s))\tanh(\mathcal{F}/4) \le \frac{1}{4}\tanh(\mathcal{F}/4)$.
- **Theorem 4:** Multiplying the per-step odds-ratio inequalities telescopes the intermediate factors $r_k(1 - r_k) > 0$, giving $r_m(1 - r_0) \le (\prod K_k)^2 r_0(1 - r_m)$ and symmetrically for $(r_0, r_m)$, whence $|r_m - r_0| \le \frac{\prod K_k - 1}{\prod K_k + 1} = \tanh\bigl(\frac{1}{2}\sum_k \ln K_k\bigr)$.
- **Theorem 5:** Combining $R_{\mathrm{req}} \le \bigl(\frac{1 + ut}{u + t}\bigr)^2$ with $R_{\mathrm{req}} > 1$ gives $\sqrt{R_{\mathrm{req}}} \le \frac{1 + ut}{u + t} < u$ (since $(1 + ut) - u(u + t) = 1 - u^2 < 0$). Rearranging $(u + t)\sqrt{R_{\mathrm{req}}} \le 1 + u t$ gives $t \ge \frac{u\sqrt{R_{\mathrm{req}}} - 1}{u - \sqrt{R_{\mathrm{req}}}}$, and taking $2\ln$ yields the exact minimum affinity. $\square$

### Proof of Theorem 6 (Continuous-Time Markov $N$-Ring)
For each edge $r$, splitting the sum $\rho(r) k_f(r) - \rho(r+1) k_b(r) = \sum_m \bigl(w(T_m \to r) k_f(r) - w(T_m \to r+1) k_b(r)\bigr)$:
- For $m = r$: $\mathrm{pos}_r(r) = N - 1$ and $\mathrm{pos}_r(r+1) = 0$, so $w(T_r \to r) k_f(r) = \prod_q k_f(q)$ and $w(T_r \to r+1) k_b(r) = \prod_q k_b(q)$.
- For $m \ne r$: $\mathrm{pos}_m(r+1) = \mathrm{pos}_m(r) + 1$, so the only edge changing orientation between root $r$ and root $r+1$ in $T_m$ is edge $r$ itself: $w(T_m \to r) k_f(r) = w(T_m \to r+1) k_b(r)$, cancelling term-by-term!

Thus every edge has identical net flux $J_r = \prod_q k_f(q) - \prod_q k_b(q)$, proving stationarity $J_{i-1} - J_i = 0$.

For the cycle-affinity ratio, fix $m \ne 0$ and partition the remaining edges into the low arc $S_{\mathrm{lo}} = \{q : \mathrm{pos}_0(q) < \mathrm{pos}_0(m)\}$ and high arc $S_{\mathrm{hi}} = \{q : \mathrm{pos}_0(m) < \mathrm{pos}_0(q) < N - 1\}$. Comparing $w(T_m \to v)$ to $w(T_0 \to v)$ flips exactly one arc from backward to forward (or vice versa):
$$
w(T_m \to v) = \begin{cases} c_+ \, w(T_0 \to v) & \text{if } \mathrm{pos}_0(v) \le \mathrm{pos}_0(m), \\ c_- \, w(T_0 \to v) & \text{if } \mathrm{pos}_0(v) > \mathrm{pos}_0(m), \end{cases}
$$
with $c_+ / c_- = (\prod_q k_f(q)) / (\prod_q k_b(q)) = e^{\mathcal{F}}$. Hence every pairwise product $w(T_m \to i) w(T_0 \to j)$ differs from $w(T_0 \to i) w(T_m \to j)$ by a factor in $\{1, e^{\mathcal{F}}, e^{-\mathcal{F}}\} \subseteq [e^{-|\mathcal{F}|}, e^{|\mathcal{F}|}]$. Summing over $i \in A$, $j \in A^{\mathsf{c}}$, and $m \ne 0$ proves $e^{-|\mathcal{F}|} a_0 b_1 \le a_1 b_0 \le e^{|\mathcal{F}|} a_0 b_1$. Finally, scaling edge $0$ by $c$ leaves $w(T_0 \to i)$ invariant and scales every $w(T_m \to i)$ ($m \ne 0$) by $c$, identifying $r_A(c) = \mathrm{rank1Resp}(a_0, b_0, a_1, b_1, c)$ and invoking Theorems 1 and 2. $\square$

---

## Quantitative Comparison

Computed via `solved/nonequilibrium_response.py`:

| Barrier $\Delta$ | Affinity $\mathcal{F}$ ($k_B T$) | Exact nonlinear log-odds ceiling | Integrated OGH linear $\Delta\tanh(\mathcal{F}/4)$ | $\min(\Delta, \mathcal{F})$ | Two-tanh shift ceiling |
|---:|---:|---:|---:|---:|---:|
| 1.0 | 1.0 | 0.2402 | 0.2449 | 1.0000 | 0.0600 |
| 2.0 | 2.0 | 0.8676 | 0.9242 | 2.0000 | 0.2136 |
| 4.0 | 4.0 | 2.6500 | 3.0464 | 4.0000 | 0.5800 |
| 4.0 | 8.0 | 3.7511 | 3.8561 | 4.0000 | 0.7342 |
| 8.0 | 4.0 | 3.7511 | 6.0928 | 4.0000 | 0.7342 |
| 10.0 | 10.0 | 8.6138 | 9.8661 | 10.0000 | 0.9734 |
| 20.0 | 20.0 | 18.6137 | 19.9982 | 20.0000 | 0.9998 |

Note the exact $(\Delta \leftrightarrow \mathcal{F})$ duality on rows $(4, 8)$ and $(8, 4)$: the integrated linear OGH bound jumps from $3.8561$ to $6.0928$ (violating even the thermodynamic cap $\mathcal{F} = 4.0$), whereas the exact nonlinear log-odds ceiling remains $3.7511$ in both regimes. Along the diagonal $\Delta = \mathcal{F} \to \infty$, the nonlinear bound stays asymptotically $2\ln 2 \approx 1.3863$ nats ($4\times$ tighter in odds ratio) below both $\Delta\tanh(\mathcal{F}/4)$ and $\min(\Delta, \mathcal{F})$.

Minimum cycle affinity $\mathcal{F}_{\min}$ required by Theorem 5:

| Barrier $\Delta$ ($e^{\Delta}$) | Required odds ratio $R_{\mathrm{req}}$ | Minimum $\mathcal{F}_{\min}$ ($k_B T$) | ATP equivalents ($\approx 20\,k_B T$) |
|---:|---:|---:|---:|
| 4.0 (54.6) | 4.0 | 1.8774 | 0.09 |
| 4.0 (54.6) | 9.0 | 3.1467 | 0.16 |
| 4.0 (54.6) | 25.0 | 5.4222 | 0.27 |
| 6.0 (403.4) | 25.0 | 3.7714 | 0.19 |
| 6.0 (403.4) | 100.0 | 5.9730 | 0.30 |
| 8.0 (2981.0) | 100.0 | 5.0061 | 0.25 |
| 10.0 (22026.5) | 1000.0 | 7.3866 | 0.37 |

---

## Primary Literature & Novelty Boundary

- T. L. Hill, *Studies in irreversible thermodynamics IV. Diagrammatic representation of steady state fluxes for unimolecular systems*, J. Theor. Biol. **10** (1966), 442–459; *Free Energy Transduction in Biology* (Academic Press, 1977).
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation systems*, Rev. Mod. Phys. **48** (1976), 571–585.
- J. A. Owen, T. R. Gingrich, and J. M. Horowitz, *Universal thermodynamic bounds on nonequilibrium response with biochemical applications*, Phys. Rev. X **10** (2020), 011066 (infinitesimal linear response $\tanh(\mathcal{F}/4)$).
- T. Aslyamov and M. Esposito, *Nonequilibrium response for Markov jump processes: exact results and tight bounds*, Phys. Rev. Lett. **132** (2024), 037101; *General theory of static response for Markov jump processes*, Phys. Rev. Lett. **133** (2024), 107103.
- R. Bao and S. Liang, *Nonequilibrium response theory for finite perturbations*, arXiv:2412.19602 (2024; revised 2026).

**Novelty scope:** Theorem 3 reproduces the infinitesimal Owen–Gingrich–Horowitz (2020) inequality for arbitrary subset observables in Lean 4. Theorems 1, 2, 4, 5, and 6 formulate and machine-verify the exact $(\Delta \leftrightarrow \mathcal{F})$-symmetric finite-perturbation odds-ratio ceiling, its strict dominance over integrated linear response, the two-tanh occupancy-shift ceiling with simultaneous universal attainment witness, the telescopic multi-edge composition law, the exact inverse thermodynamic affinity cost, and a self-contained first-principles Lean 4 proof for continuous-time Markov $N$-rings. General multicyclic networks inherit Theorems 1–5 via the matrix-tree cycle-affinity partition bound of Hill/Schnakenberg/Owen–Gingrich–Horowitz.
