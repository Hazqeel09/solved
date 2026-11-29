# Information-Geometric Active Experimental Design: Kiefer–Wolfowitz Duality, Batch Correlation Loss, and Greedy Submodular Optimality

**Status:** `proof-draft` (all nine theorems machine-checked in Lean 4 / Mathlib in `formal/Formal/Stats/ExperimentalDesign.lean`, with zero `sorry`, zero `admit`, and axioms audited to `[propext, Classical.choice, Quot.sound]`).

---

## 1. Problem Statement and Setting

Consider a Bayesian linear or finite-feature Gaussian-process experimental design problem in dimension $d = |n| \ge 1$ with prior (or current posterior) precision matrix $A \in \mathbb{R}^{n \times n}$, $A \succ 0$, and candidate measurement feature vectors $v, w, \phi(x) \in \mathbb{R}^n$ (normalized by observation noise $\sigma$, so observing $v$ updates precision via $A \mapsto A + v v^\top$).

Define:
- the rank-1 Fisher information update $\operatorname{rankOne}(v) := v v^\top$,
- the predictive variance / bilinear covariance form $q_A(u, v) := u^\top A^{-1} v$,
- the Gaussian mutual-information gain $\Delta I(A \to B) := \frac{1}{2}\ln\bigl(\det B / \det A\bigr)$,
- and, for a finite design space $\alpha$ with feature map $\phi : \alpha \to \mathbb{R}^n$ and probability weighting $w \in \Delta(\alpha)$, the design information matrix $M(w) := \sum_{x \in \alpha} w(x)\,\phi(x)\phi(x)^\top$.

We establish a unified, exact, non-asymptotic information-geometric theory governing sequential updates, batch correlation loss, global D/G-optimality, A-opt/D-opt/trace ordering, and greedy sequential active learning.

---

## 2. Main Theorems

### Theorem 1 (`sherman_morrison_update` — Exact Rank-1 Posterior Update & Variance Drop)
For any $A \succ 0$ and $v, u \in \mathbb{R}^n$ with $s := v^\top A^{-1} v \ge 0$ and $B := A + v v^\top$:
1. $B^{-1} = A^{-1} - \frac{1}{1 + s}(A^{-1} v)(A^{-1} v)^\top$.
2. The posterior predictive variance at any test point $u$ drops by exactly
$$
u^\top A^{-1} u - u^\top B^{-1} u = \frac{(u^\top A^{-1} v)^2}{1 + v^\top A^{-1} v} \ge 0.
$$

### Theorem 2 (`matrix_det_lemma` — Exact Matrix Determinant Lemma & Rank-1 MI Gain)
1. For every $u, v \in \mathbb{R}^n$, $\det(I_n + u v^\top) = 1 + v^\top u$.
2. For every $A \succ 0$ and $v \in \mathbb{R}^n$,
$$
\det(A + v v^\top) = \det(A)\bigl(1 + v^\top A^{-1} v\bigr), \qquad \Delta I(A \to A + v v^\top) = \frac{1}{2}\ln\bigl(1 + v^\top A^{-1} v\bigr).
$$

### Theorem 3 (`mi_monotone_submodular` — Monotonicity & Diminishing-Returns Submodularity)
For any $A \succ 0$ and $v, w \in \mathbb{R}^n$:
1. $\Delta I(A \to A + v v^\top) \ge 0$.
2. $\Delta I(A + w w^\top \to A + w w^\top + v v^\top) \le \Delta I(A \to A + v v^\top)$.
3. Equality holds in (2) **if and only if** $v^\top A^{-1} w = 0$ ($A^{-1}$-orthogonality).

### Theorem 4 (`two_candidate_corr_loss` — Exact 2-Candidate Correlation Loss)
For any $A \succ 0$ and $v_1, v_2 \in \mathbb{R}^n$ with $s_1 = v_1^\top A^{-1} v_1$, $s_2 = v_2^\top A^{-1} v_2$, and $c = v_1^\top A^{-1} v_2$:
$$
\frac{\det(A + v_1 v_1^\top + v_2 v_2^\top)}{\det(A)} = (1 + s_1)(1 + s_2) - c^2,
$$
and hence $\Delta I(A \to A + v_1 v_1^\top + v_2 v_2^\top) \le \frac{1}{2}\ln(1 + s_1) + \frac{1}{2}\ln(1 + s_2)$.

### Theorem 5 (`batch_mi_subadditive` — Universal Batch Subadditivity Ceiling)
For any $A \succ 0$ and any $k$-candidate batch $v_1, \dots, v_k \in \mathbb{R}^n$,
$$
\Delta I\!\left(A \to A + \sum_{i=1}^k v_i v_i^\top\right) \le \sum_{i=1}^k \frac{1}{2}\ln\bigl(1 + v_i^\top A^{-1} v_i\bigr).
$$

### Theorem 6 (`equicorrelated_batch_mi` — Exact Equicorrelated Batch MI & Strict Monotonicity)
Let $K(s, \rho) = (1 - \rho) s I_k + \rho s \mathbf{1}\mathbf{1}^\top \in \mathbb{R}^{k \times k}$ be the equicorrelated GP Gram matrix with signal-to-noise ratio $s > 0$ and pairwise correlation $\rho$ satisfying $1 + (1 - \rho) s > 0$. Then:
1. For all $k \ge 1$,
$$
\det\bigl(I_k + K(s, \rho)\bigr) = \bigl(1 + (1 - \rho) s\bigr)^{k - 1}\bigl(1 + (1 + (k - 1)\rho) s\bigr).
$$
2. For all $k \ge 2$ and $0 \le \rho_1 < \rho_2 \le 1$, strictly higher pairwise correlation **strictly reduces** batch mutual information:
$$
\det\bigl(I_k + K(s, \rho_2)\bigr) < \det\bigl(I_k + K(s, \rho_1)\bigr).
$$

### Theorem 7 (`kiefer_wolfowitz_equiv` — Kiefer–Wolfowitz Equivalence Theorem)
For any finite nonempty design space $\alpha$, feature map $\phi : \alpha \to \mathbb{R}^n$, and design distribution $w \in \Delta(\alpha)$ with $M := M(w) \succ 0$:
1. **Trace identity & G-optimality floor:** $\sum_{x \in \alpha} w(x)\,\phi(x)^\top M^{-1}\phi(x) = d$, hence $\max_{x \in \alpha} \phi(x)^\top M^{-1}\phi(x) \ge d$.
2. **Exact directional derivative:** For every $x \in \alpha$,
$$
\left.\frac{d}{dt}\ln\det\bigl((1 - t) M + t\,\phi(x)\phi(x)^\top\bigr)\right|_{t=0} = \phi(x)^\top M^{-1}\phi(x) - d.
$$
3. **D-optimality $\iff$ G-optimality:** $w$ maximizes $\det M(w')$ over all $w' \in \Delta(\alpha)$ with $M(w') \succ 0$ **if and only if** $\max_{x \in \alpha} \phi(x)^\top M(w)^{-1}\phi(x) = d$.

### Theorem 8 (`a_opt_d_opt_trace_chain` — A-opt / D-opt / Fisher-Trace Chain)
For every $d \ge 1$ and positive definite precision matrix $\Lambda \in \mathbb{R}^{n \times n}$, $\Lambda \succ 0$,
$$
\left(\frac{1}{d}\operatorname{tr}(\Lambda)\right)^{-1} \le (\det \Lambda)^{-1/d} \le \frac{1}{d}\operatorname{tr}(\Lambda^{-1}).
$$

### Theorem 9 (`greedy_submodular_ratio` — Finite-$k$ and $1 - 1/e$ Greedy Submodular Optimality)
For any monotone submodular set function $f : \operatorname{Finset}\alpha \to \mathbb{R}$ with $f(\emptyset) = 0$ (such as Gaussian mutual information via Theorem 3), ground set $U$, target $O \subseteq U$ with $k = |O| \ge 1$, and greedy sequence $S_0 = \emptyset$, $S_{t+1} = S_t \cup \{x_t\}$ where $x_t$ maximizes $f(S_t \cup \{x\}) - f(S_t)$ over $x \in U$:
1. $f(O) - f(S_{t+1}) \le (1 - 1/k)(f(O) - f(S_t))$ for all $t \ge 0$,
2. $f(S_m) \ge \bigl(1 - (1 - 1/k)^m\bigr) f(O)$ for all $m \ge 0$,
3. $f(S_k) \ge (1 - e^{-1}) f(O)$.

---

## 3. Proof Ideas

- **Matrix Determinant Lemma (Theorem 2):** Apply Schur's determinant identity (`det_fromBlocks₁₁` and `det_fromBlocks₂₂`) to the $(1 + n) \times (1 + n)$ block matrix
$$
\begin{pmatrix} 1 & -v^\top \\ u & I_n \end{pmatrix}
$$
in both directions, yielding $\det(I_n + u v^\top) = 1 + v^\top u$ without needing eigenvalue perturbation or continuity arguments.
- **Spectral log-det / trace inequality:** Using the symmetric inverse square root $S = A^{-1/2}$ from the spectral theorem, $C = S B S \succ 0$ has $\det C = \det B / \det A$ and $\operatorname{tr}(C) = \operatorname{tr}(A^{-1} B)$. Applying $\ln \lambda_i \le \lambda_i - 1$ eigenvalue-by-eigenvalue yields
$$
\ln\frac{\det B}{\det A} \le \operatorname{tr}(A^{-1} B) - d,
$$
which simultaneously proves the G-opt $\implies$ D-opt direction of Theorem 7 and both halves of Theorem 8 (comparing $\Lambda$ and $\Lambda^{-1}$ against isotropic multiples of $I_n$).
- **D-opt $\implies$ G-opt (Theorem 7):** Factoring $(1 - t)M + t\phi(x)\phi(x)^\top = (1 - t)M\bigl(I_n + \frac{t}{1-t}(M^{-1}\phi(x))\phi(x)^\top\bigr)$ on a neighborhood of $t = 0$ turns $\ln\det\bigl((1-t)M + t\phi(x)\phi(x)^\top\bigr)$ into the scalar function $\ln\det M + d\ln(1-t) + \ln(1 + \frac{t}{1-t}q(x))$, whose exact derivative at $t = 0$ is $q(x) - d$ with no matrix calculus required.
- **Equicorrelated monotonicity (Theorem 6):** Differentiating $f(\rho) = (1 + (1 - \rho)s)^{k-1}(1 + (1 + (k - 1)\rho)s)$ gives the factored derivative
$$
f'(\rho) = -(k - 1)k s^2 \rho \bigl(1 + (1 - \rho)s\bigr)^{k - 2} < 0 \quad (\rho \in (0, 1],\, k \ge 2),
$$
and the mean value theorem yields strict monotonicity.
- **Greedy submodular ratio (Theorem 9):** Telescoping $f(S_t \cup O) - f(S_t)$ over the elements of $O$ via submodularity gives $f(O) - f(S_t) \le k\bigl(f(S_{t+1}) - f(S_t)\bigr)$, followed by induction and $1 - 1/k \le e^{-1/k}$.

---

## 4. Exact Worked Examples (`solved/experimental_design.py`)

### 4.1 Equicorrelated Batch Correlation Collapse ($s = 4.0$)

Let $k_{\mathrm{eff}}(k, s, \rho) := \Delta I(k, s, \rho) / \Delta I(1, s, 0) = \ln\det(I_k + K(s, \rho)) / \ln(1 + s)$ denote the equivalent number of independent measurements.

| Batch $k$ | $\rho = 0.0$ | $\rho = 0.25$ | $\rho = 0.50$ | $\rho = 0.75$ | $\rho = 0.90$ | $\rho = 1.00$ |
|---:|---:|---:|---:|---:|---:|---:|
| $2$ | $1.6094$ ($k_{\mathrm{eff}} = 2.00$) | $1.5890$ ($1.97$) | $1.5223$ ($1.89$) | $1.3863$ ($1.72$) | $1.2441$ ($1.55$) | $1.0986$ ($1.37$) |
| $4$ | $3.2189$ ($k_{\mathrm{eff}} = 4.00$) | $3.1192$ ($3.88$) | $2.8469$ ($3.54$) | $2.3592$ ($2.93$) | $1.8847$ ($2.34$) | $1.4166$ ($1.76$) |
| $8$ | $6.4378$ ($k_{\mathrm{eff}} = 8.00$) | $6.0945$ ($7.57$) | $5.3174$ ($6.61$) | $4.0551$ ($5.04$) | $2.8816$ ($3.58$) | $1.7483$ ($2.17$) |
| $16$ | $12.8755$ ($k_{\mathrm{eff}} = 16.00$) | $11.8951$ ($14.78$) | $10.0173$ ($12.45$) | $7.1546$ ($8.89$) | $4.5623$ ($5.67$) | $2.0872$ ($2.59$) |

Selecting a correlated $k = 16$ batch at $\rho = 0.90$ discards nearly two-thirds of the mutual information ($k_{\mathrm{eff}} = 5.67$), and duplicate sampling ($\rho = 1.0$) collapses $16$ assays to $2.59$ independent equivalents.

### 4.2 Kiefer–Wolfowitz D/G-Optimal Designs on $\{-1, -1/2, 0, 1/2, 1\}$

- **Quadratic model** ($\phi(x) = (1, x, x^2)$, $d = 3$): Titterington's trace-preserving update converges in 85 iterations (`duality_gap = 9.25e-13`) to $w^* = (1/3, 0, 1/3, 0, 1/3)$ with leverages $(3, 69/32, 3, 69/32, 3)$, achieving $\max_x q(x) = 3 = d$.
- **Cubic model** ($\phi(x) = (1, x, x^2, x^3)$, $d = 4$): converges in 405 iterations (`duality_gap = 9.43e-13`) to $w^* = (1/4, 1/4, 0, 1/4, 1/4)$ with leverages $(4, 4, 34/9, 4, 4)$, achieving $\max_x q(x) = 4 = d$.

### 4.3 Exact Greedy vs. Optimal 2-Subset Oracle

With $A = I_3$ and candidates $\{(3,0,0), (2,2,0), (2,-2,0), (0,0,2), (2,1,1), (1,2,-1)\}$, greedy max-MI selects $(0, 5)$ with $\Delta I_{\mathrm{greedy}} = 2.055437$, whereas the globally optimal 2-subset $(1, 2)$ achieves $\Delta I_{\mathrm{opt}} = \ln 9 \approx 2.197225$. The ratio $0.935470$ lies strictly above the finite-$k$ guarantee $1 - (1 - 1/2)^2 = 0.75$ and universal bound $1 - e^{-1} \approx 0.632121$.

---

## 5. Primary Literature & Attribution

- **Sherman & Morrison (1950)**, *Annals of Mathematical Statistics* 21(1), 124–127: rank-1 matrix inverse update (Theorem 1).
- **Kiefer & Wolfowitz (1960)**, *Canadian Journal of Mathematics* 12, 363–366: equivalence of D-optimal and G-optimal experimental designs (Theorem 7).
- **Titterington (1976)**, *Metrika* 23, 65–72; **Pukelsheim (1993)**, *Optimal Design of Experiments* (Wiley): multiplicative updates and Loewner/information-geometric optimality chains (Theorem 8).
- **Nemhauser, Wolsey & Fisher (1978)**, *Mathematical Programming* 14, 265–294: exact $(1 - (1 - 1/k)^k) \ge 1 - 1/e$ guarantee for monotone submodular maximization (Theorem 9).
- **Krause, Singh & Guestrin (2008)**, *JMLR* 9, 235–284; **Srinivas, Krause, Kakade & Seeger (2010/2012)**, *ICML* / *IEEE Trans. Inform. Theory* 58(5): submodularity and information-gain analysis of Gaussian-process active experimental design (Theorems 3–6).

**Novelty label:** Certified unifying formalization. The constituent theorems are classical foundations of optimal experimental design, linear algebra, and submodular optimization; this entry consolidates them into one self-contained, axiom-audited Lean 4 / Mathlib kernel development together with exact rational verification oracles.
