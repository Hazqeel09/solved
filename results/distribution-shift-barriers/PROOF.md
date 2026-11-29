# Non-Asymptotic Distribution-Shift Generalization, Importance-Weight Variance, Active Anchoring, and Multi-Target Conflict

**Status:** `proof-draft` (all eight theorems machine-checked in Lean 4 / Mathlib in `formal/Formal/Stats/DistributionShift.lean`, with zero `sorry`, zero `admit`, and axioms audited to `[propext, Classical.choice, Quot.sound]`).

---

## 1. Problem Statement and Setting

Let $\alpha$ be a finite feature/state space with source distribution $P$ and target distribution $Q$ ($\sum_{x \in \alpha} P(x) = \sum_{x \in \alpha} Q(x) = 1$, $P, Q \ge 0$). Denote total variation by $\mathrm{TV}(P, Q) = \frac{1}{2}\sum_x |P(x) - Q(x)|$, relative entropy by $\mathrm{KL}(Q \| P) = \sum_x Q(x)\ln(Q(x)/P(x))$, and Pearson's $\chi^2$-divergence by $\chi^2(Q \| P) = \sum_x P(x)(Q(x)/P(x) - 1)^2$.

This entry establishes exact, non-asymptotic bounds for:
1. risk transfer across shifted distributions (total variation, Pinsker/KL, variance/$\chi^2$, and Kantorovich–Rubinstein couplings),
2. domain adaptation under both covariate shift and concept drift,
3. importance-weighted empirical risk variance explosion, active target-domain anchoring, and clipped importance-weight bias-variance trade-offs, and
4. irreducible multi-target (multi-domain) squared-loss conflict floors.

---

## 2. Main Theorems

### Theorem 1 (`tv_risk_shift_envelope` — Sharp Oscillation TV Risk-Shift Envelope)
For any finite distributions $P, Q$ and any loss $\ell : \alpha \to [a, b]$ ($a \le b$):
1. $\bigl|\mathbb{E}_Q[\ell] - \mathbb{E}_P[\ell]\bigr| \le (b - a)\,\mathrm{TV}(P, Q)$.
2. The two-level witness $\ell^*(x) = b$ if $P(x) \le Q(x)$ and $a$ otherwise lies in $[a, b]$ and attains exact equality $\mathbb{E}_Q[\ell^*] - \mathbb{E}_P[\ell^*] = (b - a)\,\mathrm{TV}(P, Q)$.

### Theorem 2 (`iw_variance_explosion` — Exact Covariate-Shift Importance-Weight Variance Decomposition)
For $P > 0$, $Q \ge 0$, importance weight $w(x) := Q(x)/P(x)$, and any loss $\ell : \alpha \to \mathbb{R}$:
1. **Unbiasedness:** $\mathbb{E}_P[w \ell] = \mathbb{E}_Q[\ell]$.
2. **Exact second moment:** $\mathbb{E}_P[(w \ell)^2] = \mathbb{E}_Q[w\,\ell^2]$.
3. **Exact variance decomposition:** $\mathrm{Var}_P(w \ell) = \mathbb{E}_Q[(w - 1)\ell^2] + \mathrm{Var}_Q(\ell)$ (characterizing both variance explosion and importance-sampling variance reduction when $\ell^2$ anti-correlates with $w - 1$).
4. **Universal lower bounds:** If $0 \le c \le \ell(x)$ for all $x$, then
$$
\mathbb{E}_P[(w \ell)^2] \ge c^2\bigl(1 + \chi^2(Q \| P)\bigr), \qquad \mathrm{Var}_P(w \ell) \ge c^2\bigl(1 + \chi^2(Q \| P)\bigr) - (\mathbb{E}_Q[\ell])^2.
$$
5. **Exact Kish effective-sample variance factor:** $\mathrm{Var}_P(w) = \chi^2(Q \| P)$, giving $n_{\mathrm{eff}}(n) = n / (1 + \chi^2(Q \| P))$.

### Theorem 3 (`ben_david_domain_adapt_bound` — Sharp Domain Adaptation Bound & Concept-Drift Floor)
Let $R_P(h, f) := \mathbb{E}_P[|h - f|]$ for target functions $f_P, f_Q : \alpha \to \mathbb{R}$.
1. For any hypotheses $h, h^* : \alpha \to [0, 1]$,
$$
R_Q(h, f_Q) \le R_P(h, f_P) + \mathrm{TV}(P, Q) + \bigl(R_P(h^*, f_P) + R_Q(h^*, f_Q)\bigr)
$$
(with sharp constant $1$ on $\mathrm{TV}$, via Theorem 1 on $|h - h^*| \in [0, 1]$).
2. Under pure covariate shift ($f_P = f_Q \in [0, 1]$), $R_Q(h, f_P) \le R_P(h, f_P) + \mathrm{TV}(P, Q)$.
3. **Concept-drift impossibility floor:** For **every** $h : \alpha \to \mathbb{R}$,
$$
R_P(h, f_P) + R_Q(h, f_Q) \ge \sum_{x \in \alpha} \min\bigl(P(x), Q(x)\bigr)\,\bigl|f_P(x) - f_Q(x)\bigr|,
$$
attained identically by $h_{\mathrm{opt}}(x) = f_P(x)$ if $Q(x) \le P(x)$ and $f_Q(x)$ otherwise.

### Theorem 4 (`wasserstein1_risk_shift` — Kantorovich–Rubinstein Coupling Envelope & Discrete Attainment)
1. For any coupling $\pi \ge 0$ with marginals $P$ and $Q$, cost $d(x, y)$, and $L$-Lipschitz loss $|\ell(y) - \ell(x)| \le L\,d(x, y)$,
$$
\bigl|\mathbb{E}_Q[\ell] - \mathbb{E}_P[\ell]\bigr| \le L \sum_{x, y} \pi(x, y)\,d(x, y).
$$
2. For every $P, Q$, the explicit coupling
$$
\pi^*(x, y) = \min(P(x), Q(x))\,\mathbf{1}_{x = y} + \frac{(P(x) - Q(x))_+ (Q(y) - P(y))_+}{\mathrm{TV}(P, Q)}
$$
(and diagonal coupling when $\mathrm{TV} = 0$) has marginals $P, Q$ and exact $0$-$1$ transport cost $\sum_{x \neq y} \pi^*(x, y) = \mathrm{TV}(P, Q)$.

### Theorem 5 (`multi_target_bayes_conflict` — Multi-Target Pythagorean Decomposition & Minimax Conflict Floor)
Given $S$ target domains $s \in \beta$ with mixture weights $\pi \in \Delta(\beta)$, distributions $P_s \ge 0$, and targets $y_s : \alpha \to \mathbb{R}$, define the pooled marginal $\bar{P}(x) := \sum_s \pi_s P_s(x)$, consensus target $\bar{y}(x) := (\sum_s \pi_s P_s(x) y_s(x)) / \bar{P}(x)$, and irreducible conflict
$$
\mathcal{C}(\pi, P, y) := \sum_{s \in \beta} \pi_s\,\mathbb{E}_{P_s}\!\bigl[(y_s - \bar{y})^2\bigr].
$$
1. **Exact Pythagorean identity:** For every predictor $h : \alpha \to \mathbb{R}$,
$$
\sum_{s \in \beta} \pi_s\,\mathbb{E}_{P_s}\!\bigl[(h - y_s)^2\bigr] = \mathbb{E}_{\bar{P}}\!\bigl[(h - \bar{y})^2\bigr] + \mathcal{C}(\pi, P, y).
$$
2. **Mixture and worst-target minimax floor:** Every $h$ satisfies both $\sum_s \pi_s R_s(h) \ge \mathcal{C}(\pi, P, y)$ and $\max_{s \in \beta} R_s(h) \ge \mathcal{C}(\pi, P, y)$.
3. **Shared-marginal pairwise identity:** When $P_s = P_0$ for all $s$,
$$
\mathcal{C}(\pi, P, y) = \frac{1}{2}\sum_{s, t \in \beta} \pi_s \pi_t\,\mathbb{E}_{P_0}\!\bigl[(y_s - y_t)^2\bigr].
$$

### Theorem 6 (`active_anchoring_chi2_collapse` — Exact Active Target-Domain Anchoring $\chi^2$ Collapse)
For **any** finite distributions $P, Q$ (even with completely disjoint supports!) and mixture source $P_\lambda := (1 - \lambda) P + \lambda Q$ with anchor fraction $\lambda \in (0, 1]$:
1. **Support-independent cap:** $\chi^2(Q \| P_\lambda) \le (1 - \lambda) / \lambda$ (guaranteeing Kish effective sample size $n_{\mathrm{eff}} \ge \lambda n$).
2. **Exact sharpness ($\lambda < 1$):** $\chi^2(Q \| P_\lambda) = (1 - \lambda)/\lambda$ if and only if $P(x) Q(x) = 0$ for all $x$ (disjoint supports).
3. **Exact linear contraction:** For $0 < \lambda_1 \le \lambda_2 \le 1$ with $\lambda_1 < 1$,
$$
\chi^2(Q \| P_{\lambda_2}) \le \frac{1 - \lambda_2}{1 - \lambda_1}\,\chi^2(Q \| P_{\lambda_1}) \le \chi^2(Q \| P_{\lambda_1}).
$$
4. **Contraction relative to unanchored source:** Whenever $P > 0$, $\chi^2(Q \| P_\lambda) \le (1 - \lambda)\,\chi^2(Q \| P)$.

### Theorem 7 (`clipped_iw_bias_variance_tradeoff` — Sharp Clipped Importance-Weighting Trade-Off)
For $P > 0$, $0 \le \ell(x) \le B$, and clipping threshold $M > 0$ with $w_M(x) := \min(Q(x)/P(x), M)$:
1. **Exact non-negative bias and $1/(4M)$ tail bound:**
$$
0 \le \mathbb{E}_Q[\ell] - \mathbb{E}_P[w_M \ell] \le \frac{B}{4 M}\bigl(1 + \chi^2(Q \| P)\bigr)
$$
(4× tighter than Markov's $B(1 + \chi^2)/M$, from the exact identity $(w - 2M)^2 \ge 0 \implies w - M \le w^2/(4M)$).
2. **Distribution-free variance cap:** $\mathrm{Var}_P(w_M \ell) \le \mathbb{E}_P[(w_M \ell)^2] \le B^2 M$.

Combining (1) and (2) yields the non-asymptotic $n$-sample MSE ceiling $\mathrm{MSE}(M, n) \le B^2\bigl(\frac{(1+\chi^2)^2}{16 M^2} + \frac{M}{n}\bigr)$, minimized at $M^* = \bigl(\frac{n(1+\chi^2)^2}{8}\bigr)^{1/3}$ with rate $\mathrm{MSE}^* \le \frac{3}{4} B^2 \bigl(\frac{1 + \chi^2}{n}\bigr)^{2/3}$.

### Theorem 8 (`shift_envelope_hierarchy` — Unified TV / Pinsker / Popoviciu / $\chi^2$ Hierarchy)
For $P > 0$, $Q \ge 0$, and $\ell \in [a, b]$:
$$
\bigl|\mathbb{E}_Q[\ell] - \mathbb{E}_P[\ell]\bigr| \le (b - a)\,\mathrm{TV}(P, Q) \le (b - a)\sqrt{\tfrac{1}{2}\mathrm{KL}(Q \| P)}
$$
and simultaneously
$$
\bigl|\mathbb{E}_Q[\ell] - \mathbb{E}_P[\ell]\bigr| \le \sqrt{\mathrm{Var}_P(\ell)\,\chi^2(Q \| P)} \le \frac{b - a}{2}\sqrt{\chi^2(Q \| P)}.
$$

---

## 3. Exact Worked Examples (`solved/distribution_shift.py`)

### 3.1 Active Target-Domain Anchoring Collapse

Compare a completely disjoint shift $P_{\mathrm{disj}} = (\tfrac{1}{2}, \tfrac{1}{2}, 0, 0)$ vs. $Q_{\mathrm{disj}} = (0, 0, \tfrac{1}{2}, \tfrac{1}{2})$ ($\chi^2 = +\infty$) against a heavy overlapping shift $P_{\mathrm{shift}} = (0.45, 0.45, 0.05, 0.05)$ vs. $Q_{\mathrm{shift}} = (0.05, 0.05, 0.45, 0.45)$ (unanchored $\chi^2 = 64/9 \approx 7.111$, relative ESS $= 12.33\%$):

| Anchor $\lambda$ | Universal cap $(1-\lambda)/\lambda$ | $\chi^2_{\mathrm{disjoint}}$ | $\chi^2_{\mathrm{shifted}}$ | Guaranteed $\mathrm{ESS}/n \ge \lambda$ | Actual $\mathrm{ESS}_{\mathrm{shifted}}/n$ |
|---:|---:|---:|---:|---:|---:|
| $0.01$ | $99.0000$ | $99.0000$ | $6.5112$ | $0.0100$ | $0.1331$ |
| $0.05$ | $19.0000$ | $19.0000$ | $4.7973$ | $0.0500$ | $0.1725$ |
| $0.10$ | $9.0000$ | $9.0000$ | $3.5122$ | $0.1000$ | $0.2216$ |
| $0.25$ | $3.0000$ | $3.0000$ | $1.7143$ | $0.2500$ | $0.3684$ |
| $0.50$ | $1.0000$ | $1.0000$ | $0.6400$ | $0.5000$ | $0.6098$ |

### 3.2 Clipped Importance-Weighting Bias-Variance Trade-Off

For $P = (19/20, 1/20)$, $Q = (1/2, 1/2)$ ($\chi^2(Q \| P) = 81/19 \approx 4.2632$, max ratio $w = 10$), and loss $\ell = (0.1, 0.9)$ ($B = 1$):

| Clip $M$ | True bias | Sharp bound $\frac{B}{4M}(1+\chi^2)$ | $\mathrm{Var}_P(w_M \ell)$ | $\mathbb{E}_P[(w_M \ell)^2]$ | Cap $B^2 M$ |
|---:|---:|---:|---:|---:|---:|
| $2$ | $0.36000$ | $0.65789$ | $0.14503$ | $0.16463$ | $2.0$ |
| $4$ | $0.27000$ | $0.32895$ | $0.59773$ | $0.65063$ | $4.0$ |
| $6$ | $0.18000$ | $0.21930$ | $1.35823$ | $1.46063$ | $6.0$ |
| $8$ | $0.09000$ | $0.16447$ | $2.42653$ | $2.59463$ | $8.0$ |
| $10$ | $0.00000$ | $0.13158$ | $3.80263$ | $4.05263$ | $10.0$ |

### 3.3 Four-Target Multi-Domain Bayes Conflict

With uniform weights $\pi = (1/4, 1/4, 1/4, 1/4)$, shared marginal $P_0 = (1/2, 1/2)$, and four target profiles $y_1 = (8, 5)$, $y_2 = (7, 6)$, $y_3 = (6, 8)$, $y_4 = (5, 9)$, the consensus predictor is $\bar{y} = (13/2, 7)$ and the irreducible conflict floor is exactly $\mathcal{C} = 15/8 = 1.875$. Every single predictor incurs at least $1.875$ average MSE and at least $1.875$ worst-target MSE.

---

## 4. Primary Literature & Attribution

- **Ben-David, Blitzer, Crammer, Kulesza, Pereira & Vaughan (2010)**, *Machine Learning* 79, 151–175: theory of learning from different domains (Theorem 3).
- **Cortes, Mansour & Mohri (2010)**, *NeurIPS* 23: learning bounds for importance weighting and $\chi^2$/Rényi-2 variance analysis (Theorem 2).
- **Ionides (2008)**, *J. Comput. Graph. Stat.* 17(2), 295–311; **Bottou et al. (2013)**, *JMLR* 14: truncated/clipped importance sampling bias-variance analysis (Theorem 7).
- **Villani (2009)**, *Optimal Transport: Old and New* (Springer): Kantorovich–Rubinstein coupling duality and discrete TV transport (Theorem 4).
- **Kish (1965)**, *Survey Sampling* (Wiley): effective sample size for weighted estimators (Theorems 2 & 6).

**Novelty label:** Certified unifying formalization with strengthened finite-sample constants. The perspective-convexity contraction $\chi^2(Q \| P_{\lambda_2}) \le \frac{1-\lambda_2}{1-\lambda_1}\chi^2(Q \| P_{\lambda_1})$ for arbitrary-support active anchoring (Theorem 6), the $1/(4M)$ exact quadratic clipping-bias ceiling (Theorem 7), and the sharp-constant Ben-David + concept-drift attainment pair (Theorem 3) are unified here in one self-contained, axiom-audited Lean 4 / Mathlib kernel development.
