# Generator-vs-Selector Regret Decomposition, Best-of-K Sample Walls, Diminishing Returns, and Scorer Noise Bounds

## 1. Statement of the Problem

Sample-and-rerank (Best-of-$K$) inference pipelines couple a candidate generator with a scoring/ranking selector. Diagnosing whether performance is bottlenecked by candidate generation or by reranking accuracy requires exact separation bounds. We prove five distribution-free theorems:

1. **Generator-Ceiling vs. Selector-Regret Exact Decomposition:** Over any finite target distribution $w$ ($\sum w_m = 1$) with selected quality $q_{\mathrm{sel}}(m) \le q_{\max}(m) \le 1$, total shortfall from perfection splits into two exact nonnegative terms:
   $$1 - \mathbb{E}[q_{\mathrm{sel}}] = \underbrace{\bigl(1 - \mathbb{E}[q_{\max}]\bigr)}_{\text{generator ceiling gap } \ge 0} + \underbrace{\bigl(\mathbb{E}[q_{\max}] - \mathbb{E}[q_{\mathrm{sel}}]\bigr)}_{\text{selector regret } \ge 0}.$$
2. **Best-of-$K$ Hit-Rate Sample-Complexity Sandwich:** For per-sample success probability $p \in (0, 1)$ and failure tolerance $\delta \in (0, 1)$, achieving $1 - (1 - p)^K \ge 1 - \delta$ is equivalent to $K \ge K^* = \frac{\ln(1/\delta)}{-\ln(1 - p)}$, which obeys the exact two-sided sandwich
   $$\frac{1 - p}{p}\ln\frac{1}{\delta} \le K^* \le \frac{1}{p}\ln\frac{1}{\delta}.$$
3. **Best-of-$K$ Oracle Diminishing Returns & $1/(K + 1)$ Ceiling:** For any discrete distribution on $[0, 1]$ expressed via layer-cake increments $\Delta_j \ge 0$ ($\sum_j \Delta_j \le 1$) and CDF values $F_j \in [0, 1]$, the Best-of-$K$ expected maximum $\mu(K) = \sum_j \Delta_j(1 - F_j^K)$ has nonnegative, monotonically nonincreasing marginal gains $g(K) = \mu(K + 1) - \mu(K)$ satisfying
   $$(K + 1)\,g(K) \le \mu(K + 1) \le 1 \qquad (\forall K \ge 0).$$
4. **Normalized Capture Fraction & Generator-Spread Ceiling:** Whenever $\mu_{\mathrm{rand}} \le \mu_{\mathrm{sel}} \le \mu_{\mathrm{oracle}}$ with $\mu_{\mathrm{rand}} < \mu_{\mathrm{oracle}}$, the capture fraction $\kappa = (\mu_{\mathrm{sel}} - \mu_{\mathrm{rand}})/(\mu_{\mathrm{oracle}} - \mu_{\mathrm{rand}}) \in [0, 1]$ exactly reconstructs $\mu_{\mathrm{sel}} = \mu_{\mathrm{rand}} + \kappa(\mu_{\mathrm{oracle}} - \mu_{\mathrm{rand}})$ and enforces $\mu_{\mathrm{sel}} - \mu_{\mathrm{rand}} \le \varepsilon$ whenever generator spread $\mu_{\mathrm{oracle}} - \mu_{\mathrm{rand}} \le \varepsilon$.
5. **Bounded-Error Scorer Top-1 Regret & Identification Margin:** If a noisy scorer satisfies $|\hat{s}_k - q_k| \le \varepsilon$ uniformly across $K$ candidates and chooses $k_{\mathrm{sel}} \in \arg\max_k \hat{s}_k$, then $q_{k_{\mathrm{opt}}} - q_{k_{\mathrm{sel}}} \le 2\varepsilon$; if every suboptimal candidate lags by strictly more than $2\varepsilon$, then $k_{\mathrm{sel}} = k_{\mathrm{opt}}$ uniquely; and for every $\varepsilon \ge 0$, a 2-candidate witness attains $q_{k_{\mathrm{opt}}} - q_{k_{\mathrm{sel}}} = 2\varepsilon$.

## 2. Proofs

Theorem 1 applies monotonicity of nonnegative weighted sums. Theorem 2 takes logarithms of $(1 - p)^K \le \delta$ and bounds $-\ln(1 - p)$ on both sides using $\ln t \le t - 1$ at $t = 1 - p$ and $t = (1 - p)^{-1}$. Theorem 3 expands $g(K) = \sum_j \Delta_j F_j^K (1 - F_j) \ge 0$, uses $F_j^{K+1} \le F_j^K$ for monotonicity, and telescopes $\mu(K + 1) = \sum_{k=0}^K g(k) \ge (K + 1) g(K)$. Theorem 4 is direct algebra. Theorem 5 combines $q_{k_{\mathrm{opt}}} \le \hat{s}_{k_{\mathrm{opt}}} + \varepsilon \le \hat{s}_{k_{\mathrm{sel}}} + \varepsilon \le q_{k_{\mathrm{sel}}} + 2\varepsilon$ with the constructive witness $q = (2\varepsilon, 0), \hat{s} = (\varepsilon, \varepsilon)$.

## 3. Literature Context

Order-statistic expectations, diminishing returns of Best-of-$K$ sampling, and extreme-value sample complexity follow David and Nagaraja (2003, *Order Statistics*, 3rd ed., Wiley, [doi:10.1002/0471722162](https://doi.org/10.1002/0471722162)).
