# Sharp Correlated Portfolio Hit-Probability Bounds and Submodular Certificates

**Status.** Complete Lean 4 / Mathlib formalization in [`formal/Formal/Stats/PortfolioBounds.lean`](../../formal/Formal/Stats/PortfolioBounds.lean); exact rational arithmetic implementation in [`solved/portfolio_bounds.py`](../../solved/portfolio_bounds.py) and tests in [`tests/test_correlated_portfolio_bounds.py`](../../tests/test_correlated_portfolio_bounds.py).

## Problem and scope

Consider selecting a finite portfolio $S \subseteq \mathcal{C}$ of at most $k$ candidates (designs, assays, hypotheses, or components) where candidate $i$ succeeds on an event $H_i \subseteq \Omega$ in a finite probability space $(\Omega, \mu)$ with $\mu(\omega) \ge 0$ and $\sum_{\omega \in \Omega} \mu(\omega) = 1$. The **portfolio hit probability** — the probability that at least one selected candidate succeeds — is
$$F(S) := \mu\!\left(\bigcup_{i \in S} H_i\right) = \sum_{\omega \in \bigcup_{i \in S} H_i} \mu(\omega).$$

When candidates share common failure modes (correlated scaffolds, shared experimental bottlenecks, or common latent factors), the naive independent estimate $1 - \prod_{i \in S}(1 - p_i)$ systematically overstates $F(S)$. Three questions arise:

1. **Algorithmic optimization and online certification.** Given an exact or sample-averaged discrete distribution $(\Omega, \mu)$, how tight is greedy selection of $S$ of size $k$, and how can one certify its optimality gap on a specific instance without solving an NP-hard maximum coverage problem?
2. **Distribution-free union bounds from pairwise overlaps.** Given only marginal hit probabilities $S_1 = \sum_{i \in S} \mathbb{P}(H_i)$ and pairwise co-hit probabilities $2 S_2 = \sum_{i \neq j \in S} \mathbb{P}(H_i \cap H_j)$, what sharp lower and upper bounds constrain $F(S)$?
3. **Sharp two-sided moment envelope under exchangeability.** In an exchangeable (de Finetti latent-factor) portfolio where conditional on a latent state $\omega \sim \mu$ the $k$ candidates succeed independently with probability $Q(\omega) \in [0, 1]$, having marginal mean $\mathbb{E}[Q] = p \in (0, 1)$ and pairwise intra-class correlation $\rho = \mathrm{Var}(Q)/(p(1-p)) \in [0, 1]$, what are the **exact sharpest possible** lower and upper bounds on
$$F_k(Q) := 1 - \mathbb{E}\!\left[(1 - Q)^k\right]$$
that hold over all latent distributions matching $(p, \rho)$?

## Primary literature and novelty

- **Theorem 1 (Submodular greedy guarantee and online upper certificate)** formalizes the classical Nemhauser–Wolsey–Fisher (1978) $(1 - e^{-1})$ approximation guarantee and the Minoux (1978) / Leskovec et al. (2007) data-dependent online submodular upper bound for weighted coverage objectives.
- **Theorem 2 (Distribution-free pairwise union bounds)** formalizes the sharp Dawson–Sankoff (1967) inequality, the Chung–Erdős (1952) second-moment bound, and the Hunter (1976) / Worsley (1982) chain upper bound.
- **Theorem 3 (Sharp two-sided exchangeable hit-portfolio envelope)** gives an explicit closed-form two-sided envelope for $1 - \mathbb{E}[(1-Q)^k]$ directly in terms of $(p, \rho, k)$, proved via elementary Hermite quadratic polynomials without invoking measure-theoretic duality, together with explicit universal two-point witnesses attaining both bounds simultaneously for every $k \ge 1$. Mathematically, this is an explicit realization of the Karlin–Studden (1966) / Krein–Nudelman (1977) principal representations for the Chebyshev system $\{1, x, x^2, x^k\}$ on $[0, 1]$ with two prescribed moments; we classify the full entry as a **formalized synthesis and sharp operational envelope** rather than claiming priority on classical moment theory.

## Main statements

### Theorem 1 (Monotonicity, submodularity, online optimality certificate, and greedy guarantee)

For any non-negative weights $\mu : \Omega \to \mathbb{R}_{\ge 0}$ and events $H : \iota \to \mathcal{P}_{\mathrm{fin}}(\Omega)$:

1. (**Monotonicity and submodularity.**) For all $S \subseteq T$ and $e \in \iota$,
   $$F(S) \le F(T) \quad\text{and}\quad F(T \cup \{e\}) - F(T) \le F(S \cup \{e\}) - F(S).$$
2. (**Online data-dependent optimality certificate.**) For any monotone submodular $f$ with $f(\emptyset) = 0$, any reference subset $S$, any target subset $S^\ast$ of size $|S^\ast| \le k$, and any marginal-gain cap $M$ satisfying $f(S \cup \{e\}) - f(S) \le M$ for all $e \in S^\ast$,
   $$f(S^\ast) \le f(S) + \sum_{e \in S^\ast} \bigl(f(S \cup \{e\}) - f(S)\bigr) \le f(S) + k M.$$
   In particular, evaluating the sum of the $k$ largest marginal gains at every greedy prefix $S_0, \dots, S_k$ yields a certified instance-specific upper bound on $\max_{|S^\ast| \le k} f(S^\ast)$.
3. (**Nemhauser–Wolsey–Fisher greedy guarantee.**) For any monotone submodular $f$ with $f(\emptyset) = 0$, $f \ge 0$, and any $k$-step greedy sequence $S_0 = \emptyset \subseteq S_1 \subseteq \dots \subseteq S_k$ maximizing marginal gain at each step over a ground set containing $S^\ast$ with $|S^\ast| \le k$ ($k \ge 1$),
   $$\left(1 - \left(1 - \frac{1}{k}\right)^k\right) f(S^\ast) \le f(S_k) \qquad\text{and}\qquad \left(1 - e^{-1}\right) f(S^\ast) \le f(S_k).$$

### Theorem 2 (Pairwise-overlap union bounds)

Let $S_1 := \sum_{i \in S} \mu(H_i)$ and $2 S_2 := \sum_{i \in S} \sum_{j \in S \setminus \{i\}} \mu(H_i \cap H_j)$.

1. (**Dawson–Sankoff 1967.**) For every integer $m \ge 1$,
   $$\frac{2}{m + 1}\,S_1 - \frac{1}{m(m + 1)}\,(2 S_2) \;\le\; F(S).$$
   Maximizing over $m \in \mathbb{N}_{\ge 1}$ gives $m^\ast = \lfloor 2 S_2 / S_1 \rfloor + 1$ whenever $S_1 > 0$.
2. (**Chung–Erdős 1952.**)
   $$S_1^2 \;\le\; F(S)\,\bigl(S_1 + 2 S_2\bigr).$$
3. (**Hunter–Worsley chain upper bound.**) For any ordered sequence $A_0, \dots, A_{k-1} \subseteq \Omega$ ($k \ge 1$),
   $$\mu\!\left(\bigcup_{r=0}^{k-1} A_r\right) \;\le\; \sum_{r=0}^{k-1} \mu(A_r) - \sum_{r=0}^{k-2} \mu(A_r \cap A_{r+1}).$$

### Theorem 3 (Sharp two-sided exchangeable hit-portfolio envelope)

Let $(\Omega, \mu)$ be a finite probability space ($\mu \ge 0$, $\sum_\omega \mu(\omega) = 1$) and let $Q : \Omega \to [0, 1]$ satisfy
$$\mathbb{E}[Q] = p \in (0, 1), \qquad \mathrm{Var}(Q) = \rho\,p(1 - p), \qquad \rho \in [0, 1].$$
Then for every portfolio size $k \ge 1$,
$$\frac{p}{p + \rho(1 - p)}\Bigl(1 - (1 - p)^k (1 - \rho)^k\Bigr) \;\le\; 1 - \mathbb{E}\!\left[(1 - Q)^k\right] \;\le\; 1 - (1 - p)\bigl(1 - p(1 - \rho)\bigr)^{k-1}.$$

Moreover, **both bounds are sharp and attained simultaneously for all $k \ge 1$** by two explicit, $k$-independent two-point latent distributions:

- **Upper witness** (attains the upper envelope for every $k \ge 1$):
  $$Q = 1 \text{ with prob. } \frac{p\rho}{1 - p(1 - \rho)}, \qquad Q = p(1 - \rho) \text{ with prob. } \frac{1 - p}{1 - p(1 - \rho)}.$$
- **Lower witness** (attains the lower envelope for every $k \ge 1$):
  $$Q = 0 \text{ with prob. } \frac{\rho(1 - p)}{p + \rho(1 - p)}, \qquad Q = 1 - (1 - p)(1 - \rho) \text{ with prob. } \frac{p}{p + \rho(1 - p)}.$$

#### Corollary (Irreducible correlation ceiling and effective portfolio size)

1. **Infinite-portfolio lower saturation.** For every $\rho > 0$, even as $k \to \infty$, the worst-case exchangeable portfolio hit probability never exceeds
   $$\lim_{k \to \infty} L(p, \rho, k) = \frac{p}{p + \rho(1 - p)} < 1.$$
   An adversarial common-mode failure atom of mass $\frac{\rho(1 - p)}{p + \rho(1 - p)}$ at $Q = 0$ is consistent with $(p, \rho)$ and caps guaranteed hit probability strictly below $1$ regardless of how many correlated candidates are added.
2. **Strict loss relative to independence.** Whenever $\rho > 0$ and $k \ge 2$, the upper envelope satisfies $1 - (1 - p)(1 - p(1 - \rho))^{k-1} < 1 - (1 - p)^k$: no exchangeable portfolio with positive pairwise correlation can achieve the independent hit probability. For small $p$, the leading exponent scales as $1 + (k - 1)(1 - \rho)$ rather than $k$.
3. **Reduction to independence and comonotonicity.** At $\rho = 0$, both bounds collapse to $1 - (1 - p)^k$; at $\rho = 1$, both bounds collapse to $p$ for every $k \ge 1$.

## Proof outline

### Theorem 1
For $S \subseteq T$ and $e \in \iota$, set-theoretic manipulation yields $(H_e \setminus \bigcup_{i \in T} H_i) \subseteq (H_e \setminus \bigcup_{i \in S} H_i)$, so summing $\mu \ge 0$ immediately gives diminishing returns. Telescoping over $S^\ast \setminus S$ gives $f(S \cup S^\ast) - f(S) \le \sum_{e \in S^\ast} (f(S \cup \{e\}) - f(S))$, establishing the online certificate. Setting $M = f(S_{t+1}) - f(S_t)$ at greedy step $t$ gives the recurrence $f(S^\ast) - f(S_{t+1}) \le (1 - 1/k)(f(S^\ast) - f(S_t))$, whose induction yields $f(S_k) \ge (1 - (1 - 1/k)^k) f(S^\ast) \ge (1 - e^{-1}) f(S^\ast)$ via $1 - 1/k \le e^{-1/k}$.

### Theorem 2
Let $N(\omega) = |\{i \in S : \omega \in H_i\}|$. Double counting gives $\sum_\omega \mu(\omega) N(\omega) = S_1$ and $\sum_\omega \mu(\omega) N(\omega)(N(\omega) - 1) = 2 S_2$.
- **Dawson–Sankoff:** Because no integer $N \in \mathbb{N}$ lies strictly between $m$ and $m + 1$, every $N \in \mathbb{N}$ satisfies $(N - m)(N - (m + 1)) \ge 0$, which rearranges to $2 m N - N(N - 1) \le m(m + 1)\mathbf{1}_{N \ge 1}$ (also holding with equality $0 \le 0$ when $N = 0$). Multiplying by $\mu(\omega) \ge 0$, summing over $\omega$, and dividing by $m(m + 1) > 0$ gives the inequality.
- **Chung–Erdős:** Apply Cauchy–Schwarz on $\bigcup_{i \in S} H_i$ to $\sqrt{\mu(\omega)}$ and $\sqrt{\mu(\omega)}\,N(\omega)$, using $N^2 = N + N(N - 1)$.
- **Hunter–Worsley:** Induct on $k$ using $\mu(U \cup B) = \mu(U) + \mu(B) - \mu(U \cap B)$ and $A_{k-2} \cap A_{k-1} \subseteq U \cap A_{k-1}$.

### Theorem 3 (Hermite polynomial duality)
Write $X = 1 - Q \in [0, 1]$, so $\mathbb{E}[X] = m := 1 - p$ and $\mathbb{E}[X^2] = m\,x_1$, where $x_1 := 1 - p(1 - \rho) \in (0, 1]$. For $k = 1$, both bounds equal $p$ identically. For $k \ge 2$:

- **Upper envelope (lower bound on $\mathbb{E}[X^k]$).** By induction on $k \ge 2$, convexity of $x \mapsto x^{k-1}$ on $[0, \infty)$ gives $(k - 1) x_1^{k-2} x - (k - 2) x_1^{k-1} \le x^{k-1}$. Multiplying by $x \ge 0$ yields the Hermite quadratic touching $x^k$ at $x_1$ and passing through $(0, 0)$:
  $$(k - 1) x_1^{k-2} x^2 - (k - 2) x_1^{k-1} x \;\le\; x^k \qquad (\forall x \ge 0).$$
  Taking expectations with $\mathbb{E}[X] = m$ and $\mathbb{E}[X^2] = m x_1$ gives $m x_1^{k-1} \le \mathbb{E}[X^k]$, hence $1 - \mathbb{E}[X^k] \le 1 - (1 - p)(1 - p(1 - \rho))^{k-1}$.
- **Lower envelope (upper bound on $\mathbb{E}[X^k]$).** Set $x_0 := (1 - p)(1 - \rho) \in (0, 1)$. For all $u \in \mathbb{R}$ and $k \ge 2$, induction establishes the exact polynomial factorization
  $$u^k - x_0^k - k x_0^{k-1}(u - x_0) = (u - x_0)^2\,g_k(u), \qquad g_k(u) := \sum_{i=0}^{k-2} (k - 1 - i)\,u^i\,x_0^{k - 2 - i}.$$
  Because every coefficient of $g_k$ is non-negative, $g_k(x) \le g_k(1)$ for all $x \in [0, 1]$, giving the Hermite quadratic touching $x^k$ at $x_0$ and passing through $(1, 1)$:
  $$x^k \;\le\; x_0^k + k x_0^{k-1}(x - x_0) + \frac{1 - x_0^k - k x_0^{k-1}(1 - x_0)}{(1 - x_0)^2}(x - x_0)^2 \qquad (\forall x \in [0, 1]).$$
  Taking expectations uses $\mathbb{E}[X - x_0] = \rho(1 - p)$ and $\mathbb{E}[(X - x_0)^2] = \rho(1 - p)(1 - x_0)$, so all derivative terms cancel algebraically to yield
  $$\mathbb{E}[X^k] \;\le\; \frac{\rho(1 - p)}{p + \rho(1 - p)} + \frac{p}{p + \rho(1 - p)}\,x_0^k,$$
  which rearranges to the stated lower envelope.
- **Sharpness.** Direct rational substitution verifies that the two stated two-point laws satisfy $\sum \mu = 1$, $Q \in [0, 1]$, $\mathbb{E}[Q] = p$, $\mathrm{Var}(Q) = \rho p(1 - p)$, and attain exact equality in the upper and lower envelopes respectively for every $k \ge 1$.

## Worked numerical table

Exact rational values rounded to four decimal places for marginal hit rate $p = 0.20$ across intra-class correlation $\rho$ and portfolio size $k$ (verified by [`solved/portfolio_bounds.py`](../../solved/portfolio_bounds.py)):

| $\rho$ | $k$ | Chung–Erdős | Dawson–Sankoff | Sharp Exchangeable Lower | Sharp Exchangeable Upper | Naive Independent $1-(1-p)^k$ | $\lim_{k\to\infty} L$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $0.00$ | $5$ | $0.5556$ | $0.6000$ | $0.6723$ | $0.6723$ | $0.6723$ | $1.0000$ |
| $0.00$ | $10$ | $0.7143$ | $0.7333$ | $0.8926$ | $0.8926$ | $0.8926$ | $1.0000$ |
| $0.10$ | $5$ | $0.4717$ | $0.4800$ | $0.5761$ | $0.6383$ | $0.6723$ | $0.7143$ |
| $0.10$ | $10$ | $0.5682$ | $0.5800$ | $0.6875$ | $0.8659$ | $0.8926$ | $0.7143$ |
| $0.25$ | $5$ | $0.3846$ | $0.4000$ | $0.4611$ | $0.5824$ | $0.6723$ | $0.5000$ |
| $0.25$ | $10$ | $0.4348$ | $0.4400$ | $0.4970$ | $0.8147$ | $0.8926$ | $0.5000$ |
| $0.50$ | $5$ | $0.2941$ | $0.3000$ | $0.3299$ | $0.4751$ | $0.6723$ | $0.3333$ |
| $0.50$ | $10$ | $0.3125$ | $0.3143$ | $0.3333$ | $0.6901$ | $0.8926$ | $0.3333$ |
| $0.75$ | $10$ | $0.2439$ | $0.2444$ | $0.2500$ | $0.4958$ | $0.8926$ | $0.2500$ |

Notice that for $\rho = 0.25$ and $k = 10$, naive independence predicts $89.26\%$ hit probability, whereas every exchangeable model is strictly below $81.47\%$, and the worst-case model sits at $49.70\%$ (strictly tighter than Dawson–Sankoff's $44.00\%$ and Chung–Erdős's $43.48\%$, and capped at $50.00\%$ even for $k \to \infty$).

## Primary references

- K. L. Chung and P. Erdős, *On the application of the Borel–Cantelli lemma*, Trans. Amer. Math. Soc. **72** (1952), 179–186. [doi:10.1090/S0002-9947-1952-0045327-5](https://doi.org/10.1090/S0002-9947-1952-0045327-5)
- D. A. Dawson and D. Sankoff, *An inequality for probabilities*, Proc. Amer. Math. Soc. **18** (1967), 504–507. [doi:10.1090/S0002-9939-1967-0211424-0](https://doi.org/10.1090/S0002-9939-1967-0211424-0)
- D. Hunter, *An upper bound for the probability of a union*, J. Appl. Probab. **13** (1976), 597–603. [doi:10.2307/3212481](https://doi.org/10.2307/3212481)
- K. J. Worsley, *An improved Bonferroni inequality and applications*, Biometrika **69** (1982), 297–302. [doi:10.1093/biomet/69.2.297](https://doi.org/10.1093/biomet/69.2.297)
- G. L. Nemhauser, L. A. Wolsey, and M. L. Fisher, *An analysis of approximations for maximizing submodular set functions—I*, Math. Program. **14** (1978), 265–294. [doi:10.1007/BF01588971](https://doi.org/10.1007/BF01588971)
- M. Minoux, *Accelerated greedy algorithms for maximizing submodular set functions*, Optimization Techniques, Lecture Notes in Control and Information Sciences **7** (1978), 234–243. [doi:10.1007/BFb0006528](https://doi.org/10.1007/BFb0006528)
- S. Karlin and W. J. Studden, *Tchebycheff Systems: With Applications in Analysis and Statistics*, Wiley–Interscience, 1966.
- M. G. Krein and A. A. Nudelman, *The Markov Moment Problem and Extremal Problems*, Translations of Mathematical Monographs **50**, AMS, 1977.
