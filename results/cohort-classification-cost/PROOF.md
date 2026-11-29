# Measurement complexity of adaptive threshold screening

**Status: research proof draft with complete Lean 4 / Mathlib formalization; independent
mathematical review pending.** The adaptive transportation inequality is due to Kaufmann, Cappé,
and Garivier (2016) and the thresholding bandit problem to Locatelli, Gutzeit, and Carpentier
(2016). Our contribution is a self-contained Lean 4 / Mathlib formalization of the finite-horizon
adaptive KL decomposition and transportation lemma from first principles, combined with a clean
convexity proof of the exact-constant simultaneous-FWER lower bound for product-separable
protocols that matches the one-sided sub-Gaussian Chernoff upper bound to asymptotic constant $1$.

## 1. Setting

Let $N \ge 1$ candidates have unknown means $\mu_1, \dots, \mu_N \in \mathbb{R}$, and fix a
classification threshold $\tau \in \mathbb{R}$ and separation scale $\Delta > 0$. Each candidate
satisfies the margin condition $|\mu_i - \tau| \ge \Delta / 2$ (so nearest above- and
below-threshold means are separated by $\Delta$). Measuring candidate $i$ produces independent
$\sigma$-sub-Gaussian observations (in the canonical Gaussian model,
$X_{i, t} \sim \mathcal{N}(\mu_i, \sigma^2)$).

An **adaptive sequential screening protocol** $\pi$ of bounded horizon $T$ chooses at each step,
as an arbitrary function of the entire realized history, either to stop and emit a (possibly
randomized) decision probability $d \in [0, 1]$, or to sample an arm $a \in \{1, \dots, N\}$ and
branch on the observed outcome $\omega \in \Omega$.

Define the symmetric binary Kullback–Leibler divergence on $(0, \tfrac{1}{2}]$:

$$\mathrm{symKL}(\varepsilon) \;:=\; \mathrm{kl}(\varepsilon \| 1 - \varepsilon)
  \;=\; (1 - 2\varepsilon)\ln\!\left(\frac{1 - \varepsilon}{\varepsilon}\right).$$

## 2. Adaptive KL decomposition and the transportation lemma

**Theorem 1 (Adaptive KL decomposition and Kaufmann–Cappé–Garivier transportation lemma).**
Let $\pi$ be any valid finite-horizon adaptive protocol over $K$ arms with finite outcome space
$\Omega$, and let $\nu, \nu'$ be two environments such that each $\nu'_a$ is strictly positive on
$\Omega$. Denote by $\mathbb{E}_\nu^\pi[N_a]$ the expected number of samples drawn from arm $a$
under $\nu$, and by $\mathbb{E}_\nu^\pi[\mathrm{dec}] \in [0, 1]$ the expected terminal decision
probability. Then:

1. The full trajectory KL divergence decomposes exactly as
   $$\mathrm{KL}(\mathbb{P}_\nu^\pi \| \mathbb{P}_{\nu'}^\pi)
     \;=\; \sum_{a=1}^K \mathbb{E}_\nu^\pi[N_a]\,\mathrm{KL}(\nu_a \| \nu'_a).$$
2. Whenever $0 < \mathbb{E}_{\nu'}^\pi[\mathrm{dec}] < 1$,
   $$\mathrm{kl}\!\left(\mathbb{E}_\nu^\pi[\mathrm{dec}] \,\|\, \mathbb{E}_{\nu'}^\pi[\mathrm{dec}]\right)
     \;\le\; \sum_{a=1}^K \mathbb{E}_\nu^\pi[N_a]\,\mathrm{KL}(\nu_a \| \nu'_a).$$

*Proof.* Both parts follow by structural induction on the decision tree $\pi$. At a stopping leaf,
both sides are $0$. At an internal node sampling arm $a$ with continuation $\omega \mapsto
\pi_\omega$:
1. Splitting the trajectory KL into the immediate observation $\mathrm{KL}(\nu_a \| \nu'_a)$ plus
   $\sum_\omega \nu_a(\omega)\,\mathrm{KL}(\mathbb{P}_\nu^{\pi_\omega} \|
   \mathbb{P}_{\nu'}^{\pi_\omega})$ and applying the induction hypothesis yields the exact
   sum over arms.
2. Let $u_\omega = \mathbb{E}_\nu^{\pi_\omega}[\mathrm{dec}]$ and $v_\omega =
   \mathbb{E}_{\nu'}^{\pi_\omega}[\mathrm{dec}]$. Applying the log-sum inequality separately to
   $(\nu_a(\omega) u_\omega, \nu'_a(\omega) v_\omega)$ and $(\nu_a(\omega)(1 - u_\omega),
   \nu'_a(\omega)(1 - v_\omega))$ gives
   $$\mathrm{kl}\!\left(\sum_\omega \nu_a(\omega) u_\omega \,\Big\|\, \sum_\omega \nu'_a(\omega) v_\omega\right)
     \;\le\; \mathrm{KL}(\nu_a \| \nu'_a) + \sum_\omega \nu_a(\omega)\,\mathrm{kl}(u_\omega \| v_\omega).$$
   Boundary branches with $v_\omega \in \{0, 1\}$ force $u_\omega = v_\omega$ (by positivity of
   $\nu'$), making $\mathrm{kl}(u_\omega \| v_\omega) = 0 \le \mathrm{KL}(\mathbb{P}_\nu^{\pi_\omega}
   \| \mathbb{P}_{\nu'}^{\pi_\omega})$, while interior branches invoke the induction hypothesis.
   $\square$

## 3. Instance-dependent adaptive lower bound

**Theorem 2 (Adaptive single-arm screening lower bound).** Let $0 < \delta < \tfrac{1}{2}$ and
suppose a valid adaptive protocol $\pi$ satisfies $\mathbb{E}_\nu^\pi[\mathrm{dec}] \le \delta$
under $\nu$ and $1 - \delta \le \mathbb{E}_{\nu'}^\pi[\mathrm{dec}] < 1$ under an alternative
$\nu'$ that differs from $\nu$ only on arm $i$. Then

$$\mathbb{E}_\nu^\pi[N_i]\,\mathrm{KL}(\nu_i \| \nu'_i) \;\ge\; \mathrm{symKL}(\delta).$$

*Proof.* By monotonicity of $a \mapsto \mathrm{kl}(a \| b)$ on $[0, b]$ and $b \mapsto
\mathrm{kl}(a \| b)$ on $[a, 1]$, we have $\mathrm{kl}(a \| b) \ge \mathrm{kl}(\delta \|
1 - \delta) = \mathrm{symKL}(\delta)$ whenever $0 \le a \le \delta < \tfrac{1}{2}$ and
$1 - \delta \le b < 1$. Because $\nu'_a = \nu_a$ for $a \neq i$, every term $a \neq i$ in
Theorem 1.2 vanishes. $\square$

For a Gaussian channel $\mathcal{N}(\mu_i, \sigma^2)$ with margin $|\mu_i - \tau| = \Delta / 2$,
shifting arm $i$ across the threshold $\tau$ to $\tau \mp \eta$ ($\eta \downarrow 0$) has KL
divergence $(\Delta/2 + \eta)^2 / (2\sigma^2) \to \Delta^2 / (8\sigma^2)$, giving the
unconditional adaptive lower bound

$$\mathbb{E}_\mu^\pi[N_i] \;\ge\; \frac{8\sigma^2}{\Delta^2}\,\mathrm{symKL}(\delta),
\qquad
\sum_{i=1}^N \mathbb{E}_\mu^\pi[N_i] \;\ge\; \frac{8 N \sigma^2}{\Delta^2}\,\mathrm{symKL}(\delta),$$

with **no independence assumption** across arms.

## 4. Exact simultaneous-FWER lower bound for product-separable protocols

An overall family-wise error guarantee $\mathbb{P}(\bigcup_{i=1}^N E_i) \le \delta$ does *not* in
general imply $\sum_{i=1}^N \mathbb{P}(E_i) \le \delta$ when arm errors are correlated. However,
for any **product-separable** protocol (independent per-arm tests with error probabilities
$\varepsilon_i \in (0, \tfrac{1}{2}]$), simultaneous correctness $1 - \delta \le
\prod_{i=1}^N (1 - \varepsilon_i)$ enforces a sharp $\ln(N/\delta)$ cost.

**Theorem 3 (Convexity of $\mathrm{symKL}$ and product-separable FWER lower bound).**

1. On $(0, \tfrac{1}{2}]$, $\mathrm{symKL}$ is strictly decreasing and strictly convex, with
   $$\mathrm{symKL}''(\varepsilon) \;=\; \frac{1}{\varepsilon^2 (1 - \varepsilon)^2} \;>\; 0.$$
2. Let $N \ge 1$, $0 < \delta < \tfrac{1}{2}$, $d > 0$, and let $\varepsilon_1, \dots, \varepsilon_N
   \in (0, \tfrac{1}{2}]$ satisfy $1 - \delta \le \prod_{i=1}^N (1 - \varepsilon_i)$. If each arm
   spends $m_i \ge \mathrm{symKL}(\varepsilon_i) / d$ measurements, then
   $$\sum_{i=1}^N m_i \;\ge\; \frac{N}{d}\,\mathrm{symKL}\!\left(\varepsilon^\ast(N, \delta)\right),
     \qquad \varepsilon^\ast(N, \delta) \;:=\; 1 - (1 - \delta)^{1/N}.$$

*Proof.*
1. Direct differentiation gives $\mathrm{symKL}'(\varepsilon) = -2\ln\frac{1-\varepsilon}{\varepsilon}
   - \frac{1 - 2\varepsilon}{\varepsilon(1-\varepsilon)} \le 0$ on $(0, \tfrac{1}{2}]$ and
   $\mathrm{symKL}''(\varepsilon) = \frac{4\varepsilon(1-\varepsilon) + (1 - 2\varepsilon)^2}{\varepsilon^2(1-\varepsilon)^2}
   = \frac{1}{\varepsilon^2(1-\varepsilon)^2} > 0$.
2. Let $\bar{\varepsilon} = \frac{1}{N}\sum_{i=1}^N \varepsilon_i$. By $\ln u \le u - 1$ applied to
   $u = (1 - \varepsilon_i)/(1 - \bar{\varepsilon})$, we have $\sum_{i=1}^N \ln(1 - \varepsilon_i)
   \le N \ln(1 - \bar{\varepsilon})$. Combined with $\ln(1 - \delta) \le \sum_{i=1}^N \ln(1 - \varepsilon_i)$,
   this yields $(1 - \delta)^{1/N} \le 1 - \bar{\varepsilon}$, i.e., $\bar{\varepsilon} \le
   \varepsilon^\ast(N, \delta)$. Applying Jensen's inequality to convex $\mathrm{symKL}$ and then
   antitone monotonicity gives
   $$\sum_{i=1}^N m_i \;\ge\; \frac{1}{d}\sum_{i=1}^N \mathrm{symKL}(\varepsilon_i)
     \;\ge\; \frac{N}{d}\,\mathrm{symKL}(\bar{\varepsilon})
     \;\ge\; \frac{N}{d}\,\mathrm{symKL}(\varepsilon^\ast(N, \delta)). \qquad\square$$

*Scope note on correlated adaptive protocols.* Establishing the exact leading $\ln N$ constant
for arbitrary *correlated* adaptive stopping rules on homogeneous instances involves entropic
complexity arguments (Chen, Li, and Qiao, 2017; Locatelli, Gutzeit, and Carpentier, 2016) and is
not claimed by Theorem 3, which explicitly assumes product-separability. Theorem 2 holds without
any independence assumption.

## 5. Matching sufficient allocation and asymptotic constant-1 tightness

**Theorem 4 (Matching one-sided sub-Gaussian sufficient bound and tightness).**

1. Suppose each of $N \ge 1$ candidates has margin $|\mu_i - \tau| \ge \Delta / 2$ and one-sided
   sub-Gaussian tail error at sample size $n$ bounded by $\exp(-n \Delta^2 / (8\sigma^2))$
   (which holds for Gaussian $\mathcal{N}(\mu_i, \sigma^2)$ means thresholded at $\tau$, since
   each candidate has only one wrong side). Then allocating
   $$n \;\ge\; \frac{8\sigma^2}{\Delta^2}\ln\!\left(\frac{N}{\delta}\right)
     \qquad\text{(total } M = N n \ge \frac{8 N \sigma^2}{\Delta^2}\ln\!\left(\frac{N}{\delta}\right)\text{)}$$
   draws per candidate guarantees simultaneous family-wise error $\sum_{i=1}^N \mathbb{P}(E_i) \le \delta$.
2. For every $N \ge 1$ and $0 < \delta < \tfrac{1}{2}$,
   $$\frac{\delta}{N} \;\le\; \varepsilon^\ast(N, \delta) \;\le\; \frac{-\ln(1 - \delta)}{N},
     \qquad\text{and}\qquad
     \mathrm{symKL}\!\left(\varepsilon^\ast(N, \delta)\right) \;<\; \ln\!\left(\frac{N}{\delta}\right).$$

*Proof.*
1. At $n \ge (8\sigma^2/\Delta^2)\ln(N/\delta)$, $\exp(-n\Delta^2/(8\sigma^2)) \le \delta/N$;
   summing over $N$ arms gives $\le \delta$.
2. Bernoulli's inequality $(1 - \delta/N)^N \ge 1 - \delta$ gives $\varepsilon^\ast \ge \delta/N$,
   while $\ln((1 - \delta)^{1/N}) \le (1 - \delta)^{1/N} - 1$ gives $\varepsilon^\ast \le
   -\ln(1 - \delta)/N$. Hence $(1 - \varepsilon^\ast)/\varepsilon^\ast < N/\delta$ and
   $1 - 2\varepsilon^\ast < 1$, giving $\mathrm{symKL}(\varepsilon^\ast) < \ln(N/\delta)$. $\square$

Under the boundary-shift KL $d = \Delta^2/(8\sigma^2)$, the ratio of the sufficient equal-allocation
cost to the product-separable lower bound is $\ln(N/\delta) / \mathrm{symKL}(\varepsilon^\ast(N,
\delta)) \to 1$ as $\delta \to 0^+$ or $N \to \infty$ — closing the $\Theta(\log(N/\delta))$ gap
of Pinsker-based bounds to exact leading constant $1$.

## 6. Worked values (normalized at $\sigma / \Delta = 1$)

For unit noise-to-gap ratio $\sigma / \Delta = 1$ (multiply by $(\sigma/\Delta)^2$ for arbitrary
$\sigma, \Delta$):

| Cohort $N$ | $\delta$ | Adaptive per-arm lower (Thm 2) | Product-FWER per-arm lower (Thm 3) | Equal-allocation sufficient (Thm 4) | Ratio (Thm 4 / Thm 3) |
|---:|---:|---:|---:|---:|---:|
| $10$ | $0.05$ | $21.20$ | $41.73$ | $42.39$ | $1.0157$ |
| $50$ | $0.05$ | $21.20$ | $54.94$ | $55.26$ | $1.0058$ |
| $100$ | $0.01$ | $36.03$ | $73.63$ | $73.68$ | $1.0008$ |
| $1000$ | $0.01$ | $36.03$ | $92.06$ | $92.10$ | $1.0005$ |

## 7. Verification and formalization

- **Lean 4 / Mathlib formalization:** All four theorems are proved in
  [`formal/Formal/Stats/ThresholdScreening.lean`](../../formal/Formal/Stats/ThresholdScreening.lean),
  mapped in [FORMALIZATION.md](FORMALIZATION.md), and axiom-audited in
  [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
- **Python verification:** [`solved/classification_cost.py`](../../solved/classification_cost.py)
  and [`tests/test_cohort_classification_cost.py`](../../tests/test_cohort_classification_cost.py)
  verify concrete adaptive decision trees against Theorem 1, strict convexity of $\mathrm{symKL}$,
  product-separable FWER bounds across random error allocations, the worked table, and asymptotic
  convergence of the upper/lower ratio to $1$.

## References

- Chen, L., Li, J., and Qiao, M., "Nearly instance optimal sample complexity bounds for top-$k$
  arm selection", *AISTATS* (2017), [arxiv](https://arxiv.org/abs/1702.03605).
- Kaufmann, E., Cappé, O., and Garivier, A., "On the complexity of best-arm identification in
  multi-armed bandit models", *J. Mach. Learn. Res.* 17 (2016), 1–42,
  [jmlr](https://jmlr.org/papers/v17/kaufman16a.html).
- Locatelli, A., Gutzeit, M., and Carpentier, A., "An optimal algorithm for the thresholding
  bandit problem", *ICML* (2016), [arxiv](https://arxiv.org/abs/1605.08671).
- Tsybakov, A. B., *Introduction to Nonparametric Estimation*, Springer, 2009,
  [doi](https://doi.org/10.1007/978-0-387-79052-7).
