# Exact sample requirements for certifying a bounded violation rate

**Status: research proof draft with complete Lean 4 / Mathlib formalization; independent
mathematical review pending.** The underlying statistics are classical; the contribution here is a
self-contained, machine-checked development with exact constants (including both Pinsker and sharp
Bretagnolle–Huber detection lower bounds) and a quantitative separation between *bounding* a
violation rate and *detecting* a change in it.

The rule of three is folklore in applied statistics (Hanley and Lippman-Hand, 1983): if zero
violations occur in $n$ independent trials, the violation rate is at most roughly $3/n$ at $95\%$
confidence. We record the exact finite-sample threshold, prove its minimality within the
zero-violation class, prove information-theoretic sample-size lower bounds for arbitrary
(possibly randomized) two-point Bernoulli detectors via Pinsker's inequality and the sharp
Bretagnolle–Huber inequality, and quantify why a sample sized to certify $p \le \alpha$ neither
separates $\alpha$ from $2\alpha$ nor reliably certifies a genuinely compliant halved rate
$p = \alpha/2$.

## 1. Exact threshold and minimality on the zero-violation class

**Theorem 1.** Let $X_1,\dots,X_n \stackrel{\text{i.i.d.}}{\sim} \mathrm{Bernoulli}(p)$, with
$0 < \alpha < 1$ and $0 < \delta < 1$. The zero-violation rule (certify $p \le \alpha$ when
$\sum_{i=1}^n X_i = 0$) has worst-case false-certification probability $\sup_{p \ge \alpha}
\mathbb{P}_p(\sum_{i=1}^n X_i = 0) = (1 - \alpha)^n$, and

$$(1 - \alpha)^n \;\le\; \delta \quad\Longleftrightarrow\quad n \;\ge\; \frac{\ln \delta}{\ln(1 - \alpha)}.$$

Consequently, the least admissible integer sample size is

$$n^\ast(\alpha, \delta) \;=\; \left\lceil \frac{\ln \delta}{\ln(1 - \alpha)} \right\rceil.$$

*Proof.* Since $1 - \alpha \in (0, 1)$ we have $\ln(1 - \alpha) < 0$. Taking natural logarithms of
the positive quantities $(1-\alpha)^n$ and $\delta$ yields $n \ln(1 - \alpha) \le \ln \delta$, and
dividing by the negative number $\ln(1 - \alpha)$ reverses the inequality. $\square$

**Proposition 2 (Minimality on the zero-violation class).** For every integer $m < n^\ast(\alpha,
\delta)$, $(1 - \alpha)^m > \delta$. Thus no procedure that certifies upon observing zero
violations can achieve confidence $1 - \delta$ with fewer than $n^\ast(\alpha, \delta)$ trials.

*Proof.* Immediate from the definition of the ceiling and Theorem 1. $\square$

Minimality is restricted to the zero-violation class: a degenerate rule that never certifies has
zero false-certification error with $n = 0$ trials. Any unconditional sample-size lower bound must
require discrimination between two distinct rates.

## 2. Information-theoretic lower bounds for detection

Fix $p_1, p_2 \in (0, 1)$ and $\delta \in (0, \tfrac{1}{2})$. Say a (possibly randomized) test
$\varphi : \{0, 1\}^n \to [0, 1]$ is **$(p_1, p_2, \delta)$-detecting** if the sum of its Type I
and Type II error probabilities satisfies

$$\mathbb{E}_{P_{p_1}^{\otimes n}}[1 - \varphi] + \mathbb{E}_{P_{p_2}^{\otimes n}}[\varphi] \;\le\; 2\delta.$$

Let $\mathrm{kl}(a \| b) = a \ln\frac{a}{b} + (1 - a)\ln\frac{1 - a}{1 - b}$ denote the binary
Kullback–Leibler divergence.

**Theorem 3 (Pinsker and sharp Bretagnolle–Huber lower bounds).** Every $(p_1, p_2,
\delta)$-detecting test on $n$ i.i.d. Bernoulli trials satisfies both

$$n\,\mathrm{kl}(p_1 \| p_2) \;\ge\; 2(1 - 2\delta)^2 \qquad\text{(Pinsker)}$$

and

$$n\,\mathrm{kl}(p_1 \| p_2) \;\ge\; \ln\!\left(\frac{1}{4\delta(1 - \delta)}\right) \qquad\text{(Bretagnolle–Huber)}.$$

*Proof.* Let $P = P_{p_1}^{\otimes n}$ and $Q = P_{p_2}^{\otimes n}$ on $\{0, 1\}^n$. By Le Cam's
two-point inequality,

$$1 - \mathrm{TV}(P, Q) \;\le\; \mathbb{E}_P[1 - \varphi] + \mathbb{E}_Q[\varphi] \;\le\; 2\delta,$$

so $\mathrm{TV}(P, Q) \ge 1 - 2\delta \ge 0$. Tensorization of KL divergence gives
$\mathrm{KL}(P \| Q) = n\,\mathrm{kl}(p_1 \| p_2)$.

1. *Pinsker bound.* By the data processing inequality for binary events and binary Pinsker's
   inequality, $2\,\mathrm{TV}(P, Q)^2 \le \mathrm{KL}(P \| Q)$, yielding
   $2(1 - 2\delta)^2 \le n\,\mathrm{kl}(p_1 \| p_2)$.
2. *Bretagnolle–Huber bound.* Let $S = \sum_x \sqrt{P(x) Q(x)}$ be the Bhattacharyya affinity.
   Applying Gibbs' inequality to $P$ and $R(x) = \sqrt{P(x)Q(x)} / S$ gives
   $0 \le \tfrac{1}{2}\mathrm{KL}(P \| Q) + \ln S$, hence $e^{-\mathrm{KL}(P \| Q)} \le S^2$.
   By Cauchy–Schwarz on $\sqrt{\min(P, Q)}$ and $\sqrt{\max(P, Q)}$,
   $$S^2 \;\le\; \left(\sum_x \min(P(x), Q(x))\right)\left(\sum_x \max(P(x), Q(x))\right)
     \;=\; (1 - \mathrm{TV}(P, Q))(1 + \mathrm{TV}(P, Q)) \;=\; 1 - \mathrm{TV}(P, Q)^2.$$
   Using $\mathrm{TV}(P, Q) \ge 1 - 2\delta$ gives
   $e^{-n\,\mathrm{kl}(p_1 \| p_2)} \le 1 - (1 - 2\delta)^2 = 4\delta(1 - \delta)$, and taking
   logarithms yields $n\,\mathrm{kl}(p_1 \| p_2) \ge \ln\bigl(1/(4\delta(1 - \delta))\bigr)$.
   $\square$

The Bretagnolle–Huber bound is strictly sharper than Pinsker in the small-$\delta$ certification
regime (as $\delta \to 0$, $\ln(1/(4\delta(1-\delta))) \sim \ln(1/\delta)$ grows unboundedly,
whereas $2(1 - 2\delta)^2 \to 2$).

## 3. Bounding is not detecting

**Theorem 4 (Separation between rate-bounding and rate-detection).** Let $0 < \alpha < \tfrac{1}{2}$,
$0 < \delta < 1$, and $n = n^\ast(\alpha, \delta)$.

1. *Doubled rate ($p = 2\alpha$).* We have $\dfrac{\ln(1 - 2\alpha)}{\ln(1 - \alpha)} > 2$, and
   the probability of observing zero violations at $p = 2\alpha$ satisfies
   $$(1 - 2\alpha)^n \;<\; \delta^2, \qquad\text{hence}\qquad \left|(1 - \alpha)^n - (1 - 2\alpha)^n\right| \;<\; \delta.$$
   Thus the zero-violation indicator cannot separate $p = \alpha$ from $p = 2\alpha$: both rates
   produce zero violations with probability at most $\delta$ (at $\delta = 0.05$, the two rates
   differ in zero-violation probability by under $5\%$).
2. *Halved compliant rate ($p = \alpha/2$).* For every $0 < \alpha \le \tfrac{1}{2}$, the
   probability that the minimal zero-violation test succeeds in certifying a genuinely compliant
   rate $p = \alpha/2$ satisfies
   $$(1 - \alpha/2)^n \;\le\; \delta^{\ln(3/4)/\ln(1/2)} \;<\; \delta^{2/5}.$$

*Proof.*
1. Since $(1 - \alpha)^2 - (1 - 2\alpha) = \alpha^2 > 0$, we have $0 < 1 - 2\alpha < (1 - \alpha)^2$.
   Taking logarithms and dividing by $\ln(1 - \alpha) < 0$ gives $\ln(1 - 2\alpha)/\ln(1 - \alpha) > 2$.
   Raising $1 - 2\alpha < (1 - \alpha)^2$ to the positive integer power $n = n^\ast(\alpha, \delta) \ge 1$
   gives $(1 - 2\alpha)^n < ((1 - \alpha)^n)^2 \le \delta^2$. Since $0 < (1 - 2\alpha)^n \le
   (1 - \alpha)^n \le \delta$, their difference is strictly less than $\delta$.
2. Let $c = \ln(3/4) / \ln(1/2) \in (0, 1)$, so $(1/2)^c = 3/4$. The map $x \mapsto x^c$ is concave
   on $[0, \infty)$, so on $[1/2, 1]$ it lies above the chord joining $(1/2, 3/4)$ and $(1, 1)$:
   setting $x = 1 - \alpha = (2\alpha)\cdot\tfrac{1}{2} + (1 - 2\alpha)\cdot 1$ gives
   $1 - \alpha/2 \le (1 - \alpha)^c$. Raising both sides to the $n$-th power gives
   $(1 - \alpha/2)^n \le ((1 - \alpha)^n)^c \le \delta^c$. Finally, $(3/4)^5 = 243/1024 < 256/1024
   = (1/2)^2$ implies $c > 2/5$, hence $\delta^c < \delta^{2/5}$ for $\delta \in (0, 1)$. $\square$

Part 2 exposes the practical asymmetry: an experiment sized strictly to *bound* a failure rate at
$\alpha$ ($\delta = 0.05$) has under $30.2\%$ probability ($\delta^{2/5} \approx 0.3017$, and
$\approx 22.5\%$ for $\alpha = 0.05$) of certifying a design whose true violation rate is already
half the allowed threshold ($\alpha/2$).

## 4. Worked values

| $\alpha$ | $\delta$ | $n^\ast$ (bound) | Pinsker ($\alpha$ vs $2\alpha$) | Bretagnolle–Huber ($\alpha$ vs $2\alpha$) | $(1 - 2\alpha)^{n^\ast}$ | $(1 - \alpha/2)^{n^\ast}$ |
|---|---|---|---|---|---|---|
| $0.05$ | $0.05$ | $59$ | $97$ | $100$ | $0.00200$ | $0.2245$ |
| $0.01$ | $0.05$ | $299$ | $520$ | $533$ | $0.00238$ | $0.2234$ |
| $0.05$ | $0.01$ | $90$ | $115$ | $194$ | $0.00008$ | $0.1024$ |
| $0.01$ | $0.01$ | $459$ | $616$ | $1036$ | $0.00009$ | $0.1002$ |

Notice the Bretagnolle–Huber advantage at $\delta = 0.01$: Pinsker requires $115$ trials while
Bretagnolle–Huber proves at least $194$ trials are required for $\alpha = 0.05$ vs $2\alpha = 0.10$.

## 5. Verification and formalization

- **Lean 4 / Mathlib formalization:** Complete proofs of Theorems 1–4 and Proposition 2 live in
  [`formal/Formal/Stats/Divergence.lean`](../../formal/Formal/Stats/Divergence.lean) and
  [`formal/Formal/Stats/Certification.lean`](../../formal/Formal/Stats/Certification.lean),
  mapped line-by-line in [FORMALIZATION.md](FORMALIZATION.md) and audited for standard axioms in
  [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
- **Exact-arithmetic Python checks:** [`solved/certification.py`](../../solved/certification.py)
  and [`tests/test_certification_samples.py`](../../tests/test_certification_samples.py) verify
  exact rational power boundaries (including exact-equality cases such as $\alpha = 1/2, \delta = 1/8$),
  monotonicity, both detection lower bounds, and the doubled/halved-rate ceilings.

## References

- Bretagnolle, J. and Huber, C., "Estimation des densités: risque minimax", *Z. Wahrscheinlichkeitstheorie
  verw. Gebiete* 47 (1979), 119–137, [doi](https://doi.org/10.1007/BF00535278).
- Hanley, J. A. and Lippman-Hand, A., "If nothing goes wrong, is everything all right?",
  *JAMA* 249 (1983), 1743–1745, [doi](https://doi.org/10.1001/jama.1983.03330370053031).
- Tsybakov, A. B., *Introduction to Nonparametric Estimation*, Springer, 2009,
  [doi](https://doi.org/10.1007/978-0-387-79052-7) (Section 2.4, Lemmas 2.5–2.6).
