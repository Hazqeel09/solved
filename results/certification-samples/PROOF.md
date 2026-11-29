# Exact sample requirements for certifying a bounded violation rate

**Status: research proof draft; independent mathematical review pending.** The statements
below are elementary; the contribution is the exact constants and the separation between
bounding a rate and detecting it.

The rule of three is folklore in applied statistics: if no violations are observed in $n$
independent trials, the violation rate is at most about $3/n$ at 95% confidence. This note
records the exact statement, shows it is minimal among tests that certify on zero observed
violations, and proves that such a test has essentially no power to *detect* a doubled rate.
The last point is the practically important one: an experiment sized to bound a rate is not
sized to find a change in it.

## The exact bound

**Theorem 1.** Let $X_1,\dots,X_n$ be independent Bernoulli$(p)$ trials, $0<\alpha<1$ and
$0<\delta<1$. If $\sum_i X_i = 0$ is observed, then $p\le\alpha$ holds with confidence
$1-\delta$ exactly when

$$(1-\alpha)^n \le \delta, \qquad\text{that is}\qquad n \;\ge\; \frac{\ln\delta}{\ln(1-\alpha)}.$$

The least admissible integer is

$$n^\ast(\alpha,\delta) \;=\; \left\lceil \frac{\ln\delta}{\ln(1-\alpha)} \right\rceil .$$

*Proof.* The probability of no violation is $(1-p)^n$, which is non-increasing in $p$, so
$\sup_{p\ge\alpha}(1-p)^n = (1-\alpha)^n$. Requiring this at most $\delta$ and taking
logarithms gives $n\ln(1-\alpha)\le\ln\delta$. Since $\ln(1-\alpha)<0$, dividing reverses the
inequality and yields the claim. $\square$

## Minimality on the zero-violation class

**Proposition 2.** For $n<n^\ast(\alpha,\delta)$ and $p=\alpha$, the probability of observing
no violation is $(1-\alpha)^n>\delta$. Hence no rule that certifies on zero observed
violations can certify at level $\delta$ with fewer than $n^\ast$ trials.

This is minimality within that class only. It is not a lower bound for arbitrary tests,
because a test that ignores the data certifies with no trials at all.

## A lower bound for detection

To make a meaningful lower bound one must demand power as well as validity.

Say a test is $(\alpha,\delta)$-**detecting** if its probability of rejecting is at most
$\delta$ under $p=\alpha$ and at least $1-\delta$ under $p=2\alpha$.

**Theorem 3.** Every $(\alpha,\delta)$-detecting test satisfies

$$n \;\ge\; \frac{2\,(1-2\delta)^2}{\mathrm{KL}\big(\mathrm{Bern}(\alpha)\,\|\,\mathrm{Bern}(2\alpha)\big)},
\qquad
\mathrm{KL}(a\|b)=a\ln\frac{a}{b}+(1-a)\ln\frac{1-a}{1-b}.$$

*Proof.* Le Cam's two-point method with Pinsker's inequality. Let $P_\alpha$ and $P_{2\alpha}$
be the $n$-fold product laws and $K=\mathrm{KL}(P_\alpha\|P_{2\alpha})=n\,\mathrm{KL}(\alpha\|2\alpha)$.
For any (possibly randomized) test the sum of its two error probabilities is at least
$1-\operatorname{TV}(P_\alpha,P_{2\alpha}) \ge 1-\sqrt{K/2}$. The sum is at most $2\delta$ by
hypothesis, so $\sqrt{K/2}\ge 1-2\delta$, that is $K\ge 2(1-2\delta)^2$. $\square$

## Bounding is not detecting

**Corollary 4.** Let $n=n^\ast(\alpha,\delta)$. The zero-violation test has power
$(1-2\alpha)^{n}$ at $p=2\alpha$, and

$$\frac{\ln(1-2\alpha)}{\ln(1-\alpha)} \;>\; 2 \quad (0<\alpha<\tfrac12),
\qquad\text{so}\qquad (1-2\alpha)^{n} \;<\; \delta^{2}.$$

*Proof.* Write $1-2\alpha=(1-\alpha)^{r}$ with $r=\ln(1-2\alpha)/\ln(1-\alpha)$. The inequality
$r>2$ is equivalent, after multiplying by the negative quantity $\ln(1-\alpha)$, to
$1-2\alpha<(1-\alpha)^2$, which holds because the difference equals $\alpha^2>0$. Therefore the
power equals $\delta^{r}<\delta^{2}$. $\square$

The corollary is quantitative: a trial sized to bound a rate at confidence $1-\delta$ retains
power strictly below $\delta^{2}$ against a doubling. At $\delta=0.05$ that is under $0.25\%$.

## Worked values

| $\alpha$ | $\delta$ | $n^\ast$ (bound) | detection lower bound (Theorem 3) | power at $2\alpha$ |
|---|---|---|---|---|
| 0.05 | 0.05 | 59 | 97 | $0.0020$ |
| 0.01 | 0.05 | 299 | 520 | $0.0024$ |
| 0.05 | 0.01 | 90 | 115 | $0.00008$ |

Each power entry is below $\delta^2$, as Corollary 4 requires. For $\alpha=0.05$ the familiar
"about 60 controls" is exactly right for *bounding* a rate and short by roughly a factor of
$1.6$ for *detecting* a doubling, with power near zero regardless.

## Verification

Exact integer arithmetic checks the boundary $(1-\alpha)^{n^\ast}\le\delta<(1-\alpha)^{n^\ast-1}$
on a grid of $\alpha$ and $\delta$; floating-point checks confirm Theorem 3 and Corollary 4,
including the strict inequality $r>2$; a binomial power computation reproduces the table.
See [implementation](../../solved/certification.py) and
[tests](../../tests/test_certification_samples.py).

## References

- Hanley, J. A. and Lippman-Hand, A., "If nothing goes wrong, is everything all right?",
  *JAMA* 249 (1983) 1743-1745, [doi](https://doi.org/10.1001/jama.1983.03330370053031).
- Tsybakov, A. B., *Introduction to Nonparametric Estimation*, Springer 2009,
  [doi](https://doi.org/10.1007/978-0-387-79052-7), for the two-point method and Pinsker's
  inequality.
