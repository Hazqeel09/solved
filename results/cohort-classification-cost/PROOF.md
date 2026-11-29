# Measurement cost of classifying a cohort against a threshold

**Status: research proof draft; independent mathematical review pending.**

How many measurements are needed to decide, for each member of a cohort of $N$ candidates
measured with noise, whether its true value exceeds a fixed threshold? This note records a
two-point lower bound and a matching sufficient bound, and notes that the two differ only by a
logarithmic factor. The practical content is that cost is **linear in the cohort size** when
every candidate must be classified, which is the regime of a screening gate that reports a
verdict per design.

## Setting

Let $\mu_1,\dots,\mu_N$ be fixed but unknown values, with $N\ge1$, and let measurements satisfy

$$X_{ij}=\mu_i+\varepsilon_{ij},\qquad \varepsilon_{ij}\sim\mathcal N(0,\sigma^2)\ \text{i.i.d.}$$

A design is **near-threshold** if $\mu_i\in[\tau-\Delta,\tau]$ or $\mu_i\in[\tau,\tau+\Delta]$;
write $\Delta>0$ for the separation between the two hypotheses that must be distinguished. A
protocol classifies every design as above or below $\tau$; it succeeds with confidence
$1-\delta$ if all $N$ verdicts are simultaneously correct with probability at least $1-\delta$.

## Necessary cost

**Theorem 1.** Every protocol that classifies all $N$ near-threshold designs at confidence
$1-\delta$ spends at least

$$M\;\ge\;\frac{4N\sigma^2}{\Delta^2}\Big(1-\frac{2\delta}{N}\Big)^{2}$$

measurements in total.

*Proof.* Consider one design and let $n_i$ be the number of measurements spent on it. With
$n_i$ observations the two hypotheses $\mathcal N(0,\sigma^2/n_i)$ and
$\mathcal N(\Delta,\sigma^2/n_i)$ are separated by Kullback-Leibler divergence
$K=n_i\Delta^2/(2\sigma^2)$. By the two-point method with Pinsker's inequality, a test whose
two error probabilities sum to at most $2\delta_i$ requires $K\ge2(1-2\delta_i)^2$, hence

$$n_i\;\ge\;\frac{4\sigma^2(1-2\delta_i)^2}{\Delta^2}.$$

A correct verdict on every design with overall error at most $\delta$ forces
$\sum_i\delta_i\le\delta$; since the right-hand side decreases in $\delta_i$, the minimum of
$\sum_i n_i$ subject to $\sum_i\delta_i\le\delta$ is attained at $\delta_i=\delta/N$, giving
$M=\sum_i n_i\ge 4N\sigma^2(1-2\delta/N)^2/\Delta^2$. $\square$

## Sufficient cost

**Theorem 2.** Allocating $n$ measurements to each design and deciding by the midpoint rule
(declare above if the sample mean exceeds $\tau-\Delta/2$) classifies the cohort at confidence
$1-\delta$ provided

$$n\;\ge\;\frac{8\sigma^2}{\Delta^2}\ln\frac{2N}{\delta},\qquad
\text{so}\qquad M=Nn\le\frac{8N\sigma^2}{\Delta^2}\ln\frac{2N}{\delta}.$$

*Proof.* For a near-threshold design the midpoint lies at distance at least $\Delta/2$ from
$\mu_i$. Hoeffding's inequality for a mean of $n$ sub-Gaussian observations with parameter
$\sigma^2/n$, together with a union bound over the two tails and over $N$ designs, bounds the
total error by $2N\exp(-n\Delta^2/(8\sigma^2))$; requiring this at most $\delta$ yields the
stated $n$. $\square$

## Relation between the bounds

The two bounds differ by the factor

$$\frac{\text{sufficient}}{\text{necessary}}\;=\;
\frac{2\ln(2N/\delta)}{\big(1-2\delta/N\big)^{2}},$$

which is $\Theta(\log(N/\delta))$. Hence the measurement cost of exhaustive classification is
$\Theta(N\sigma^2/\Delta^2)$ up to a logarithmic factor in the confidence, and in particular it
is **linear in the cohort size**: doubling the number of designs doubles the measurement bill,
independent of how the designs were generated.

## Worked values

With $\sigma=0.063$, $\Delta=0.026$ and $N=36$, $\delta=0.05$:

| Quantity | Value |
|---|---|
| necessary total | 841 |
| sufficient total | 12297 |
| per-design necessary | 23 |
| per-design sufficient | 342 |

A protocol that spends fewer than 23 measurements per design cannot classify this cohort at
the stated confidence, whatever the scoring function.

## Verification

Floating-point checks confirm both formulas, their monotonicity in each argument, the ratio
identity, and the strict ordering necessary $\le$ sufficient across a grid of parameters.
See [implementation](../../solved/classification_cost.py) and
[tests](../../tests/test_cohort_classification_cost.py).

## References

- Tsybakov, A. B., *Introduction to Nonparametric Estimation*, Springer 2009,
  [doi](https://doi.org/10.1007/978-0-387-79052-7), for the two-point method and Pinsker's
  inequality.
- Hoeffding, W., "Probability inequalities for sums of bounded random variables",
  *J. Amer. Statist. Assoc.* 58 (1963) 13-30,
  [doi](https://doi.org/10.1080/01621459.1963.10500830).
