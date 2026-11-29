# A sharp ceiling on ranking performance from distributional overlap

**Status: research proof draft; independent mathematical review pending.**

Given two distributions $P$ and $Q$ on a feature space, how well can any scoring function
separate them? Total variation is the natural measure of overlap, and the sharp answer is
$\tfrac12+\delta-\tfrac{\delta^2}{2}$ for $\delta=\operatorname{TV}(P,Q)$, not the frequently
quoted $\tfrac{1+\delta}{2}$. The latter is the Bayes *accuracy* ceiling, not the AUC ceiling;
a counterexample is recorded below. This note states and proves the correct bound, shows it is
attained, and identifies the construction that attains it.

## Setting

Let $P,Q$ be probability measures on a common space, $\delta=\operatorname{TV}(P,Q)
=\sup_A\lvert P(A)-Q(A)\rvert$. For a scoring function $f$ let
$X\sim P$, $Y\sim Q$, and define

$$\operatorname{AUC}(f)=P\big(f(X)>f(Y)\big)+\tfrac12 P\big(f(X)=f(Y)\big),$$

which equals the area under the receiver-operating-characteristic curve of $f$ when ties are
resolved by the $\tfrac12$ convention.

For $t\in\mathbb R$ put $\mathrm{FPR}(t)=Q(f>t)$ and $\mathrm{TPR}(t)=P(f>t)$.

## The ceiling

**Theorem.** For every scoring function $f$,

$$\operatorname{AUC}(f)\;\le\;\tfrac12+\delta-\tfrac{\delta^2}{2}.$$

*Proof.* For every $t$ the set $\{f>t\}$ is measurable, so by the definition of total variation

$$\mathrm{TPR}(t)-\mathrm{FPR}(t)=P(f>t)-Q(f>t)\le\delta .$$

Also $\mathrm{TPR}(t)\le 1$. The ROC curve therefore lies below the graph of
$g(x)=\min(1,x+\delta)$ on $[0,1]$, and the area under it is at most

$$\int_0^{1-\delta}(x+\delta)\,dx+\int_{1-\delta}^{1}1\,dx
=\Big[\tfrac{x^2}{2}+\delta x\Big]_0^{1-\delta}+\delta
=\tfrac12+\delta-\tfrac{\delta^2}{2}.\qquad\square$$

## Sharpness

**Proposition.** The bound is attained for every $\delta\in[0,1]$.

*Construction.* Choose three distinct points $u,a,b$ and set

$$P=(1-\delta)\,\mathbf{1}_u+\delta\,\mathbf{1}_a,\qquad
Q=(1-\delta)\,\mathbf{1}_u+\delta\,\mathbf{1}_b,$$

with $f(b)<f(u)<f(a)$. Then $\operatorname{TV}(P,Q)=\delta$. Evaluating the three
contributions,

$$\operatorname{AUC}=\underbrace{\delta}_{a\text{ vs }u}+\underbrace{\delta(1-\delta)}_{a\text{ vs }b}
+\underbrace{\tfrac12(1-\delta)^2}_{u\text{ vs }u}
=\tfrac12+\delta-\tfrac{\delta^2}{2}.$$

At $\delta=0$ and $\delta=1$ the formula returns $\tfrac12$ and $1$, as it must.

## The naive form fails

A common statement is $\operatorname{AUC}\le\tfrac{1+\delta}{2}$. It is the accuracy ceiling
$\max_\psi P(\psi(X)=\text{label})=\tfrac{1+\delta}{2}$ misapplied to ranking, and it is false:
the construction above at $\delta=\tfrac12$ yields
$\operatorname{AUC}=\tfrac{7}{8}=0.875$, which exceeds $\tfrac{1+\delta}{2}=\tfrac34$.

## Consequence for overlapping classes

If two populations have total variation $\delta\le 0.1$, the theorem bounds every ranker by
$\operatorname{AUC}\le 0.595$. A measured overlap of that size therefore cannot be overcome by
a better score function; it must be reduced by changing the features or the populations, not
the ranking method.

## Verification

Floating-point checks confirm the ceiling formula, the strict failure of the naive form at
$\delta=\tfrac12$, monotonicity in $\delta$, and agreement between the closed-form
achievability value and the empirical AUC of the construction under sampling.
See [implementation](../../solved/separability.py) and
[tests](../../tests/test_separability_ceiling.py).

## References

- Cover, T. M. and Thomas, J. A., *Elements of Information Theory*, 2nd ed., Wiley 2006,
  for total variation and the Bayes accuracy identity $\max_\psi P(\text{correct})=\tfrac{1+\operatorname{TV}}{2}$.
- Youden, W. J., "Index for rating diagnostic tests", *Cancer* 3 (1950) 32-35,
  for the index bounded by total variation.
