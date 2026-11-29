# Sharp ranking envelopes under total variation overlap

**Status: research proof draft with complete Lean 4 / Mathlib formalization; independent
mathematical review pending.** The two-sided ROC-AUC envelope is equivalent (via
$\mathrm{Gini} = 2\,\mathrm{AUC} - 1$ and $\mathrm{Pietra} = \mathrm{TV}$) to the classical
Pietra–Gini bounds of Pietra (1915), Gastwirth (1972), and Arnold (1987). The closed-form
two-sided **PR-AUC (AUPRC) envelope**, the **Top-$\chi$ Enrichment Factor ceiling**, and the
**population $\mathrm{BEDROC}(\alpha)$ ceiling** (with its $\alpha \to 0^+$ limit) extend this
extremal geometry to the prevalence-sensitive and early-enrichment metrics central to virtual
screening and imbalanced classification, with all theorems machine-checked in Lean 4.34.1 / Mathlib.

## 1. Setting and extremal ROC geometry

Let $P$ and $Q$ be class-conditional probability distributions on a measurable feature space
$\mathcal{X}$ with total variation distance $\delta = \mathrm{TV}(P, Q) = \sup_A |P(A) - Q(A)|
\in [0, 1]$, and let $\pi \in (0, 1)$ denote the positive-class prevalence.

For any scoring function $s : \mathcal{X} \to \mathbb{R}$ on a finite space, its tie-averaged
Mann–Whitney ROC-AUC is

$$\mathrm{AUC}(P, Q, s) \;=\; \sum_{x, y} P(x)\,Q(y)\,K(s(x), s(y)),
\qquad
K(a, b) = \begin{cases} 1 & a > b, \\ \tfrac12 & a = b, \\ 0 & a < b. \end{cases}$$

In the continuous ROC-curve parameterization, let $t : [0, 1] \to [0, 1]$ denote the false-positive
rate achieved at true-positive rate (recall) $r \in [0, 1]$. By definition of total variation,
every achievable curve satisfies $r - t(r) \le \delta$ and $t(r) \ge 0$, hence

$$t(r) \;\ge\; t_{\min}(r) \;:=\; \max(0, r - \delta) \qquad (r \in [0, 1]).$$

For an optimal (Neyman–Pearson / likelihood-ratio) scoring function, the curve $t$ is convex on
$[0, 1]$ with $t(0) = 0$, $t(1) \le 1$, and attains $\max_{r \in [0, 1]} (r - t(r)) = \delta$ at
some $r_0 \in [\delta, 1]$. Because $t_{\min}$ is pointwise minimal among all feasible curves, it
simultaneously maximizes every monotone functional of the ROC curve: ROC-AUC, PR-AUC, Top-$\chi$
Enrichment Factor, and population $\mathrm{BEDROC}(\alpha)$.

## 2. Two-sided sharp ROC-AUC envelope

**Theorem 1 (Discrete Mann–Whitney ROC-AUC ceiling and attainment).** For any finite probability
distributions $P, Q$ with $\delta = \mathrm{TV}(P, Q)$ and every scoring function $s$,

$$\mathrm{AUC}(P, Q, s) \;\le\; \frac{1}{2} + \delta - \frac{\delta^2}{2} \;=\; 1 - \frac{(1 - \delta)^2}{2}.$$

Equality is attained for every $\delta \in [0, 1]$ by the three-point distributions
$P = (0, 1 - \delta, \delta)$ and $Q = (\delta, 1 - \delta, 0)$ with score $s = (0, 1, 2)$.

*Proof.* Set $m(x) = \min(P(x), Q(x))$, $a(x) = P(x) - m(x) \ge 0$, and $b(x) = Q(x) - m(x) \ge 0$.
Then $\sum m = 1 - \delta$ and $\sum a = \sum b = \delta$. Expanding $P(x) Q(y) =
(m(x) + a(x))(m(y) + b(y))$ gives four double sums:

1. Because $K(s(x), s(y)) + K(s(y), s(x)) = 1$, symmetry gives
   $\sum_{x, y} m(x) m(y) K(s(x), s(y)) = \tfrac{1}{2}(\sum m)^2 = \tfrac{1}{2}(1 - \delta)^2$.
2. Since $K \le 1$, the remaining three sums are bounded by $(1-\delta)\delta$, $\delta(1-\delta)$,
   and $\delta^2$ respectively.

Summing yields $\mathrm{AUC}(P, Q, s) \le \tfrac{1}{2}(1-\delta)^2 + 2\delta(1-\delta) + \delta^2
= \tfrac{1}{2} + \delta - \tfrac{\delta^2}{2}$. On the three-point witness $(b, u, a)$ with
$s(b) < s(u) < s(a)$, all four pairwise contributions are exact:

$$\mathrm{AUC} \;=\; \underbrace{\delta^2}_{a\text{ vs }b}
  + \underbrace{\delta(1-\delta)}_{a\text{ vs }u}
  + \underbrace{(1-\delta)\delta}_{u\text{ vs }b}
  + \underbrace{\tfrac{1}{2}(1-\delta)^2}_{u\text{ vs }u}
  \;=\; \frac{1}{2} + \delta - \frac{\delta^2}{2}. \qquad\square$$

**Theorem 2 (Continuous two-sided ROC-AUC envelope).** Let $\mathrm{ROC\text{-}AUC}(t) =
\int_0^1 (1 - t(r))\,dr$.

1. Every integrable FPR curve $t$ satisfying $0 \le t(r)$ and $r - \delta \le t(r)$ on $[0, 1]$
   obeys $\mathrm{ROC\text{-}AUC}(t) \le \tfrac{1}{2} + \delta - \tfrac{\delta^2}{2}$, attained by
   $t_{\min}(r) = \max(0, r - \delta)$.
2. Every convex FPR curve $t$ on $[0, 1]$ with $t(0) = 0$, $t(1) \le 1$, and $t(r_0) = r_0 - \delta$
   for some $r_0 \in [\delta, 1]$ ($\delta > 0$) obeys $\mathrm{ROC\text{-}AUC}(t) \ge
   \tfrac{1 + \delta}{2}$, attained by $t_{\mathrm{lin}}(r) = (1 - \delta)r$.

*Proof.* Part 1 integrates $1 - t(r) \le 1 - t_{\min}(r)$ directly. For Part 2, convexity bounds
$t$ above by the two-segment chord joining $(0, 0)$, $(r_0, r_0 - \delta)$, and $(1, 1)$, whose
integral on $[0, 1]$ is $\tfrac{1}{2} r_0(r_0 - \delta) + \tfrac{1}{2}(1 - r_0)(1 + r_0 - \delta)
= \tfrac{1 - \delta}{2}$ independently of $r_0$. $\square$

**Clarification of the naive $\frac{1 + \delta}{2}$ bound.** The value $\frac{1 + \delta}{2}$ is
the Bayes *accuracy* ceiling and the sharp **lower** bound on optimal ROC-AUC (Theorem 2.2), not an
upper bound on ROC-AUC. At $\delta = \tfrac{1}{2}$, the three-point witness achieves
$\mathrm{AUC} = \tfrac{7}{8} = 0.875 > \tfrac{3}{4} = \tfrac{1 + \delta}{2}$.

## 3. Sharp two-sided PR-AUC (AUPRC) envelope

For positive prevalence $\pi \in (0, 1)$ and FPR curve $t$, precision as a function of recall is
$\mathrm{Prec}_\pi(t; r) = \frac{\pi r}{\pi r + (1 - \pi) t(r)}$ (for $r > 0$), and
$\mathrm{PR\text{-}AUC}(\pi, t) = \int_0^1 \mathrm{Prec}_\pi(t; r)\,dr$.

**Theorem 3 (Exact sharp PR-AUC envelope).** Fix $\pi \in (0, 1)$ and $\delta \in (0, 1]$.

1. *Upper envelope (all feasible curves).* Every FPR curve $t$ with $0 \le t(r)$ and $r - \delta
   \le t(r)$ on $[0, 1]$ (and integrable precision) satisfies
   $$\mathrm{PR\text{-}AUC}(\pi, t) \;\le\; \Phi_{\max}(\pi, \delta)
     \;:=\; \delta + \pi(1 - \delta) + \pi(1 - \pi)\delta \ln\!\left(\frac{1 - (1 - \pi)\delta}{\pi\delta}\right),$$
   with equality attained by $t_{\min}(r) = \max(0, r - \delta)$.
2. *Lower envelope (every convex optimal ROC curve).* Every convex FPR curve $t$ on $[0, 1]$ with
   $t(0) = 0$, $t(1) \le 1$, $t \ge 0$, and $t(r_0) = r_0 - \delta$ for some $r_0 \in [\delta, 1]$
   satisfies the secant-integral inequality
   $$\int_0^1 \frac{t(r)}{r}\,dr \;\le\; 1 - \delta$$
   and consequently
   $$\mathrm{PR\text{-}AUC}(\pi, t) \;\ge\; \Phi_{\min}(\pi, \delta)
     \;:=\; \frac{\pi}{1 - (1 - \pi)\delta},$$
   with equality attained by $t_{\mathrm{lin}}(r) = (1 - \delta)r$ (realized by the two-point law
   $P = (0, 1)$, $Q = (\delta, 1 - \delta)$).

*Proof.*
1. Since $u \mapsto \frac{\pi r}{\pi r + (1 - \pi) u}$ is decreasing in $u \ge 0$, pointwise
   $t(r) \ge t_{\min}(r)$ implies $\mathrm{PR\text{-}AUC}(\pi, t) \le
   \mathrm{PR\text{-}AUC}(\pi, t_{\min})$. On $(0, \delta]$, $t_{\min}(r) = 0$ gives precision $1$
   (integral $\delta$). On $[\delta, 1]$, $t_{\min}(r) = r - \delta$ gives denominator
   $r - (1 - \pi)\delta \ge \pi\delta > 0$, so
   $$\int_\delta^1 \frac{\pi r}{r - (1 - \pi)\delta}\,dr
     = \int_\delta^1 \left(\pi + \frac{\pi(1 - \pi)\delta}{r - (1 - \pi)\delta}\right)dr
     = \pi(1 - \delta) + \pi(1 - \pi)\delta \ln\!\left(\frac{1 - (1 - \pi)\delta}{\pi\delta}\right).$$
2. Because $t$ is convex with $t(0) = 0$, the secant slope $r \mapsto t(r)/r$ is non-decreasing on
   $(0, 1]$ and bounded, hence integrable. If $r_0 = 1$, convexity gives $t(r)/r \le 1 - \delta$
   directly. If $r_0 \in [\delta, 1)$, bounding $t$ by the two-segment chord through $(r_0, r_0 - \delta)$
   and $(1, 1)$ gives
   $$\int_0^1 \frac{t(r)}{r}\,dr \;\le\; (r_0 - \delta) + \int_{r_0}^1 \left(1 + \frac{\delta}{1 - r_0} - \frac{\delta}{(1 - r_0) r}\right) dr
     \;=\; 1 + \frac{\delta}{1 - r_0}\ln r_0 \;\le\; 1 - \delta,$$
   using the elementary inequality $\ln r_0 \le r_0 - 1$. Now let $\psi(u) = \frac{\pi}{\pi + (1-\pi)u}$
   and $u_0 = \int_0^1 (t(r)/r)\,dr \in [0, 1 - \delta]$. For every $u \ge 0$, the exact algebraic
   tangent-line identity
   $$\psi(u) - \psi(u_0) + \frac{\pi(1-\pi)}{(\pi + (1-\pi)u_0)^2}(u - u_0)
     \;=\; \frac{\pi(1-\pi)^2(u - u_0)^2}{(\pi + (1-\pi)u)(\pi + (1-\pi)u_0)^2} \;\ge\; 0$$
   integrates over $r \in (0, 1]$ (with $u = t(r)/r$) to yield $\mathrm{PR\text{-}AUC}(\pi, t) \ge
   \psi(u_0) \ge \psi(1 - \delta) = \frac{\pi}{1 - (1 - \pi)\delta}$. For $t_{\mathrm{lin}}$,
   precision equals $\frac{\pi}{1 - (1 - \pi)\delta}$ identically on $(0, 1]$. $\square$

## 4. Sharp Top-$\chi$ Enrichment Factor and population $\mathrm{BEDROC}(\alpha)$ ceilings

In virtual screening, ranking quality is also measured by the Top-$\chi$ Enrichment Factor
$\mathrm{EF}_\chi = r / \chi$ at selected fraction $\chi = \pi r + (1 - \pi) t \in (0, 1]$ and the
Boltzmann-weighted $\mathrm{BEDROC}(\alpha)$ ($\alpha > 0$; Truchon and Bayly, 2007).

**Theorem 4 (Sharp Top-$\chi$ Enrichment Factor ceiling).** For any $\pi \in (0, 1)$,
$\delta \in [0, 1]$, $\chi \in (0, 1]$, and every operating point $(t, r)$ with $0 \le t$,
$r \le 1$, $r - t \le \delta$, and $\pi r + (1 - \pi) t = \chi$,

$$\mathrm{EF}_\chi \;=\; \frac{r}{\chi} \;\le\; \min\!\left(\frac{1}{\chi},\; \frac{1}{\pi},\; 1 + \frac{(1 - \pi)\delta}{\chi}\right),$$

attained by $r = \min(1, \chi/\pi, \chi + (1 - \pi)\delta)$ and $t = (\chi - \pi r)/(1 - \pi)$.

*Proof.* $r \le 1$ gives $r/\chi \le 1/\chi$; $t \ge 0$ gives $\pi r \le \chi$, so $r/\chi \le 1/\pi$;
and $r - t \le \delta$ combined with $(1 - \pi)t = \chi - \pi r$ gives $r \le \chi + (1 - \pi)\delta$,
so $r/\chi \le 1 + (1-\pi)\delta/\chi$. Direct substitution verifies feasibility and equality. $\square$

For a non-decreasing cumulative recall curve $R : [0, 1] \to [0, 1]$ indexed by ranked fraction $x$,
the population Boltzmann recall is $I(\alpha, R) = e^{-\alpha} + \alpha \int_0^1 e^{-\alpha x}
R(x)\,dx$, normalized as $\mathrm{BEDROC}(\alpha, \pi, R) = \frac{I(\alpha, R) - I_{\min}(\alpha, \pi)}{I_{\mathrm{perf}}(\alpha, \pi) - I_{\min}(\alpha, \pi)}$
with $I_{\mathrm{perf}}(\alpha, \pi) = \frac{1 - e^{-\alpha\pi}}{\alpha\pi}$ and
$I_{\min}(\alpha, \pi) = \frac{e^{-\alpha(1-\pi)} - e^{-\alpha}}{\alpha\pi}$.

**Theorem 5 (Sharp population $\mathrm{BEDROC}(\alpha)$ ceiling and $\alpha \to 0^+$ limit).**
Every integrable recall curve $R$ obeying $R(x) \le R_{\max}(x) := \min(1, x/\pi, x + (1 - \pi)\delta)$
on $[0, 1]$ satisfies

$$\mathrm{BEDROC}(\alpha, \pi, R) \;\le\; \mathrm{BEDROC}_{\max}(\alpha, \pi, \delta)
  \;:=\; \frac{I_{\max}(\alpha, \pi, \delta) - I_{\min}(\alpha, \pi)}{I_{\mathrm{perf}}(\alpha, \pi) - I_{\min}(\alpha, \pi)},$$

where

$$I_{\max}(\alpha, \pi, \delta) \;=\; \frac{1 - e^{-\alpha\pi\delta}}{\alpha\pi}
  + \frac{e^{-\alpha\pi\delta} - e^{-\alpha(1 - (1 - \pi)\delta)}}{\alpha},$$

with equality attained by $R_{\max}$. Moreover, for every $\pi \in (0, 1)$,

$$\lim_{\alpha \to 0^+} \mathrm{BEDROC}_{\max}(\alpha, \pi, \delta) \;=\; \frac{1}{2} + \delta - \frac{\delta^2}{2}.$$

*Proof.* Piecewise integration on $[0, \pi\delta]$, $[\pi\delta, 1 - (1-\pi)\delta]$, and
$[1 - (1-\pi)\delta, 1]$ evaluates $I(\alpha, R_{\max}) = I_{\max}(\alpha, \pi, \delta)$, and
$e^{-\alpha x} > 0$ gives pointwise domination $I(\alpha, R) \le I(\alpha, R_{\max})$. Multiplying
numerator and denominator by $\alpha\pi$ yields a $0/0$ ratio whose first derivatives also vanish at
$\alpha = 0$; two applications of L'Hôpital's rule give $2\pi(1-\pi)(\tfrac{1}{2} + \delta -
\tfrac{\delta^2}{2}) / (2\pi(1-\pi)) = \tfrac{1}{2} + \delta - \tfrac{\delta^2}{2}$. $\square$

## 5. Worked values

| $\pi$ | $\delta$ | ROC-AUC $[\text{min}, \text{max}]$ | PR-AUC $[\Phi_{\min}, \Phi_{\max}]$ | $\mathrm{EF}_{0.05}^{\max}$ | $\mathrm{BEDROC}_{\max}(20)$ |
|---|---|---|---|---|---|
| $0.05$ | $0.10$ | $[0.550, 0.595]$ | $[0.0552, 0.1697]$ | $2.90$ | $0.2221$ |
| $0.05$ | $0.20$ | $[0.600, 0.680]$ | $[0.0617, 0.2817]$ | $4.80$ | $0.3515$ |
| $0.05$ | $0.50$ | $[0.750, 0.875]$ | $[0.0952, 0.5973]$ | $10.50$ | $0.6704$ |
| $0.20$ | $0.20$ | $[0.600, 0.680]$ | $[0.2381, 0.4574]$ | $4.20$ | $0.6525$ |

## 6. Verification and formalization

- **Lean 4 / Mathlib formalization:** All five theorems and their sharpness witnesses are proved in
  [`formal/Formal/Stats/RankingEnvelopes.lean`](../../formal/Formal/Stats/RankingEnvelopes.lean)
  with line-by-line correspondence in [FORMALIZATION.md](FORMALIZATION.md) and axiom checks in
  [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
- **Python verification:** [`solved/separability.py`](../../solved/separability.py) and
  [`tests/test_separability_ceiling.py`](../../tests/test_separability_ceiling.py) test exact
  rational discrete distributions (including randomized adversarial trials), numerical quadrature
  of convex ROC curves against $\Phi_{\min}$ and $\Phi_{\max}$, Enrichment Factor attainment, and
  $\mathrm{BEDROC}(\alpha) \to \mathrm{ROC\text{-}AUC}_{\max}$ as $\alpha \to 0^+$.

## References

- Arnold, B. C., *Majorization and the Lorenz Order: A Brief Introduction*, Lecture Notes in
  Statistics 43, Springer, 1987, [doi](https://doi.org/10.1007/978-1-4615-7379-1).
- Boyd, K., Costa, V. S., Davis, J., and Page, C. D., "Unachievable region in precision-recall
  space and its effect on empirical evaluation", *ICML* (2012),
  [arxiv](https://arxiv.org/abs/1206.4667).
- Cover, T. M. and Thomas, J. A., *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  [doi](https://doi.org/10.1002/047174882X).
- Gastwirth, J. L., "The estimation of the Lorenz curve and Gini index", *Review of Economics and
  Statistics* 54 (1972), 306–316, [doi](https://doi.org/10.2307/1937992).
- Truchon, J.-F. and Bayly, C. I., "Evaluating virtual screening methods: good and bad metrics for
  the 'early recognition' problem", *J. Chem. Inf. Model.* 47 (2007), 488–508,
  [doi](https://doi.org/10.1021/ci600426e).
- Youden, W. J., "Index for rating diagnostic tests", *Cancer* 3 (1950), 32–35,
  [doi](https://doi.org/10.1002/1097-0142(1950)3:1<32::AID-CNCR2820030106>3.0.CO;2-3).
