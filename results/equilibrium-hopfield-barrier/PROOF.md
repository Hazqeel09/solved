# Multi-Species Equilibrium Hopfield Barriers and Therapeutic-Window Limits

**Status.** Complete Lean 4 / Mathlib formalization in [`formal/Formal/Biophysics/HopfieldBarrier.lean`](../../formal/Formal/Biophysics/HopfieldBarrier.lean); exact rational arithmetic implementation in [`solved/hopfield_barrier.py`](../../solved/hopfield_barrier.py) and tests in [`tests/test_equilibrium_hopfield_barrier.py`](../../tests/test_equilibrium_hopfield_barrier.py).

## Problem and scope

At thermodynamic equilibrium, the steady-state input-output response (bound fraction, receptor activation, or gene-regulatory output) of any biochemical binding or allosteric network engaging a single ligand at concentration $x > 0$ across at most $n$ binding sites takes the rational form
$$r(x) = \frac{\sum_{i=0}^{n} \alpha_i x^i}{\sum_{i=0}^{n} \beta_i x^i}, \qquad 0 \le \alpha_i \le \beta_i, \qquad \sum_{i=0}^{n} \beta_i x^i > 0,$$
where $\beta_i x^i$ is the grand-canonical statistical weight of all microstates with $i$ bound ligands and $\alpha_i x^i$ is the statistical weight of active microstates with $i$ bound ligands. More generally, for an $m$-species equilibrium network (e.g., multispecific binders, allosteric complexes with activators and inhibitors, or multi-antigen logic gates) with per-species binding-site capacities $\mathbf{n} = (n_1, \dots, n_m) \in \mathbb{N}^m$ and ligand concentrations $\mathbf{x} = (x_1, \dots, x_m) \in \mathbb{R}_{>0}^m$,
$$r(\mathbf{x}) = \frac{\sum_{\mathbf{i} \le \mathbf{n}} \alpha_{\mathbf{i}} \prod_{k=1}^{m} x_k^{i_k}}{\sum_{\mathbf{i} \le \mathbf{n}} \beta_{\mathbf{i}} \prod_{k=1}^{m} x_k^{i_k}}, \qquad 0 \le \alpha_{\mathbf{i}} \le \beta_{\mathbf{i}}.$$

This entry proves five exact, sharp thermodynamic limits for this class of equilibrium systems:

1. **Pointwise occupancy–sharpness Hopfield barrier and single-point Hill rigidity:** Strengthening the global semi-log sharpness ceiling $|x r'(x)| \le n/4$ to the exact pointwise envelope $|x r'(x)| \le n\,r(x)(1 - r(x))$ at every $x > 0$, with equality at any single point $x_0 > 0$ ($0 < r(x_0) < 1$) forcing $r$ to be the exact degree-$n$ Hill function identically on $(0, \infty)$.
2. **Exact superselectivity–occupancy conservation law:** Unifying the Martinez-Veracoechea–Frenkel (2011) superselectivity parameter $\alpha_{\mathrm{sel}}(x) = x r'(x)/r(x)$ with equilibrium allosteric networks via $\alpha_{\mathrm{sel}}(x) + n\,r(x) \le n$.
3. **Multi-species finite-fold odds-ratio Hopfield barrier and 1D finite-fold rigidity:** Exact global amplification bound between any two environments $\mathbf{x}, \mathbf{x}' \in \mathbb{R}_{>0}^m$ simultaneously allowing activating ($x'_k > x_k$) and repressing ($x'_k < x_k$) species, proved via a single non-negative double-sum factorization.
4. **Sharp multi-species occupancy-separation ceiling:** $|r(\mathbf{x}') - r(\mathbf{x})| \le \frac{\sqrt{C} - 1}{\sqrt{C} + 1} = \tanh\!\bigl(\frac{1}{4}\sum_{k=1}^m n_k |\ln(x'_k/x_k)|\bigr)$, attained simultaneously with the odds-ratio barrier by an explicit two-corner equilibrium logic-gate Hill witness.
5. **Minimum valency / therapeutic-window architectural lower bound:** Necessary condition $\sum_{k=1}^m n_k |\ln(x_{\mathrm{on},k}/x_{\mathrm{off},k})| \ge \ln\frac{\theta_{\mathrm{on}}(1-\theta_{\mathrm{off}})}{\theta_{\mathrm{off}}(1-\theta_{\mathrm{on}})}$ for any passive equilibrium architecture to separate on-target occupancy $\ge \theta_{\mathrm{on}}$ from off-target occupancy $\le \theta_{\mathrm{off}}$.

## Primary literature and novelty

- **Background.** Hill functions $\mathcal{H}_n(x) = x^n / (K^n + x^n)$ were introduced empirically by A. V. Hill (1910); J. J. Hopfield (1974) introduced thermodynamic limits on biochemical discrimination; Estrada et al. (2016) framed equilibrium limits on sharpness as *Hopfield barriers*; Martinez-Veracoechea and Frenkel (2011) introduced the multivalent superselectivity parameter $\alpha = d\ln\theta / d\ln n_R$.
- **Recent prior breakthrough.** Martinez-Corral, Nam, DePace, and Gunawardena (*PNAS*, 2024) formalized the equilibrium rational-function class $0 \le \alpha_i \le \beta_i$ via the linear framework and conjectured from numerical studies ($n = 4, 6$) that the Hill function of degree $n$ forms the universal equilibrium sharpness barrier. Marc Stephan (*arXiv:2606.11426*, June 2026) proved the global supremum bound $\sup_{x > 0} x r'(x) \le n/4$ with equality iff $r$ is a Hill function of degree $n$.
- **Contribution of this entry.** Using the exact skew-symmetric double-sum factorization $D(x)^2\,x r'(x) = \sum_{i,j} (i - j)\alpha_i(\beta_j - \alpha_j) x^{i+j}$ and its finite-fold counterpart, we provide:
  1. a **strictly stronger pointwise** envelope $|x r'(x)| \le n\,r(x)(1 - r(x))$ with **single-point** Hill rigidity (recovering Stephan's global $n/4$ bound as an immediate corollary),
  2. the universal superselectivity conservation law $\alpha_{\mathrm{sel}}(x) + n\,r(x) \le n$ across all equilibrium networks (including partial/non-monotone activation),
  3. the **multi-species finite-fold** odds-ratio barrier, $\tanh(\frac{1}{4}\sum_k n_k |\ln(x'_k/x_k)|)$ occupancy-separation ceiling with explicit two-corner logic-gate attainment witness, and the therapeutic-window minimum-valency lower bound — all completely formalized and kernel-checked in Lean 4 / Mathlib.

## Main statements

### Theorem 1 (Pointwise occupancy–sharpness Hopfield barrier and single-point Hill rigidity)

Let $n \in \mathbb{N}$, $0 \le \alpha_i \le \beta_i$ ($0 \le i \le n$), and $D(x) = \sum_{i=0}^n \beta_i x^i > 0$ at $x > 0$. Then:

1. (**Exact double-sum derivative identity.**)
   $$D(x)^2 \cdot \bigl(x\,r'(x)\bigr) \;=\; \sum_{i=0}^{n} \sum_{j=0}^{n} (i - j)\,\alpha_i(\beta_j - \alpha_j)\,x^{i+j}.$$
2. (**Pointwise occupancy–sharpness envelope.**)
   $$\bigl|x\,r'(x)\bigr| \;\le\; n\,r(x)\bigl(1 - r(x)\bigr) \;\le\; \frac{n}{4}.$$
3. (**Single-point Hill rigidity.**) If $n \ge 1$ and there exists even a *single* $x_0 > 0$ with $0 < r(x_0) < 1$ and $x_0 r'(x_0) = n\,r(x_0)(1 - r(x_0))$, then $\beta_0 > 0$, $\beta_n > 0$, and
   $$r(x) = \frac{\beta_n x^n}{\beta_0 + \beta_n x^n} \qquad (\forall x > 0).$$

### Theorem 2 (Superselectivity–occupancy conservation law)

Under the hypotheses of Theorem 1 with $r(x) > 0$,
$$\frac{x\,r'(x)}{r(x)} + n\,r(x) \;\le\; n.$$

### Theorem 3 (Multi-species finite-fold odds-ratio Hopfield barrier and 1D finite-fold rigidity)

For any $m \in \mathbb{N}$, site capacities $\mathbf{n} = (n_1, \dots, n_m)$, equilibrium coefficients $0 \le \alpha_{\mathbf{i}} \le \beta_{\mathbf{i}}$, and any two strictly positive environments $\mathbf{x}, \mathbf{x}' \in \mathbb{R}_{>0}^m$ with $D(\mathbf{x}) > 0$ and $D(\mathbf{x}') > 0$, define the **multi-species fold capacity**
$$C(\mathbf{x}, \mathbf{x}'; \mathbf{n}) := \prod_{k=1}^{m} \max\!\left(\frac{x'_k}{x_k},\, \frac{x_k}{x'_k}\right)^{n_k} \ge 1.$$

1. (**Multi-species odds-ratio barrier.**)
   $$r(\mathbf{x}')\bigl(1 - r(\mathbf{x})\bigr) \;\le\; C(\mathbf{x}, \mathbf{x}'; \mathbf{n})\,r(\mathbf{x})\bigl(1 - r(\mathbf{x}')\bigr).$$
2. (**1D finite-fold Hill rigidity.**) For $m = 1$, $n \ge 1$, and $0 < x_1 < x_2$, if $0 < r(x_1) < 1$ and $r(x_2)(1 - r(x_1)) = (x_2/x_1)^n\,r(x_1)(1 - r(x_2))$, then $\beta_0 > 0$, $\beta_n > 0$, and $r(x) = \frac{\beta_n x^n}{\beta_0 + \beta_n x^n}$ for all $x > 0$.

### Theorem 4 (Sharp multi-species occupancy-separation ceiling and attainment witness)

Under the hypotheses of Theorem 3:

1. (**Exact occupancy-separation ceiling.**)
   $$\bigl|r(\mathbf{x}') - r(\mathbf{x})\bigr| \;\le\; \frac{\sqrt{C(\mathbf{x}, \mathbf{x}'; \mathbf{n})} - 1}{\sqrt{C(\mathbf{x}, \mathbf{x}'; \mathbf{n})} + 1} \;=\; \tanh\!\left(\frac{1}{4}\sum_{k=1}^{m} n_k \left|\ln\frac{x'_k}{x_k}\right|\right).$$
2. (**Simultaneous attainment.**) For every $m$, every $\mathbf{n}$, and every $\mathbf{x}, \mathbf{x}' \in \mathbb{R}_{>0}^m$, there exist explicit equilibrium coefficients $0 \le \alpha_{\mathbf{i}} \le \beta_{\mathbf{i}}$ supported on at most two opposite corners of the site-occupancy box $\prod_{k=1}^m \{0, \dots, n_k\}$ (an equilibrium logic-gate Hill witness) attaining exact equality in both Theorem 3.1 and Theorem 4.1 simultaneously.

### Theorem 5 (Minimum valency / therapeutic-window architectural lower bound)

If an $m$-species equilibrium network achieves on-target occupancy $r(\mathbf{x}_{\mathrm{on}}) \ge \theta_{\mathrm{on}}$ and off-target occupancy $r(\mathbf{x}_{\mathrm{off}}) \le \theta_{\mathrm{off}}$ with $\theta_{\mathrm{off}}, \theta_{\mathrm{on}} \in (0, 1)$, then
$$\ln\!\left(\frac{\theta_{\mathrm{on}}(1 - \theta_{\mathrm{off}})}{\theta_{\mathrm{off}}(1 - \theta_{\mathrm{on}})}\right) \;\le\; \sum_{k=1}^{m} n_k \left|\ln\frac{x_{\mathrm{on}, k}}{x_{\mathrm{off}, k}}\right|.$$
In particular, for a single ligand with fold ratio $c = x_{\mathrm{on}} / x_{\mathrm{off}} > 1$ and $0 < \theta_{\mathrm{off}} < \theta_{\mathrm{on}} < 1$, every passive equilibrium architecture requires integer binding-site capacity
$$n \;\ge\; \left\lceil \frac{\ln\!\left(\frac{\theta_{\mathrm{on}}(1 - \theta_{\mathrm{off}})}{\theta_{\mathrm{off}}(1 - \theta_{\mathrm{on}})}\right)}{\ln c} \right\rceil.$$

## Proof outline

- **Theorem 1 & Theorem 2:** By the quotient rule, $D(x)^2\,x r'(x) = \sum_{i,j} (i - j)\alpha_i \beta_j x^{i+j}$. Because $\sum_{i,j} (i - j)\alpha_i \alpha_j x^{i+j} = 0$ by $(i \leftrightarrow j)$ skew-symmetry, subtracting it yields $\sum_{i,j} (i - j)\alpha_i(\beta_j - \alpha_j) x^{i+j}$. Every term has $\alpha_i(\beta_j - \alpha_j) x^{i+j} \ge 0$ and $-n \le i - j \le n$, while $\sum_{i,j} \alpha_i(\beta_j - \alpha_j) x^{i+j} = D(x)^2 r(x)(1 - r(x))$, giving $|x r'(x)| \le n r(x)(1 - r(x)) \le n/4$ and $\alpha_{\mathrm{sel}}(x) + n r(x) \le n$. The slack $D(x_0)^2(n r(x_0)(1 - r(x_0)) - x_0 r'(x_0)) = \sum_{i,j} (n - i + j)\alpha_i(\beta_j - \alpha_j) x_0^{i+j}$ vanishes iff $\alpha_i(\beta_j - \alpha_j) = 0$ for all $(i, j) \neq (n, 0)$; since $0 < r(x_0) < 1$ forces $\alpha_n > 0$ and $\beta_0 - \alpha_0 > 0$, all interior coefficients vanish and $\alpha_0 = 0, \alpha_n = \beta_n$, proving single-point rigidity.
- **Theorem 3:** Clearing denominators $D(\mathbf{x}) D(\mathbf{x}') > 0$ rewrites $C\,r(\mathbf{x})(1 - r(\mathbf{x}')) - r(\mathbf{x}')(1 - r(\mathbf{x}))$ as
  $$\sum_{\mathbf{i}, \mathbf{j}} \alpha_{\mathbf{i}}(\beta_{\mathbf{j}} - \alpha_{\mathbf{j}})\!\left[C \prod_{k=1}^{m} x_k^{i_k} (x'_k)^{j_k} - \prod_{k=1}^{m} (x'_k)^{i_k} x_k^{j_k}\right].$$
  Coordinatewise, if $x_k \le x'_k$ then $(x'_k/x_k)^{n_k} (x'_k/x_k)^{j_k} \ge (x'_k/x_k)^{i_k}$ since $i_k \le n_k + j_k$; if $x'_k \le x_k$ then $(x_k/x'_k)^{n_k} (x_k/x'_k)^{i_k} \ge (x_k/x'_k)^{j_k}$ since $j_k \le n_k + i_k$. Multiplying across $k = 1, \dots, m$ makes every term non-negative. In 1D with $x_1 < x_2$, strict monotonicity of $c^e$ forces equality iff $\alpha_i(\beta_j - \alpha_j) = 0$ for all $(i, j) \neq (n, 0)$.
- **Theorem 4 & Theorem 5:** Setting $a = r(\mathbf{x})$, $b = r(\mathbf{x}')$, and $t = \sqrt{C} \ge 1$, the bound $b(1 - a) \le t^2 a(1 - b)$ implies $(b - a)(1 + (t^2 - 1)a) \le (t^2 - 1)a(1 - a)$. The exact identity
  $$(t - 1)\bigl(1 + (t^2 - 1)a\bigr) - (t + 1)(t^2 - 1)a(1 - a) = (t - 1)\bigl(1 - (t + 1)a\bigr)^2 \ge 0$$
  yields $b - a \le (t - 1)/(t + 1) = \tanh(\frac{1}{4}\ln C)$, and symmetry in $(\mathbf{x}, \mathbf{x}')$ gives the absolute value bound. Placing weight $c_{\mathrm{on}} = (\mathbf{x}^{\mathbf{i}_{\mathrm{on}}} t)^{-1}$ at corner $i_{\mathrm{on}, k} = n_k \mathbf{1}_{x_k \le x'_k}$ (active) and $c_{\mathrm{off}} = (\mathbf{x}^{\mathbf{i}_{\mathrm{off}}})^{-1}$ at the complementary corner $i_{\mathrm{off}, k} = n_k \mathbf{1}_{x_k > x'_k}$ (inactive) yields $r(\mathbf{x}) = 1/(t + 1)$ and $r(\mathbf{x}') = t/(t + 1)$, attaining both bounds simultaneously. Taking logarithms of Theorem 3.1 under $r(\mathbf{x}_{\mathrm{on}}) \ge \theta_{\mathrm{on}}$ and $r(\mathbf{x}_{\mathrm{off}}) \le \theta_{\mathrm{off}}$ yields Theorem 5.

## Worked numerical tables

### 1. Single-species sharp occupancy-separation ceiling and minimum equilibrium valency

Exact values computed by [`solved/hopfield_barrier.py`](../../solved/hopfield_barrier.py) (rounded to four decimal places):

| Fold ratio $c$ | Max sep ($n=1$) | Max sep ($n=2$) | Max sep ($n=3$) | Max sep ($n=4$) | Min $n$ for $80\%/10\%$ | Min $n$ for $90\%/5\%$ |
|---:|---:|---:|---:|---:|---:|---:|
| $2$ | $0.1716$ | $0.3333$ | $0.4776$ | $0.6000$ | $6$ | $8$ |
| $3$ | $0.2679$ | $0.5000$ | $0.6772$ | $0.8000$ | $4$ | $5$ |
| $5$ | $0.3820$ | $0.6667$ | $0.8358$ | $0.9231$ | $3$ | $4$ |
| $10$ | $0.5195$ | $0.8182$ | $0.9387$ | $0.9802$ | $2$ | $3$ |

### 2. Multi-species equilibrium architectures for an $80\%/10\%$ window (required odds ratio $= 36$)

| Architecture | Capacities $\mathbf{n}$ | Fold ratios $\mathbf{x}_{\mathrm{on}} / \mathbf{x}_{\mathrm{off}}$ | Exact capacity $C$ | Max separation $\frac{\sqrt{C}-1}{\sqrt{C}+1}$ | $80\%/10\%$ feasible? |
|---|---|---|---:|---:|:---:|
| Monovalent single target | $(1)$ | $(3)$ | $3$ | $0.2679$ | No |
| Bivalent single target | $(2)$ | $(3)$ | $9$ | $0.5000$ | No |
| Trivalent single target | $(3)$ | $(3)$ | $27$ | $0.6772$ | No |
| Tetravalent single target | $(4)$ | $(3)$ | $81$ | $0.8000$ | Yes |
| Bispecific AND-gate | $(2, 2)$ | $(3, 3)$ | $81$ | $0.8000$ | Yes |
| Bispecific NOT-gate | $(2, 2)$ | $(3, 1/4)$ | $144$ | $0.8462$ | Yes |

## Primary references

- A. V. Hill, *The possible effects of the aggregation of the molecules of haemoglobin on its dissociation curves*, J. Physiol. **40** (1910), iv–vii.
- J. J. Hopfield, *Kinetic proofreading: a new mechanism for reducing errors in biosynthetic processes requiring high specificity*, Proc. Natl. Acad. Sci. USA **71** (1974), 4135–4139. [doi:10.1073/pnas.71.10.4135](https://doi.org/10.1073/pnas.71.10.4135)
- F. J. Martinez-Veracoechea and D. Frenkel, *Designing super selectivity in multivalent nano-particle binding*, Proc. Natl. Acad. Sci. USA **108** (2011), 10963–10968. [doi:10.1073/pnas.1105351108](https://doi.org/10.1073/pnas.1105351108)
- J. Estrada, F. Wong, A. DePace, and J. Gunawardena, *Information integration and energy expenditure in gene regulation*, Cell **166** (2016), 234–244. [doi:10.1016/j.cell.2016.06.012](https://doi.org/10.1016/j.cell.2016.06.012)
- R. Martinez-Corral, K.-M. Nam, A. H. DePace, and J. Gunawardena, *The Hill function is the universal Hopfield barrier for sharpness of input–output responses*, Proc. Natl. Acad. Sci. USA **121** (2024), e2318329121. [doi:10.1073/pnas.2318329121](https://doi.org/10.1073/pnas.2318329121)
- M. Stephan, *Sharpness characterizes Hill functions*, arXiv preprint (2026). [arXiv:2606.11426](https://arxiv.org/abs/2606.11426)
