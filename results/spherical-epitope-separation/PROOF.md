# Spherical Separation Obstructions and Bipartite Reconciliation Duality

**Status.** Complete Lean 4 / Mathlib formalization in [`formal/Formal/Geometry/SphericalSeparation.lean`](../../formal/Formal/Geometry/SphericalSeparation.lean); exact rational arithmetic implementation in [`solved/spherical_separation.py`](../../solved/spherical_separation.py) and tests in [`tests/test_spherical_separation.py`](../../tests/test_spherical_separation.py).

## Problem and scope

Let $E$ be a real inner-product space (in particular Euclidean space $\mathbb{R}^3$). Given a finite set of **required** points $\{r_i\}_{i \in R} \subset E$ and a finite set of **forbidden** points $\{f_j\}_{j \in F} \subset E$, a **spherical placement** $(p, \rho)$ covers $R$ within radius $\rho \ge 0$ while clearing $F$ by exclusion radius $\rho_{\mathrm{excl}} \ge 0$ when
$$\|r_i - p\| \le \rho \quad (\forall i \in R), \qquad \|f_j - p\| \ge \rho_{\mathrm{excl}} \quad (\forall j \in F)$$
(or strictly $\|f_j - p\| > \rho$ for arbitrary-radius spherical separation).

Naive pairwise distance checks — testing only $\|r_i - r_{i'}\| \le 2\rho$ and $\|r_i - f_j\| \ge \rho_{\mathrm{excl}} - \rho$ — are necessary but **far from sufficient** in $\mathbb{R}^d$ ($d \ge 2$). This entry establishes exact multi-point geometric obstructions and combinatorial reconciliation bounds:

1. **Exact weighted dispersion identities** (Huygens–Steiner parallel-axis and pairwise squared-distance identities) valid in every real inner-product space $E$.
2. **Exact arbitrary-radius and fixed-radius spherical separation obstructions** certifying when no center $p \in E$ can simultaneously enclose $R$ and clear $F$, even when every pairwise distance check passes.
3. **Sharp Jung-type simplex pairwise-span obstruction and simultaneous regular-simplex witness** refuting the $2\rho$ pairwise-span heuristic and demonstrating zero forbidden-point clearance despite full pairwise clearance.
4. **Strict convexity and uniqueness of the minimum enclosing ball (MEB) center.**
5. **Weighted bipartite conflict reconciliation weak duality and exact $k$-to-$1$ suboptimality of one-sided constraint dropping.**

## Primary literature and novelty

- **Theorem 1 (Weighted Huygens–Steiner and pairwise dispersion identities)** is classical Euclidean / Hilbert-space geometry.
- **Theorem 2a (Barycenter–dispersion obstruction for arbitrary-radius spherical separation)** is the exact variance-form dual certificate of paraboloid-lifted hyperplane separation (Kirchberger 1903; Lay 1971; Edelsbrunner 1987). Writing the lifted quadratic comparison $\sum \lambda_i \|r_i\|^2 \ge \sum \mu_j \|f_j\|^2$ at coinciding barycenters $x_\lambda = x_\mu$ as $V_\lambda(R) \ge V_\mu(F)$ makes the geometric obstruction directly auditable without lifting. **Theorem 2b–2c** extends this into an explicit two-sided clearance-deficit inequality for arbitrary asymmetric radii $(\rho, \rho_{\mathrm{excl}})$.
- **Theorem 3 (Jung-type simplex pairwise-span obstruction and regular-simplex witness)** specializes Jung's theorem (1901) to exact $m$-simplex point configurations via Theorem 1b, with a single regular-simplex construction in $\mathbb{R}^{m+1}$ simultaneously attaining the pairwise-span ceiling and exhibiting an exact zero-clearance forbidden trap.
- **Theorem 4 (MEB center uniqueness)** and **Theorem 5 (Weighted bipartite vertex-cover / fractional-matching weak duality and star suboptimality)** formalize classical convex geometry and König–Egerváry / linear-programming duality applied to two-sided vs. one-sided constraint reconciliation. We classify this entry as a **formalized geometric and combinatorial certification framework**.

## Main statements

For any finite index set $S$, weights $w : \iota \to \mathbb{R}$ with $\sum_{i \in S} w_i = 1$, and points $r : \iota \to E$, define the **weighted barycenter** and **weighted squared dispersion**
$$x_w := \sum_{i \in S} w_i r_i, \qquad V_w(S, r) := \sum_{i \in S} w_i \|r_i - x_w\|^2.$$

### Theorem 1 (Huygens–Steiner and pairwise squared-distance identities)

For any affine weights $\sum_{i \in S} w_i = 1$ and any $p \in E$,
$$\sum_{i \in S} w_i \|r_i - p\|^2 = \|x_w - p\|^2 + V_w(S, r),$$
and
$$V_w(S, r) = \frac{1}{2} \sum_{i \in S} \sum_{j \in S} w_i w_j \|r_i - r_j\|^2.$$

### Theorem 2 (Spherical separation and forbidden-trap clearance obstructions)

Let $w_R$ be any probability distribution on $R$ ($w_{R,i} \ge 0$, $\sum_{i \in R} w_{R,i} = 1$) and $w_F$ any probability distribution on $F$ ($w_{F,j} \ge 0$, $\sum_{j \in F} w_{F,j} = 1$).

1. (**Arbitrary-radius spherical separation obstruction.**) If $x_{w_R} = x_{w_F}$ and $V_{w_F}(F, f) \le V_{w_R}(R, r)$, then **no** center $p \in E$ and **no** radius $\rho \ge 0$ satisfies $\|r_i - p\| \le \rho$ ($\forall i \in R$) and $\|f_j - p\| > \rho$ ($\forall j \in F$).
2. (**Two-sided fixed-radius / asymmetric clearance obstruction.**) If $\|r_i - p\| \le \rho$ ($\forall i \in R$) and $\|f_j - p\| \ge \rho_{\mathrm{excl}} \ge 0$ ($\forall j \in F$), then $V_{w_R}(R, r) \le \rho^2$ and
   $$\sqrt{\max\!\bigl(0,\, \rho_{\mathrm{excl}}^2 - V_{w_F}(F, f)\bigr)} \;\le\; \|x_{w_F} - x_{w_R}\| + \sqrt{\rho^2 - V_{w_R}(R, r)}.$$
3. (**Single forbidden-point clearance trap bound.**) For any ball $\bar{B}(p, \rho)$ covering $R$ and any forbidden point $f \in E$,
   $$\|f - p\| \;\le\; \|f - x_{w_R}\| + \sqrt{\rho^2 - V_{w_R}(R, r)}.$$
   In particular, whenever $f$ lies in the convex hull of $R$ ($f = x_{w_R}$) and $V_{w_R}(R, r) > 0$, every enclosing ball traps $f$ strictly inside its interior at distance at most $\sqrt{\rho^2 - V_{w_R}(R, r)} < \rho$.

### Theorem 3 (Jung-type simplex pairwise-span obstruction and sharp regular-simplex witness)

1. (**Pairwise-span ceiling.**) If $m + 1$ points ($m \ge 1$) in $E$ satisfy $\|r_i - p\| \le \rho$ for all $i$ and $\|r_i - r_j\| \ge D \ge 0$ for all $i \neq j$, then
   $$D^2 \;\le\; \frac{2(m + 1)}{m}\,\rho^2.$$
2. (**Simultaneous sharp regular-simplex witness.**) For every $m \ge 1$ and $\rho > 0$, there exist $m + 1$ required points $r_0, \dots, r_m \in \mathbb{R}^{m+1}$ and a forbidden point $f \in \mathbb{R}^{m+1}$ such that:
   - every required point satisfies $\|r_i - f\| = \rho$ (passing every pairwise clearance check $\|r_i - f\| \ge \rho$),
   - every distinct pair satisfies $\|r_i - r_j\|^2 = \frac{2(m+1)}{m}\rho^2$ (attaining Part 1 with equality), and
   - every center $p \in \mathbb{R}^{m+1}$ covering $r_0, \dots, r_m$ within radius $\rho$ must satisfy $p = f$ (so $\|f - p\| = 0$, zero clearance).

### Theorem 4 (Minimum enclosing ball strict convexity and center uniqueness)

1. (**Parallelogram midpoint shrinkage.**) If both $\bar{B}(p_1, \rho)$ and $\bar{B}(p_2, \rho)$ cover $R$, then their midpoint $q = \frac{1}{2}(p_1 + p_2)$ satisfies
   $$\|r_i - q\|^2 \;\le\; \rho^2 - \frac{1}{4}\|p_1 - p_2\|^2 \qquad (\forall i \in R).$$
2. (**Center uniqueness.**) For every nonempty finite set $R$, any two centers $p_1, p_2 \in E$ achieving the minimum enclosing radius $\rho^\ast$ satisfy $p_1 = p_2$.

### Theorem 5 (Weighted bipartite conflict reconciliation duality and one-sided drop gap)

Let $E_{\mathrm{conf}} \subseteq \alpha \times \beta$ be a finite bipartite conflict graph between required and forbidden constraints with drop costs $w_R : \alpha \to \mathbb{R}$ and $w_F : \beta \to \mathbb{R}$.

1. (**Weighted weak duality.**) For every non-negative dual edge packing $y : \alpha \times \beta \to \mathbb{R}_{\ge 0}$ obeying $\sum_{(a,b) \in E_{\mathrm{conf}}} y(a, b) \le w_R(a)$ for $a \in A$ and $\sum_{(a,b) \in E_{\mathrm{conf}}} y(a, b) \le w_F(b)$ for $b \in B$, and every reconciliation cover $(A, B)$ covering every conflict edge ($a \in A \lor b \in B$),
   $$\sum_{e \in E_{\mathrm{conf}}} y(e) \;\le\; \sum_{a \in A} w_R(a) + \sum_{b \in B} w_F(b).$$
2. (**Exact $k$-to-$1$ one-sided drop gap.**) On the unit-weighted star conflict graph $K_{1, k}$ (one required constraint conflicting with $k$ forbidden constraints), two-sided reconciliation achieves cost $1$, whereas every forbidden-only reconciliation ($A = \emptyset$) has cost at least $k$.

## Proof outline

- **Theorem 1:** Expand $\|r_i - p\|^2 = \|(r_i - x_w) + (x_w - p)\|^2$ via the real inner-product expansion; the cross term $\sum w_i \langle r_i - x_w, x_w - p \rangle = \langle x_w - (\sum w_i) x_w, x_w - p \rangle = 0$. Applying Theorem 1a with $p = r_j$ and averaging over $j$ with weights $w_j$ immediately yields $\sum_{i, j} w_i w_j \|r_i - r_j\|^2 = 2 V_w(S, r)$.
- **Theorem 2:** Any covering ball satisfies $\|x_{w_R} - p\|^2 + V_{w_R} = \sum w_{R,i}\|r_i - p\|^2 \le \rho^2$, while any excluding ball satisfies $\|x_{w_F} - p\|^2 + V_{w_F} \ge \rho_{\mathrm{excl}}^2$ (strictly $> \rho^2$ under strict exclusion since $\sum w_{F,j} = 1$ implies some $w_{F,j_0} > 0$). Comparing the two at $x_{w_R} = x_{w_F}$ gives Theorem 2a; taking square roots and applying the triangle inequality $\|x_{w_F} - p\| \le \|x_{w_F} - x_{w_R}\| + \|x_{w_R} - p\|$ yields Theorems 2b–2c.
- **Theorem 3:** Apply Theorem 1b with uniform weights $w_i = \frac{1}{m+1}$ on $m + 1$ points: the $(m+1)m$ off-diagonal pairs each contribute at least $D^2$, giving $\frac{m}{2(m+1)} D^2 \le V_w \le \rho^2$. For the witness, define $r_i \in \mathbb{R}^{m+1}$ with coordinates $s(\delta_{k i} - \frac{1}{m+1})$ where $s = \rho\sqrt{\frac{m+1}{m}}$ and $f = 0$; direct coordinate summation verifies $\|r_i\|^2 = \rho^2$, $\|r_i - r_j\|^2 = 2 s^2 = \frac{2(m+1)}{m}\rho^2$, $x_w = 0$, and $V_w = \rho^2$, forcing $\|0 - p\|^2 + \rho^2 \le \rho^2 \implies p = 0 = f$.
- **Theorem 4:** Apply the parallelogram identity $\|u + v\|^2 + \|u - v\|^2 = 2(\|u\|^2 + \|v\|^2)$ to $u = r_i - p_1$ and $v = r_i - p_2$; if $R$ is nonempty ($i_0 \in R$) and $p_1 \neq p_2$, then $0 < \|p_1 - p_2\| \le 2\rho^\ast$, so the midpoint strictly improves $\rho^\ast$.
- **Theorem 5:** For each conflict edge $e = (a, b)$, covering plus $y(e) \ge 0$ gives $y(e) \le \mathbf{1}_{a \in A}\,y(e) + \mathbf{1}_{b \in B}\,y(e)$; partitioning by left and right endpoints and applying the capacity bounds yields weak duality. On $K_{1, k}$, $A = \{0\}, B = \emptyset$ has cost $1$, while $A = \emptyset$ forces $B = \mathrm{Fin}\,k$ of cost $k$.

## Worked numerical tables

### 1. Sharp Jung-type pairwise-span ceiling vs. naive $2\rho$ check (Theorem 3a)

| $m$ | Points $m + 1$ | Exact $D^2 / \rho^2$ ceiling | $D / \rho$ ceiling | Naive pairwise check $2\rho$ |
|---:|---:|---:|---:|---:|
| $1$ | $2$ | $4$ | $2.0000$ | $2.0000$ |
| $2$ | $3$ | $3$ | $1.7321$ | $2.0000$ |
| $3$ | $4$ (3D tetrahedron) | $8/3$ | $1.6330$ | $2.0000$ |
| $4$ | $5$ | $5/2$ | $1.5811$ | $2.0000$ |
| $5$ | $6$ | $12/5$ | $1.5492$ | $2.0000$ |
| $10$ | $11$ | $11/5$ | $1.4832$ | $2.0000$ |

### 2. Exact rational 3D regular-tetrahedron forbidden trap (Theorem 2c)

For $r_i \in \{(s, s, s), (s, -s, -s), (-s, s, -s), (-s, -s, s)\} \subset \mathbb{Q}^3$, forbidden point $f = (0, 0, 0)$, and covering radius $\rho = 2$ (verified by [`solved/spherical_separation.py`](../../solved/spherical_separation.py)):

| Scale $s$ | Pairwise distance $\|r_i - f\| = \sqrt{3}\,s$ | Dispersion $V = 3 s^2$ | Max clearance $\|f - p\| \le \sqrt{4 - 3 s^2}$ |
|---:|---:|---:|---:|
| $1/4$ | $0.4330$ | $3/16$ | $1.9526$ |
| $1/2$ | $0.8660$ | $3/4$ | $1.8028$ |
| $1$ | $1.7321$ | $3$ | $1.0000$ |

## Primary references

- H. W. E. Jung, *Über die kleinste Kugel, die eine räumliche Figur einschließt*, J. Reine Angew. Math. **123** (1901), 241–257. [doi:10.1515/crll.1901.123.241](https://doi.org/10.1515/crll.1901.123.241)
- P. Kirchberger, *Über Tchebychefsche Annäherungsmethoden*, Math. Ann. **57** (1903), 509–540. [doi:10.1007/BF01445182](https://doi.org/10.1007/BF01445182)
- S. R. Lay, *On separation by spherical surfaces*, Amer. Math. Monthly **78** (1971), 1112–1113. [doi:10.1080/00029890.1971.11992954](https://doi.org/10.1080/00029890.1971.11992954)
- H. Edelsbrunner, *Algorithms in Combinatorial Geometry*, EATCS Monographs on Theoretical Computer Science **10**, Springer, 1987. [doi:10.1007/978-3-642-61568-9](https://doi.org/10.1007/978-3-642-61568-9)
- D. König, *Gráfok és mátrixok*, Matematikai és Fizikai Lapok **38** (1931), 116–119.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Algorithms and Combinatorics **24**, Springer, 2003.
