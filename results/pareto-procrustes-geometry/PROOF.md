# Pareto Scalarization and Rigid-Body Structural Alignment Geometry

## Problem Statement and Prior Literature

Multi-objective optimization (Pareto front recovery and hypervolume indicators) and Euclidean rigid-body structural alignment (Procrustes/Kabsch superposition RMSD vs. pairwise distance-matrix dRMSD) share an underlying metric-geometric core: characterizing which solutions or structural differences remain visible under scalarizations, projections, or symmetry-invariant summaries.

Classical foundations in the literature include:
- **Linear scalarization limitations and weighted Chebychev completeness:** Bowman (1976), *On the relationship of the Tchebycheff norm and the efficient frontier of multiple-criteria objectives*, and Steuer & Choo (1983), *An interactive weighted Tchebycheff procedure for multiple objective programming*, Math. Program. 26(3):326–344, who introduced the augmented weighted Chebychev scalarization to exclude weakly Pareto-optimal points.
- **Hypervolume indicator monotonicity:** Zitzler & Thiele (1998) / Fleischer (2003), establishing that the Lebesgue hypervolume strictly respects Pareto dominance.
- **Procrustes / Kabsch alignment and coordinate RMSD:** Gower (1975) and Kabsch (1976, 1978), establishing centroid centering and orthogonal superposition; and folklore Young-inequality bounds $\mathrm{dRMSD} \le 2\,\mathrm{RMSD}$ (with $\sqrt{2}$ previously cited heuristically for uncorrelated isotropic fluctuations rather than proved deterministically with exact finite-$N$ attainment).

### What Is Proved Here (Including New Sharp Quantitative Results)

Every claim below is machine-checked from first principles in Lean 4.34.1 / Mathlib with zero `sorry`s and standard axioms only (`[propext, Classical.choice, Quot.sound]`):

1. **Exact Bi-Objective Linear Scalarization Gap Identity & Phase Transition (`linear_scalarization_blindness`):**
   On the three-point front $\{(0, 1), (t, t), (1, 0)\}$, for all $t, w_1, w_2 \in \mathbb{R}$,
   $$w_1 t + w_2 t - \min(w_2, w_1) = (2t - 1)\min(w_1, w_2) + t |w_1 - w_2|.$$
   Consequently, for every $t \in (1/2, 1)$, $(t, t)$ is strictly Pareto-optimal yet strictly dominated under **every** positive weight vector $(w_1, w_2) \in \mathbb{R}_{>0}^2$ with explicit positive margin $\ge (2t - 1)\min(w_1, w_2)$, whereas $t \le 1/2$ is recovered by $w_1 = w_2 = 1$.

2. **Weighted & Augmented Chebychev Completeness with Explicit Recovery Threshold (`chebychev_pareto_completeness`):**
   For any feasible set $X$, $m \ge 1$ objectives $f : X \to \mathrm{Fin}\,m \to \mathbb{R}$, and strict utopia lower bound $z_i < f(x, i)$:
   - Every weakly Pareto-optimal $x^*$ minimizes $T_w(x) = \max_i w_i(f(x,i) - z_i)$ at value $1$ for explicit weights $w_i = (f(x^*, i) - z_i)^{-1} > 0$.
   - Every global minimizer of the augmented objective $T_{w,\varepsilon}(x) = T_w(x) + \varepsilon \sum_i w_i(f(x,i) - z_i)$ ($w_i > 0, \varepsilon > 0$) is **strictly Pareto-optimal**.
   - **Quantitative threshold:** Whenever $x^*$ has Chebychev gap $\gamma > 0$ over every distinct-objective competitor ($T_w(x) \ge 1 + \gamma$ for $f(x) \neq f(x^*)$), every $0 < \varepsilon \le \gamma / m$ strictly recovers $x^*$ as a global minimizer of $T_{w,\varepsilon}$.

3. **Exact 2D Hypervolume Box Ceiling, Unified Improvement Identity & Insertion Contribution (`hypervolume_strict_monotonicity`):**
   For any strictly ordered 2D front $(a_0, b_0), \dots, (a_{k-1}, b_{k-1})$ inside $(r_1, r_2)$:
   - $0 < \mathrm{HV}(F; r) \le (r_1 - a_0)(r_2 - b_{k-1})$ via the exact telescoping width identity $\sum_i (\mathrm{nextX}_i - a_i) = r_1 - a_0$.
   - Replacing point $j$ with $(a_{\mathrm{new}}, b_{\mathrm{new}})$ changes $\mathrm{HV}$ by the **exact unified formula** (handling both boundary $j = 0$ via $\mathrm{prevB} = r_2$ and interior $j > 0$ via $\mathrm{prevB} = b_{j-1}$):
     $$\Delta \mathrm{HV} = (a_j - a_{\mathrm{new}})(\mathrm{prevB} - b_j) + (\mathrm{nextX}_j - a_{\mathrm{new}})(b_j - b_{\mathrm{new}}),$$
     which is strictly positive under any weak improvement with at least one strict coordinate.
   - Inserting a new non-dominated point $(a^*, b^*)$ between $a_j$ and $\mathrm{nextX}_j$ ($b^* < b_j$) increases $\mathrm{HV}$ by the exact rectangle area $(\mathrm{nextX}_j - a^*)(b_j - b^*) > 0$.

4. **Weighted Centroid Pythagorean Optimality & Isometric-Subgroup Superposition RMSD Metric (`centroid_and_rmsd_triangle`):**
   In **any** real inner product space $E$, for probability weights $w_i \ge 0$, $\sum_i w_i = 1$, and any subgroup $G \le (E \simeq_{\ell_i} E)$ of linear isometries (covering both $O(d)$ and $SO(d)$):
   - $\mathrm{RMSD}_w(X, Y + t)^2 = \mathrm{RMSD}_w(X_{\mathrm{cen}}, Y_{\mathrm{cen}})^2 + \|t - (\bar{X} - \bar{Y})\|^2$ for all $t \in E$.
   - Coordinate $\mathrm{RMSD}_w$ satisfies the Minkowski triangle inequality.
   - Optimal superposition $d_G(X, Y) = \inf_{R \in G} \mathrm{RMSD}_w(X, R \cdot Y)$ is non-negative, symmetric, and satisfies the exact triangle inequality $d_G(X, Z) \le d_G(X, Y) + d_G(Y, Z)$.

5. **Deterministic Sharp $\sqrt{2}$ dRMSD Ceiling, Exact Finite-$N$ Scaling & 3D Chiral Blindness (`drmsd_sqrt2_and_chiral_gap`):**
   - **Exact pairwise displacement identity & sharp $\sqrt{2}$ ceiling:** In any real inner product space $E$ with any probability weights $w$,
     $$\mathrm{dRMSD}_w(X, Y)^2 \le \sum_{i,j} w_i w_j \|(X_i - Y_i) - (X_j - Y_j)\|^2 = 2\,\mathrm{RMSD}_w(X, Y)^2 - 2\|\bar{X} - \bar{Y}\|^2,$$
     tightening the textbook Young-inequality factor $2$ to the **universal deterministic sharp constant $\sqrt{2}$**:
     $$\mathrm{dRMSD}_w(X, Y) \le \sqrt{2}\, d_G(X_{\mathrm{cen}}, Y_{\mathrm{cen}}) \le \sqrt{2}\,\mathrm{RMSD}_w(X, Y).$$
   - **Exact off-diagonal reconciliation:** For uniform off-diagonal normalization ($N \ge 2$), $\mathrm{dRMSD}_{\mathrm{offdiag}}(X, Y)^2 \le \frac{2N}{N-1}\,\mathrm{RMSD}(X_{\mathrm{cen}}, Y_{\mathrm{cen}})^2$, interpolating strictly from $2$ at $N = 2$ down to $\sqrt{2}$ as $N \to \infty$.
   - **Exact even-$N$ attainment:** For every $N = 2k$ ($k \ge 1$), the 1D witness $X_i = 0$ ($i < k$), $2$ ($i \ge k$) and $Y_i = 1$ attains exact equality for both all-pairs ($\sqrt{2}$) and off-diagonal ($\sqrt{2N/(N-1)}$) bounds.
   - **Exact 3D chiral blindness via elementary $SO(3)$ algebra:** For every $R \in SO(3)$ ($R^\top R = I_3, \det R = 1$), the adjugate identity $R^\top = \mathrm{adj}(R)$ yields
     $$(R_{11} + R_{22})^2 + (R_{12} - R_{21})^2 = (1 + R_{00})^2 \implies \mathrm{tr}(R) \ge -1.$$
     On the centered regular tetrahedron $X = r\{(\pm 1, \pm 1, \pm 1) \text{ with even minus count}\}$ and its mirror $Y = -X$, $\mathrm{dRMSD}(X, Y) = 0$ identically, whereas for every $R \in SO(3)$ and $t \in \mathbb{R}^3$,
     $$\mathrm{RMSD}(X, R Y + t)^2 = \bigl(6 + 2\,\mathrm{tr}(R)\bigr) r^2 + \|t\|^2 \ge 4 r^2 \implies d_{SO(3)}(X, Y) = 2r,$$
     attained at $R_0 = \mathrm{diag}(1, -1, -1), t = 0$.

## Verification

- **Lean 4.34.1 / Mathlib:** All five theorems are formally verified in [`Formal/Geometry/ParetoRMSD.lean`](../../formal/Formal/Geometry/ParetoRMSD.lean) and audited in [`FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
- **Exact rational & floating-point certificates:** Implemented in [`solved/pareto_procrustes.py`](../../solved/pareto_procrustes.py) and tested in [`tests/test_pareto_procrustes.py`](../../tests/test_pareto_procrustes.py).
