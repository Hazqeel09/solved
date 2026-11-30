# Euclidean Distance Matrix Realizability, Metric Repair, and Sharp TM-Score–RMSD Geometry

## Problem Statement and Prior Literature

Reconstructing 3D molecular coordinates from noisy predicted pairwise distance matrices and comparing structural similarity scores (RMSD vs. length-normalized TM-score) are governed by exact Euclidean distance geometry and convex-analytic envelopes.

Primary foundations in the literature include:
- **Euclidean distance matrix (EDM) Gram characterization:** Schoenberg (1935), *Remarks to Maurice Fréchet's Article "Sur la définition axiomatique d'une classe d'espaces vectoriels distanciés applicables vectoriellement sur l'espace de Hilbert"*, Ann. Math. 36(3):724–732 ([DOI:10.2307/1968654](https://doi.org/10.2307/1968654)).
- **Length-normalized structural template scoring (TM-score):** Zhang and Skolnick (2004), *Scoring function for automated assessment of protein structure template quality*, Proteins 57(4):702–710 ([DOI:10.1002/prot.20264](https://doi.org/10.1002/prot.20264)).

### What Is Proved Here (Exact Geometric Obstructions and Sharp Two-Sided Envelopes)

Every claim below is machine-checked from first principles in Lean 4.34.1 / Mathlib with zero `sorry`s and standard axioms only (`[propext, Classical.choice, Quot.sound]`):

1. **Exact Schoenberg–Young–Householder Centered-Gram Reconstruction (`schoenberg_gram_psd`):**
   In any real inner product space $E$, for $x : \mathrm{Fin}\,n \to E$ ($n \ge 1$) with squared distance matrix $D_{ij} = \|x_i - x_j\|^2$ and centered points $y_i = x_i - \bar{x}$:
   - Exact negative-type identity: $\sum_{i,j} v_i v_j D_{ij} = -2\|\sum_i v_i x_i\|^2 \le 0$ for all $\sum_i v_i = 0$.
   - Exact Gram PSD identity: $\sum_{i,j} v_i v_j \langle y_i, y_j \rangle = \|\sum_i v_i y_i\|^2 \ge 0$.
   - Exact double-centering reconstruction: $\langle y_i, y_j \rangle = -\frac{1}{2}(D_{ij} - D_{i\cdot} - D_{\cdot j} + D_{\cdot\cdot})$.
   - Exact pairwise trace identity: $\sum_{i,j} D_{ij} = 2 n \sum_i \|y_i\|^2$.

2. **Exact 3-Point Metric Triangle-Violation Minimum Repair Floor (`triangle_repair_floor`):**
   Whenever a predicted triple violates the triangle inequality with deficit $\delta = d_{13} - d_{12} - d_{23} > 0$, **every** triangle-consistent repair $(\tilde{d}_{12}, \tilde{d}_{23}, \tilde{d}_{13})$ satisfies $\|\tilde{d} - d\|_2^2 \ge \delta^2/3$ and $\|\tilde{d} - d\|_\infty \ge \delta/3$, with simultaneous equality attained by $(d_{12} + \delta/3, d_{23} + \delta/3, d_{13} - \delta/3)$.

3. **Exact Regular-Simplex Dimension Obstruction & Radius Ceiling (`simplex_dimension_wall`):**
   No $d + 2$ points in $\mathbb{R}^d$ can all lie at equal positive distance $a > 0$ (proved via linear dependence of $d + 1$ shifted simplex edges and positive-definiteness of their Gram matrix $\frac{a^2}{2}(I + \mathbf{1}\mathbf{1}^\top)$). Moreover, in any real inner product space, $n \ge 2$ points of norm $\le R$ obey $\frac{1}{n(n-1)}\sum_{i \neq j}\|x_i - x_j\|^2 \le \frac{2n}{n-1} R^2$.

4. **Sharp Two-Sided TM-Score vs. RMSD Envelope & Outlier-Blindness Law (`tm_score_rmsd_envelope`):**
   For any $L \ge 1$, scale $d_0 > 0$, and distances $d_1, \dots, d_L \ge 0$ with $\mathrm{RMSD}^2 = \frac{1}{L}\sum d_i^2$ and $\mathrm{TM} = \frac{1}{L}\sum (1 + (d_i/d_0)^2)^{-1}$:
   $$\frac{1}{1 + \mathrm{RMSD}^2 / d_0^2} \;\le\; \mathrm{TM} \;\le\; 1 - \frac{1}{L} + \frac{1}{L\bigl(1 + L \cdot \mathrm{RMSD}^2 / d_0^2\bigr)}.$$
   The lower bound is attained **if and only if** all $d_i$ are equal; the upper bound is attained by the explicit single-outlier profile $d_0 = \sqrt{L}\,r, d_{i>0} = 0$, proving exact outlier blindness ($\mathrm{TM} > 1 - 1/L$ for arbitrarily large RMSD).

5. **Radius-of-Gyration Superposition Floor (`rg_superposition_floor`):**
   In any real inner product space with nonnegative weights $w_i$, every linear isometry $R$ satisfies
   $$|R_g(X) - R_g(Y)| \le \sqrt{\sum_i w_i \|X_i - R Y_i\|^2}.$$

## Verification

- **Lean 4.34.1 / Mathlib:** All five theorems are formally verified in [`Formal/Geometry/DistGeom.lean`](../../formal/Formal/Geometry/DistGeom.lean) and audited in [`FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
- **Exact rational certificates & unit tests:** Implemented in [`solved/distance_geometry.py`](../../solved/distance_geometry.py) and tested in [`tests/test_distance_geometry.py`](../../tests/test_distance_geometry.py).
