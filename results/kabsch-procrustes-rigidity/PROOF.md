# Kabsch–Umeyama Procrustes alignment: trace form, O(3) versus SO(3) optima, centroid decoupling

## Setting

- Point clouds $x_1,\dots,x_N$ and $y_1,\dots,y_N$ in $\mathbb{R}^d$ ($d = 3$ where stated), cross-covariance $A = \sum_i x_i y_i^\top$.
- The objective is $E(R, t) = \sum_i \|R x_i + t - y_i\|^2$. $O(d) = \{R : R^\top R = I\}$ and $\mathrm{SO}(3) = \{R \in O(3) : \det R = 1\}$.
- Result 6 takes a singular value decomposition $A = U\,\mathrm{diag}(\sigma_1,\sigma_2,\sigma_3)\,V^\top$ with $U, V \in O(3)$ and $\sigma_1 \ge \sigma_2 \ge \sigma_3 \ge 0$ as a **hypothesis**. The existence of the SVD is standard and is not formalized. The case $\det U \det V = -1$ is the case where the unconstrained optimiser is a reflection (for $\sigma_3 > 0$ it is exactly $\det A < 0$).
- Results 4 and 5 are stated in a real inner product space. Result 1 and 2 use real matrices.
- There are no modelling assumptions.

## Results

1. (Kabsch 1976, §2.) For $R \in O(d)$: $\sum_i \|R x_i - y_i\|^2 = \sum_i\|x_i\|^2 + \sum_i\|y_i\|^2 - 2\sum_i \langle R x_i, y_i\rangle$. Lean: `Formal.Geometry.KabschRigid.kabsch_trace_equiv`.
2. (Special case of von Neumann's trace inequality, J. von Neumann 1937.) For $Q \in O(d)$ and $\sigma_i \ge 0$: $|Q_{ii}| \le 1$ and $\sum_i \sigma_i Q_{ii} \le \sum_i\sigma_i$, with equality at $Q = I$. Lean: `ortho_diag_trace_cap`, `ortho_diag_trace_attained`.
3. (Lemma behind Kabsch 1976/1978 and Umeyama 1991 (the correction $S = \mathrm{diag}(1,1,\det(UV^\top))$ of the reflection).) For every $Q \in \mathrm{SO}(3)$: (a) $(1 - Q_{00} - Q_{11} + Q_{22})(1 + \operatorname{tr} Q) = (Q_{10} - Q_{01})^2$; (b) $Q_{00} + Q_{11} - Q_{22} \le 1$; (c) for $\sigma_1 \ge \sigma_2 \ge \sigma_3 \ge 0$: $\sigma_1 Q_{00} + \sigma_2 Q_{11} - \sigma_3 Q_{22} \le \sigma_1 + \sigma_2 - \sigma_3$, with equality at $Q = I$. Lean: `so3_chiral_trace_cap`, `so3_chiral_trace_cap_attained`. This theorem was previously named `so3_chiral_4sigma_gap`; it is only the cap and does not itself contain a gap statement.
4. (Elementary.) For a linear isometry $R$, $\|x' - x\| \le \varepsilon_x$ and $\|y' - y\| \le \varepsilon_y$ give $\bigl|\|R x' - y'\| - \|R x - y\|\bigr| \le \varepsilon_x + \varepsilon_y$. Lean: `rigid_perturb_rmsd_lip`.
5. (Kabsch 1976; Umeyama 1991: optimal translation $t^* = \bar y - R\bar x$.) For $N \ge 1$, any linear $R$ and any $t$: $\sum_i\|R x_i + t - y_i\|^2 = \sum_i \|R(x_i - \bar x) - (y_i - \bar y)\|^2 + N\|t - (\bar y - R\bar x)\|^2$. Lean: `centroid_opt_decomp`.
6. (**The O(3) versus SO(3) gap**; Kabsch 1976/1978 and Umeyama 1991.) Let $A = U\,\mathrm{diag}(\sigma)V^\top$ as in Setting with $\det U\det V = -1$. Then
   - (a) every $R \in O(3)$ has $\operatorname{tr}(RA) \le \sigma_1 + \sigma_2 + \sigma_3$;
   - (b) $R^\circ = VU^\top$ is orthogonal, $\det R^\circ = -1$, and attains $\sigma_1+\sigma_2+\sigma_3$;
   - (c) every $R \in \mathrm{SO}(3)$ has $\operatorname{tr}(RA) \le \sigma_1 + \sigma_2 - \sigma_3$;
   - (d) $R^* = V\,\mathrm{diag}(1,1,-1)\,U^\top$ is a rotation and attains $\sigma_1+\sigma_2-\sigma_3$.

   So the optimal traces over $O(3)$ and $\mathrm{SO}(3)$ differ by exactly $2\sigma_3$, and by Result 1 the optimal squared errors differ by exactly $4\sigma_3$. Lean: `kabsch_so3_o3_trace_gap` and `kabsch_so3_o3_sqerr_gap` (the latter: with $A = \sum_i x_i y_i^\top$, $R^\circ$ minimises $\sum_i\|Rx_i - y_i\|^2$ over $O(3)$, $R^*$ minimises it over $\mathrm{SO}(3)$, and the difference of the two minima is $4\sigma_3$). Uniqueness of the optimisers is **not** claimed.

## Proofs

1. Expand $\|R x_i - y_i\|^2 = \|R x_i\|^2 - 2\langle R x_i, y_i\rangle + \|y_i\|^2$ and use $\|R x_i\| = \|x_i\|$ because $R^\top R = I$.
2. The $i$-th column of $Q$ has unit norm, so $Q_{ii}^2 \le \sum_k Q_{ki}^2 = 1$. Then $\sigma_i Q_{ii} \le \sigma_i$ since $\sigma_i \ge 0$; sum over $i$. At $Q = I$ equality holds termwise.
3. $Q^{-1} = Q^\top$ and $\det Q = 1$ give $\operatorname{adj} Q = Q^\top$, so each diagonal entry equals its cofactor, e.g. $Q_{22} = Q_{00}Q_{11} - Q_{01}Q_{10}$. Combining these with the unit row/column norms gives (a) and its two cyclic versions by `linear_combination`. Summing the three versions gives $(3 - \operatorname{tr}Q)(1 + \operatorname{tr}Q) \ge 0$; since $\operatorname{tr} Q \le 3$ (each $Q_{ii} \le 1$), this forces $1 + \operatorname{tr} Q \ge 0$. If $1 + \operatorname{tr} Q = 0$ then $Q_{22} \ge -1$ gives (b); otherwise (a) gives $1 - Q_{00} - Q_{11} + Q_{22} \ge 0$, which is (b). For (c) write $\sigma_1 Q_{00} + \sigma_2 Q_{11} - \sigma_3 Q_{22} = (\sigma_1-\sigma_2)Q_{00} + (\sigma_2-\sigma_3)(Q_{00}+Q_{11}) + \sigma_3(Q_{00}+Q_{11}-Q_{22})$ and bound each bracket by $1$, $2$, $1$.
4. $\|(Rx'-y') - (Rx - y)\| = \|R(x'-x) - (y'-y)\| \le \|x'-x\| + \|y'-y\|$, and the reverse triangle inequality.
5. Put $d_i = R(x_i - \bar x) - (y_i - \bar y)$ and $c = t - (\bar y - R\bar x)$. Then $Rx_i + t - y_i = d_i + c$, $\sum_i d_i = 0$, so the cross term vanishes.
6. For $R \in O(3)$ put $Q = V^\top R U \in O(3)$. By cyclicity of the trace, $\operatorname{tr}(RA) = \operatorname{tr}(\mathrm{diag}(\sigma)\,V^\top R U) = \sum_i \sigma_i Q_{ii}$. (a) is Result 2. (b): $R^\circ = VU^\top$ gives $Q = I$, and $\det R^\circ = \det V\det U = -1$. (c): if $\det R = 1$ then $\det Q = \det V \det R \det U = -1$; hence $Q' = Q\,\mathrm{diag}(1,1,-1) \in \mathrm{SO}(3)$, with $Q'_{00} = Q_{00}$, $Q'_{11} = Q_{11}$, $Q'_{22} = -Q_{22}$. Result 3(c) applied to $Q'$ is exactly $\sigma_1Q_{00} + \sigma_2Q_{11} + \sigma_3Q_{22} \le \sigma_1+\sigma_2-\sigma_3$. (d): $\det R^* = \det V\cdot(-1)\cdot\det U = 1$, $R^*$ is orthogonal, and $Q = \mathrm{diag}(1,1,-1)$ has trace $\sigma_1+\sigma_2-\sigma_3$. For the squared-error form, $\sum_i\langle Rx_i,y_i\rangle = \operatorname{tr}(R\sum_i x_iy_i^\top)$ and Result 1.

## Novelty and prior work

**Known.** Results 1, 5 and 6 (as a statement about the optimal alignments) are the content of Kabsch (1976, 1978) and Umeyama (1991); Result 2 is a case of von Neumann's trace inequality; Result 4 is elementary. What this entry adds is a machine-checked proof of these statements in Lean/Mathlib, in particular the explicit two-sided statement with attainment in Result 6, and a cofactor-based proof of Result 3 that uses neither eigenvalues nor quaternions. No claim of new mathematics is made.

Search record (2026-12-06): Mathlib sources (grep for `Procrustes`, `Kabsch`, `Umeyama`): no hits. Lean packages in this repository's `formal/.lake`: no hits. No further literature search was run, since every result is a known textbook or primary-literature statement.

## Verification

- Lean: `formal/Formal/Geometry/KabschRigid.lean`, see FORMALIZATION.md.
- Python (`solved/kabsch_rigid.py`, `tests/test_kabsch_rigid.py`, exact `Fraction` arithmetic): the squared-error expansion and centroid decomposition on explicit rational data; the SO(3) identity and bound on every distinct rational rotation generated by integer quaternions with entries in $[-2, 2]$; for explicit $U, V$ and $\sigma$, the optimisers $R^\circ$, $R^*$ built from the SVD attain $\sigma_1+\sigma_2+\sigma_3$ and $\sigma_1+\sigma_2-\sigma_3$ in trace, and a brute-force search over the rational rotation grid (and its negatives) never exceeds them; the squared error difference is $4\sigma_3$ on explicit point clouds; fixed-seed randomised instances; degenerate cases ($\sigma_3 = 0$, repeated $\sigma$, $\det U\det V = +1$); invalid input. The grid search is a finite sanity check, not a proof of optimality.

## Scope and limitations

- The SVD is a hypothesis of Result 6; the existence of an SVD with $\sigma$ sorted is not formalized. The $\det U\det V = +1$ case is not a Lean theorem.
- The case $\det U\det V = +1$ (the unconstrained optimiser $VU^\top$ is already a rotation, so there is no gap) is checked numerically in the tests but is **not** a Lean theorem or a result of this entry.
- Uniqueness of the optimal rotation is not claimed (it requires $\sigma_2 > \sigma_3$ or similar conditions).
- Only $d = 3$ for Results 3 and 6; Results 1, 2 hold for all $d$.
- No statement about noisy data, outliers, or scale (Umeyama's similarity transform) is made.

## References

- W. Kabsch, "A solution for the best rotation to relate two sets of vectors", *Acta Cryst.* A32 (1976) 922–923, doi:10.1107/S0567739476001873.
- W. Kabsch, "A discussion of the solution for the best rotation to relate two sets of vectors", *Acta Cryst.* A34 (1978) 827–828, doi:10.1107/S0567739478001680.
- S. Umeyama, "Least-squares estimation of transformation parameters between two point patterns", *IEEE TPAMI* 13(4) (1991) 376–380, doi:10.1109/34.88573.
