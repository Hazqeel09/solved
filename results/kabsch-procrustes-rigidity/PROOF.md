# Kabsch–Umeyama Procrustes Rigidity, SO(3) Chiral 4σ_min Gap, and Centroid Separation

## 1. Statement of the Problem

Optimal rigid-body superposition of 3D point clouds under proper rotations $\mathrm{SO}(3)$ versus improper reflections $O(3)$ is governed by five exact algebraic and geometric theorems:

1. **Exact Kabsch Trace-Maximization Equivalence:** For any orthogonal matrix $R \in O(d)$ ($R^\top R = I$),
   $$\sum_{i=1}^N \|R x_i - y_i\|_2^2 = \sum_{i=1}^N \|x_i\|_2^2 + \sum_{i=1}^N \|y_i\|_2^2 - 2\sum_{i=1}^N \langle R x_i, y_i\rangle.$$
2. **Von Neumann Orthogonal Diagonal Trace Ceiling:** For any $Q \in O(d)$ and nonnegative singular values $\sigma_i \ge 0$, every diagonal entry satisfies $|Q_{ii}| \le 1$ and $\sum_{i=1}^d \sigma_i Q_{ii} \le \sum_{i=1}^d \sigma_i$, attained at $Q = I$.
3. **Kabsch–Umeyama $\mathrm{SO}(3)$ Chiral Reflection $4\sigma_{\min}$ Gap:** For EVERY proper 3D rotation $Q \in \mathrm{SO}(3)$ ($Q^\top Q = Q Q^\top = I$, $\det Q = 1$) and sorted singular values $\sigma_1 \ge \sigma_2 \ge \sigma_3 \ge 0$:
   - Exact algebraic trace identity: $(1 - Q_{00} - Q_{11} + Q_{22})(1 + \operatorname{tr} Q) = (Q_{10} - Q_{01})^2$;
   - Universal proper-rotation bound: $Q_{00} + Q_{11} - Q_{22} \le 1$;
   - Chiral trace ceiling: $\sigma_1 Q_{00} + \sigma_2 Q_{11} - \sigma_3 Q_{22} \le \sigma_1 + \sigma_2 - \sigma_3$, establishing the exact $4\sigma_3$ squared-error gap between improper $O(3)$ and proper $\mathrm{SO}(3)$ alignments.
4. **Rigid Alignment Perturbation Stability:** For any linear isometry $R$, coordinate perturbations $\|x' - x\| \le \varepsilon_x$ and $\|y' - y\| \le \varepsilon_y$ shift aligned distance by at most $\varepsilon_x + \varepsilon_y$.
5. **Exact Translation–Rotation Centroid Pythagorean Decoupling:** For $N \ge 1$ point pairs with centroids $\bar{x}, \bar{y}$, any linear map $R$, and any translation $t$,
   $$\sum_{i=1}^N \|R x_i + t - y_i\|^2 = \sum_{i=1}^N \|R(x_i - \bar{x}) - (y_i - \bar{y})\|^2 + N \|t - (\bar{y} - R\bar{x})\|^2.$$

## 2. Proofs

Theorem 1 uses $\|R x_i\|_2^2 = \|x_i\|_2^2$. Theorem 2 extracts $Q_{ii}^2 \le \sum_k Q_{ki}^2 = 1$. Theorem 3 uses the adjugate identity $\operatorname{adj}(Q) = Q^\top$ (since $\det Q = 1$) to read off all three diagonal cofactors $Q_{ii} = Q_{jj} Q_{kk} - Q_{jk} Q_{kj}$, yielding the three exact polynomial identities $(1 - Q_{00} - Q_{11} + Q_{22})(1 + \operatorname{tr} Q) = (Q_{10} - Q_{01})^2$ and cyclic permutations; summing them forces $1 + \operatorname{tr} Q \ge 0$, which forces $Q_{00} + Q_{11} - Q_{22} \le 1$, and Abel summation on $\sigma_1 \ge \sigma_2 \ge \sigma_3 \ge 0$ completes the bound without eigenvalues or quaternions. Theorem 4 uses the reverse triangle inequality, and Theorem 5 cancels the centered cross term.

## 3. Literature Context

Optimal proper-rotation point-cloud superposition and reflection correction were established by Kabsch (1976, *Acta Cryst.* A32:922–923, [doi:10.1107/S0567739476001873](https://doi.org/10.1107/S0567739476001873)) and Umeyama (1991, *IEEE TPAMI* 13(4):376–380, [doi:10.1109/34.88573](https://doi.org/10.1109/34.88573)).
