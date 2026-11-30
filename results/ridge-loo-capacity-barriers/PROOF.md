# Ridge Optimality, Sherman–Morrison Inversion, OBS Pruning, and Rank-Capacity Floors

## 1. Statement of the Problem

Closed-form linear fitting, second-order weight pruning, and low-rank bottleneck diagnosis rely on exact quadratic and spectral identities. We prove five exact theorems:

1. **Ridge Normal-Equation Global Optimality:** For $X \in \mathbb{R}^{n \times p}$, $y \in \mathbb{R}^n$, and $\lambda \ge 0$, any $\hat{w}$ solving $X^\top(X\hat{w} - y) + \lambda\hat{w} = 0$ globally minimizes $J(w) = \|Xw - y\|_2^2 + \lambda\|w\|_2^2$ with exact quadratic excess
   $$J(w) - J(\hat{w}) = \|X(w - \hat{w})\|_2^2 + \lambda\|w - \hat{w}\|_2^2 \ge 0.$$
2. **Exact Sherman–Morrison Rank-One Matrix Inverse:** For invertible $A \in \mathbb{R}^{p \times p}$ ($A A^{-1} = A^{-1} A = I$), vectors $u, v \in \mathbb{R}^p$, and scalar $s$ with $\mathrm{denom} = 1 + s v^\top A^{-1} u \ne 0$, the exact two-sided inverse of $B = A + s u v^\top$ is
   $$B^{-1} = A^{-1} - \frac{s}{\mathrm{denom}} (A^{-1} u)(v^\top A^{-1}).$$
3. **Spectral Effective Degrees of Freedom & Shrinkage Monotonicity:** For Gram eigenvalues $s_j^2 \ge 0$ and penalties $0 < \lambda_1 \le \lambda_2$, the effective degrees of freedom $\mathrm{df}(\lambda) = \sum_{j=1}^p \frac{s_j^2}{s_j^2 + \lambda}$ obeys $0 \le \mathrm{df}(\lambda_2) \le \mathrm{df}(\lambda_1) \le p$, and the ridge coefficient norm obeys $\|\hat{w}(\lambda_2)\|_2^2 \le \|\hat{w}(\lambda_1)\|_2^2$.
4. **Optimal Brain Surgeon (OBS) Exact Pruning Loss:** For a symmetric positive-semidefinite Hessian $H$ with inverse $H^{-1}$ and $(H^{-1})_{qq} > 0$, minimizing $\frac{1}{2}\delta^\top H \delta$ subject to removing coordinate $q$ ($\delta_q = -w_q$) has the exact global minimizer $\delta^* = -\frac{w_q}{(H^{-1})_{qq}} H^{-1} e_q$ with minimum loss increase
   $$\Delta L^* = \frac{w_q^2}{2 (H^{-1})_{qq}}.$$
5. **Eckart–Young–Mirsky Frobenius Rank-Capacity Residual Floor:** For orthonormal singular directions $u_1, \dots, u_m$ in any real inner-product space with non-increasing singular values $\sigma_1 \ge \dots \ge \sigma_m \ge 0$ and any orthonormal basis $e_1, \dots, e_r$ of a rank-$r$ bottleneck subspace ($r \le m$), every approximation $\hat{y}_j \in \mathrm{span}(e_1, \dots, e_r)$ satisfies
   $$\sum_{j=r+1}^m \sigma_j^2 \le \sum_{j=1}^m \|\sigma_j u_j - \hat{y}_j\|^2.$$

## 2. Proofs

Theorems 1 and 4 expand the quadratic forms around $\hat{w}$ and $\delta^*$ respectively; the normal equations and $H \delta^* = (-w_q / (H^{-1})_{qq}) e_q$ kill the linear cross terms identically. Theorem 2 expands $B B^{-1}$ and $B^{-1} B$ via rank-one associativity, collapsing all outer-product terms via the scalar identity $s - \frac{s}{1 + s\alpha} - \frac{s^2 \alpha}{1 + s\alpha} = 0$. Theorem 3 applies coordinatewise monotonicity in $\lambda$. For Theorem 5, orthogonal projection onto $U = \mathrm{span}(e_1, \dots, e_r)$ gives $\|\sigma_j u_j - \hat{y}_j\|^2 \ge \sigma_j^2 (1 - p_j)$ where $p_j = \sum_{\ell=1}^r \langle u_j, e_\ell\rangle^2 \in [0, 1]$ by Bessel's inequality. Applying Bessel's inequality to each $e_\ell$ in the orthonormal system $\{u_j\}$ yields $\sum_{j=1}^m p_j \le r$, so $a_j = 1 - p_j \in [0, 1]$ obeys $\sum_{j=1}^m a_j \ge m - r$. Comparing $\sigma_j^2$ against the threshold $\sigma_{r+1}^2$ on $j \le r$ versus $j > r$ immediately yields $\sum_{j=1}^m \sigma_j^2 a_j \ge \sum_{j=r+1}^m \sigma_j^2$.

## 3. Literature Context

Ridge regression and generalized cross-validation effective degrees of freedom are treated in Golub, Heath, and Wahba (1979, *Technometrics* 21:215–223, [doi:10.1080/00401706.1979.10489751](https://doi.org/10.1080/00401706.1979.10489751)). The rank-one inverse formula is due to Sherman and Morrison (1950, *Ann. Math. Stat.* 21:124–127, [doi:10.1214/aoms/1177729893](https://doi.org/10.1214/aoms/1177729893)). Optimal Brain Surgeon second-order pruning was introduced by Hassibi and Stork (1993, *NeurIPS* 5:164–171), and best low-rank Frobenius approximation is the theorem of Eckart and Young (1936, *Psychometrika* 1:211–218, [doi:10.1007/BF02288367](https://doi.org/10.1007/BF02288367)).
