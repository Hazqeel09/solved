# Spectral Graph Laplacian, Easy and Hard Cheeger Bounds, and Edge-Weight Monotonicity

## 1. Statement of the Problem

Weighted contact graphs, message-passing networks, and spectral clustering rely on the combinatorial and normalized graph Laplacians to govern global connectivity, bipartiteness, and bottleneck cuts. We prove five exact algebraic theorems for symmetric nonnegative weighted graphs $w_{ij} = w_{ji} \ge 0$ with vertex degrees $d_i = \sum_j w_{ij}$:

1. **Laplacian Quadratic Form Identity & PSD Rigidity:** For every vector $x \in \mathbb{R}^n$,
   $$\sum_{i=1}^n x_i \sum_{j=1}^n w_{ij}(x_i - x_j) = \frac{1}{2}\sum_{i,j=1}^n w_{ij}(x_i - x_j)^2 =: \mathcal{E}_w(x) \ge 0,$$
   with $\mathcal{E}_w(x) = 0$ if and only if $x_i = x_j$ across every edge with $w_{ij} > 0$.
2. **Easy Cheeger Cut Upper Bound:** For any cut $S \subset V$ with positive volumes $\mathrm{vol}(S) = \sum_{i \in S} d_i > 0$ and $\mathrm{vol}(S^c) = \sum_{i \in S^c} d_i > 0$, the degree-centered indicator $x_S(i) = 1/\mathrm{vol}(S)$ ($i \in S$) and $-1/\mathrm{vol}(S^c)$ ($i \in S^c$) is orthogonal to the degree vector ($\sum_i d_i x_S(i) = 0$) and achieves
   $$\frac{\mathcal{E}_w(x_S)}{\sum_i d_i x_S(i)^2} = \mathrm{cut}(S)\Bigl(\frac{1}{\mathrm{vol}(S)} + \frac{1}{\mathrm{vol}(S^c)}\Bigr) \le 2\,\frac{\mathrm{cut}(S)}{\min(\mathrm{vol}(S), \mathrm{vol}(S^c))}.$$
3. **Normalized Laplacian Spectral Ceiling $\lambda_{\max} \le 2$ & Bipartite Rigidity:** For every vector $x \in \mathbb{R}^n$,
   $$\mathcal{E}_w(x) \le 2\sum_{i=1}^n d_i x_i^2,$$
   with exact gap $2\sum_i d_i x_i^2 - \mathcal{E}_w(x) = \frac{1}{2}\sum_{i,j} w_{ij}(x_i + x_j)^2 \ge 0$, attaining equality if and only if $x_i + x_j = 0$ on every positive-weight edge.
4. **Rayleigh Edge-Weight Monotonicity:** Strengthening edge weights ($w'_{ij} \ge w_{ij}$) monotonically increases Laplacian energy $\mathcal{E}_w(x) \le \mathcal{E}_{w'}(x)$ for every $x$.
5. **Hard Cheeger Inequality via Discrete Coarea Sweep Cuts:** For any nonnegative nonincreasing vector $f_0 \ge f_1 \ge \dots \ge f_m = 0$ with $\sum_i d_i f_i^2 > 0$, if every prefix sweep cut $S_k = \{i : i \le k\}$ ($k < m$) has conductance $\mathrm{cut}(S_k)/\mathrm{vol}(S_k) \ge \phi \ge 0$, then
   $$\frac{\phi^2}{2} \le \frac{\mathcal{E}_w(f)}{\sum_i d_i f_i^2}.$$

## 2. Proofs

Theorem 1 symmetrizes the double sum via $w_{ij} = w_{ji}$. Theorem 2 splits all sums over $S$ and $S^c$, observing intra-set differences vanish and cross-cut terms cancel $\frac{1}{2} \cdot 2 = 1$. Theorem 3 uses the exact algebraic identity $2\sum_i d_i x_i^2 - \mathcal{E}_w(x) = \frac{1}{2}\sum_{i,j} w_{ij}(x_i + x_j)^2$. Theorem 4 is termwise monotonicity. Theorem 5 proves two discrete Abel coarea identities with gaps $g_k = f_k^2 - f_{k+1}^2 \ge 0$: $\sum_i d_i f_i^2 = \sum_k g_k \mathrm{vol}(S_k)$ and $\sum_{i < j} w_{ij}(f_i^2 - f_j^2) = \sum_k g_k \mathrm{cut}(S_k)$; combining with $\mathrm{cut}(S_k) \ge \phi\,\mathrm{vol}(S_k)$ gives $\phi \sum_i d_i f_i^2 \le \sum_{i < j} w_{ij}(f_i - f_j)(f_i + f_j)$, and Cauchy–Schwarz against $\sum_{i < j} w_{ij}(f_i - f_j)^2 = \mathcal{E}_w(f)$ and $\sum_{i < j} w_{ij}(f_i + f_j)^2 \le 2\sum_i d_i f_i^2$ yields $\phi^2/2 \le \mathcal{E}_w(f)/(\sum_i d_i f_i^2)$.

## 3. Literature Context

Discrete Cheeger inequalities connecting isoperimetric conductance and spectral gap were established by Alon and Milman (1985, *J. Comb. Theory Ser. B* 38(1):73–88, [doi:10.1016/0095-8956(85)90092-9](https://doi.org/10.1016/0095-8956(85)90092-9)) and systematized for the normalized Laplacian in Chung (1997, *Spectral Graph Theory*, AMS, [doi:10.1090/cbms/092](https://doi.org/10.1090/cbms/092)).
