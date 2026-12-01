# Steric Packing, Excluded-Volume Radius Floors, Lennard-Jones Geometry, and Rankin Coordination Ceilings

## 1. Statement of the Problem

Physical validity of 3D atomic and hard-sphere configurations requires non-overlapping clearance constraints that impose exact global geometry, energetics, repair-cost, and local coordination bounds. We prove five exact theorems:

1. **Clash-Free Radius-of-Gyration Lower Floor & Centroid Identity:** For any $N \ge 1$ points $x_1, \dots, x_N$ in a real inner product space with centroid $\bar{x} = \frac{1}{N}\sum_i x_i$, the squared radius of gyration obeys
   $$R_g^2 = \frac{1}{N}\sum_{i=1}^N \|x_i - \bar{x}\|^2 = \frac{1}{2 N^2}\sum_{i=1}^N \sum_{j=1}^N \|x_i - x_j\|^2.$$
   If every distinct pair satisfies $\|x_i - x_j\| \ge d_{\min} \ge 0$, then $R_g^2 \ge \frac{N - 1}{2 N} d_{\min}^2$ (attained sharply by a regular $(N - 1)$-simplex).
2. **Excluded-Volume Packing Radius Wall:** If $N$ disjoint $d$-dimensional balls of radius $r > 0$ ($d \ge 1$) lie inside an enclosing ball of radius $R + r$ ($R \ge 0$), so $N r^d \le (R + r)^d$, then the center-enclosing radius obeys $R \ge r (N^{1/d} - 1)$.
3. **Lennard-Jones 12–6 Global Minimum & Steric Wall:** For $\varepsilon, \sigma, r > 0$, the potential $V_{\mathrm{LJ}}(r) = 4\varepsilon\bigl((\sigma/r)^{12} - (\sigma/r)^6\bigr)$ satisfies $V_{\mathrm{LJ}}(r) \ge -\varepsilon$ globally with equality if and only if $r^6 = 2\sigma^6$, vanishes at $r = \sigma$, and is strictly positive for all $0 < r < \sigma$.
4. **Steric Clash Repair Minimal Squared Displacement:** If two centers overlap by $\delta > 0$ ($\|x_1 - x_2\| = d_{\min} - \delta$), every clash-free repair $(y_1, y_2)$ with $\|y_1 - y_2\| \ge d_{\min}$ incurs minimal squared displacement
   $$\|y_1 - x_1\|^2 + \|y_2 - x_2\|^2 \ge \frac{\delta^2}{2},$$
   attained sharply by symmetric half-overlap separation along the inter-center axis.
5. **Spherical Coordination Angle Bound & Rankin Packing Ceiling:** Two points on a sphere of radius $R > 0$ separated by at least $d_{\min}$ obey $\langle u_1, u_2\rangle / R^2 \le 1 - d_{\min}^2 / (2 R^2)$. Moreover, any $M$ unit vectors in a real inner product space whose distinct pairwise inner products are at most $-\alpha < 0$ obey Rankin's bound $M \le 1 + 1/\alpha$.

## 2. Proofs

Theorem 1 shifts to $y_i = x_i - \bar{x}$ (with $\sum y_i = 0$), expands $\|y_i - y_j\|^2 = \|y_i\|^2 - 2\langle y_i, y_j\rangle + \|y_j\|^2$ to cancel cross terms, and bounds each of the $N(N - 1)$ off-diagonal squared distances below by $d_{\min}^2$. Theorem 2 divides by $r^d$ and applies the monotone map $t \mapsto t^{1/d}$. Theorem 3 completes the square $V_{\mathrm{LJ}}(r) + \varepsilon = 4\varepsilon\bigl((\sigma/r)^6 - 1/2\bigr)^2 \ge 0$. Theorem 4 applies the triangle inequality to $y_1 - y_2 = (y_1 - x_1) + (x_1 - x_2) + (x_2 - y_2)$ to get $\delta \le \|y_1 - x_1\| + \|y_2 - x_2\|$, followed by $(a + b)^2 \le 2(a^2 + b^2)$. Theorem 5(a) expands $\|u_1 - u_2\|^2 = 2 R^2 - 2\langle u_1, u_2\rangle$, while Theorem 5(b) expands $0 \le \|\sum_{i=1}^M e_i\|^2 \le M + M(M - 1)(-\alpha)$.

## 3. Literature Context

The 12–6 intermolecular potential was formulated by Lennard-Jones (1924, *Proc. R. Soc. Lond. A* 106:463–477, [doi:10.1098/rspa.1924.0082](https://doi.org/10.1098/rspa.1924.0082)). Spherical cap packing and the obtuse-angle simplex bound were proved by Rankin (1955, *Proc. Glasgow Math. Assoc.* 2:139–144, [doi:10.1017/S2040618500033219](https://doi.org/10.1017/S2040618500033219)).
