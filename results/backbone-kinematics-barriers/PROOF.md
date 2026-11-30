# Discrete Kinematic Chain Reachability, Loop Closure, and Fenchel Curvature Rigidity

## 1. Statement of the Problem

Piecewise-linear chains with constrained bond lengths and bond angles govern inverse kinematics in molecular backbones and articulated robotics. We prove five exact geometric barriers in arbitrary real inner-product spaces:

1. **Chain Reachability Annulus:** For any $n$-link chain $v_1, \dots, v_n$ in a seminormed group with fixed bond lengths $b_i = \|v_i\|$, the end-to-end span $R = \|\sum_{i=1}^n v_i\|$ obeys
   $$\max_{1 \le k \le n}\!\left(2 b_k - \sum_{i=1}^n b_i\right) \le R \le \sum_{i=1}^n b_i.$$
   In particular, a closed loop ($R = 0$) is impossible whenever any link exceeds half the perimeter.
2. **Two-Link Cosine Closure:** For $b_1, b_2 > 0$ and $R \ge 0$, there exists an interior angle $\theta \in [0, \pi]$ satisfying $R^2 = b_1^2 + b_2^2 - 2 b_1 b_2 \cos\theta$ if and only if $|b_1 - b_2| \le R \le b_1 + b_2$.
3. **Three-Bond Fixed-Angle Dihedral Span:** For bond lengths $b_1, b_2, b_3 \ge 0$ and turning angles $\theta_1, \theta_2 \in [0, \pi]$, the squared end-to-end span under central dihedral rotation $\phi$ satisfies $R^2(\phi) = A - B \cos\phi$ with $B = 2 b_1 b_3 \sin\theta_1 \sin\theta_2 \ge 0$, attaining its global minimum at cis ($\phi = 0$) and global maximum at trans ($\phi = \pi$).
4. **Discrete Fenchel Total-Turning-Angle Theorem (Dimension-Free):** For any closed polygonal loop of $n \ge 2$ segments in any real inner-product space with positive lengths $b_i > 0$, unit tangents $\|u_i\| = 1$, and closure $\sum_{i=0}^{n-1} b_i u_i = 0$, the total geodesic turning angle satisfies
   $$\sum_{i=0}^{n-1} \arccos\langle u_i, u_{(i+1)\bmod n}\rangle \ge 2\pi.$$
5. **Dihedral Torsion Lever-Arm Displacement Bound:** Rotating a downstream point $r = r_\parallel + r_\perp$ by angle $\Delta\phi$ about a unit bond axis yields exact chord displacement $\|r' - r\| = 2\|r_\perp\|\,|\sin(\Delta\phi/2)| \le \|r_\perp\|\,|\Delta\phi|$.

## 2. Proofs

### 2.1 Reachability, Two-Link Closure, and Three-Bond Span
The reachability annulus follows directly from the forward and reverse triangle inequalities on $v_k = (\sum_i v_i) - \sum_{i \ne k} v_i$. Two-link closure equivalence follows from $\cos([0, \pi]) = [-1, 1]$ and $\cos\theta = (b_1^2 + b_2^2 - R^2)/(2 b_1 b_2) \in [-1, 1] \iff (b_1 - b_2)^2 \le R^2 \le (b_1 + b_2)^2$. Expanding the 3-bond Euclidean norm in the central-bond frame and applying $\cos^2\phi + \sin^2\phi = 1$ isolates the unique $\phi$-dependent term $-2 b_1 b_3 \sin\theta_1 \sin\theta_2 \cos\phi$.

### 2.2 Dimension-Free Proof of Discrete Fenchel's Theorem
Let $\theta(a, b) = \arccos\langle a, b\rangle \in [0, \pi]$ on the unit sphere of an inner-product space $E$. Applying Cauchy–Schwarz to the orthogonal projections $a - \langle a, b\rangle b$ and $c - \langle c, b\rangle b$ establishes the spherical triangle inequality $\theta(a, c) \le \theta(a, b) + \theta(b, c)$. Suppose for contradiction that the total turning $L = \sum_{i=0}^{n-1} \theta(u_i, u_{i+1}) < 2\pi$. Let $S_k = \sum_{j < k} \theta(u_j, u_{j+1})$ and choose the largest $k < n$ with $S_k \le L/2 \le S_{k+1}$. Note that $\alpha = \theta(u_k, u_{k+1}) < \pi$, because $\alpha = \pi$ would force the complementary chain from $u_{k+1}$ to $u_k$ to have length $\ge \pi$, contradicting $L < 2\pi$.

Hence the spherical geodesic interpolant $p = \frac{\sin(\alpha - \delta)}{\sin\alpha} u_k + \frac{\sin\delta}{\sin\alpha} u_{k+1}$ (with $\delta = L/2 - S_k \in [0, \alpha]$, or $p = u_k$ when $\alpha = 0$) is a unit vector satisfying $\theta(u_k, p) = \delta$ and $\theta(p, u_{k+1}) = \alpha - \delta$. By the spherical triangle inequality along whichever half-loop contains $u_i$, every vertex satisfies $\theta(u_0, u_i) + \theta(u_i, p) \le L/2 < \pi$. Therefore
$$\langle u_i, u_0 + p\rangle = \cos\theta(u_0, u_i) + \cos\theta(u_i, p) = 2\cos\!\left(\frac{\theta_1 + \theta_2}{2}\right)\cos\!\left(\frac{\theta_1 - \theta_2}{2}\right) > 0$$
for every $i$, contradicting $0 = \langle \sum_i b_i u_i, u_0 + p\rangle = \sum_i b_i \langle u_i, u_0 + p\rangle > 0$.

### 2.3 Torsion Lever-Arm Displacement
With $e_\perp \perp r_\perp$ and $\|e_\perp\| = \|r_\perp\|$, expanding $\|(\cos\Delta\phi - 1) r_\perp + \sin\Delta\phi\, e_\perp\|^2$ via the half-angle identities gives $4\|r_\perp\|^2 \sin^2(\Delta\phi/2)$, whence $\|r' - r\| = 2\|r_\perp\||\sin(\Delta\phi/2)| \le \|r_\perp\||\Delta\phi|$.

## 3. Literature Context

The total-curvature theorem for closed space curves is due to Fenchel (1929, *Math. Ann.* 101:238–252, [doi:10.1007/BF01454836](https://doi.org/10.1007/BF01454836)), with polygonal/geodesic generalizations by Milnor (1950, *Ann. Math.* 52:248–257) and Horn (1971). Analytical kinematic loop closure for fixed-bond-length, fixed-bond-angle molecular chains is developed in Coutsias, Seok, Jacobson, and Dill (2004, *J. Comput. Chem.* 25:510–528, [doi:10.1002/jcc.10416](https://doi.org/10.1002/jcc.10416)).
