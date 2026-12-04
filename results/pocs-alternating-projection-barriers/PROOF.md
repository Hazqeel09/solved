# Alternating Convex Projections (POCS), Friedrichs Contraction, and Infeasible Limit-Cycle Gaps

## Problem Statement

Establish five exact Hilbert-space convex-projection and alternating-projection theorems:

1. **Fejér Monotonicity.** If $p = P_C x$ satisfies $\langle x - p, y - p\rangle \le 0$, then $\|p - y\|^2 + \|x - p\|^2 \le \|x - y\|^2$.
2. **Friedrichs-Angle Geometric Contraction.** Alternating projections with cosine angle $c \in [0, 1)$ obey $e_k \le c^{2k} e_0$, strictly contracting for $k > 0, e_0 > 0$.
3. **Infeasible Limit-Cycle Gap.** Disjoint sets separated by $\delta > 0$ enforce $\|a_k - b_k\| \ge \delta > 0$ for every alternating pair $(a_k, b_k)$.
4. **Firm Non-Expansiveness.** Mutual variational projection inequalities imply $\|p - q\|^2 \le \langle x - y, p - q\rangle$ and $\|p - q\| \le \|x - y\|$.
5. **Relaxed Projection Optimality.** For $\omega \in (0, 2)$, $\|x + \omega(p - x) - y\|^2 \le \|x - y\|^2 - \omega(2 - \omega)\|x - p\|^2$, with descent factor $\omega(2 - \omega) = 1 - (\omega - 1)^2 \le 1$ uniquely maximized at $\omega = 1$.

## Literature Context

- H. H. Bauschke and J. M. Borwein (1996), *On Projection Algorithms for Solving Convex Feasibility Problems*, SIAM Review 38(3):367–426, <https://doi.org/10.1137/S0036144593251710>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [POCSProject.lean](../../formal/Formal/Geometry/POCSProject.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [pocs_project.py](../../solved/pocs_project.py); tests: [test_pocs_project.py](../../tests/test_pocs_project.py).
