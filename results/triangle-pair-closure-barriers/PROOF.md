# Triangle-Inequality Pair Closure, Cayley–Menger Realizability, and Multiplicative Separation

## Problem Statement

Establish five exact distance-geometry and pairwise-representation theorems governing Euclidean realizability, triangle-bound tightening, and pairwise expressivity:

1. **3-Point Cayley–Menger / Heron Realizability Factorization.** For nonnegative edge lengths $a, b, c \ge 0$,
   $$2(a^2 b^2 + a^2 c^2 + b^2 c^2) - (a^4 + b^4 + c^4) = (a + b + c)(a + b - c)(a - b + c)(-a + b + c),$$
   which is nonnegative whenever $a \le b + c$, $b \le a + c$, and $c \le a + b$.
2. **4-Point Gram Tetrahedron Volume-Squared Realizability.** For any $3 \times 3$ matrix $M \in \mathbb{R}^{3 \times 3}$ whose columns are three edge vectors from a common vertex, the Gram matrix $G = M^\top M$ satisfies $\det(G) = (\det M)^2 \ge 0$, with $\det(G) = 0 \iff \det(M) = 0$ (exact coplanarity criterion).
3. **Triangle-Inequality Interval Tightening Soundness.** Given true metric distances $d_{12}, d_{13}, d_{23}$ inside box bounds $[l_{ij}, u_{ij}]$, the one-step triangle closure
   $$u'_{12} = \min(u_{12}, u_{13} + u_{23}), \qquad l'_{12} = \max\bigl(l_{12}, l_{13} - u_{23}, l_{23} - u_{13}\bigr)$$
   preserves $l'_{12} \le d_{12} \le u'_{12}$ while monotonically tightening $u'_{12} - l'_{12} \le u_{12} - l_{12}$.
4. **Rank-1 Outer Product vs. Multiplicative Expressivity Separation.** Every $2 \times 2$ rank-1 outer product $M_{ij} = a_i b_j$ is singular ($M_{00} M_{11} - M_{01} M_{10} = 0$) and obeys the exact Frobenius distance identity from $I_2$,
   $$\|I_2 - a b^\top\|_F^2 = 1 + (1 - a_0 b_0 - a_1 b_1)^2 + (a_0 b_1 - a_1 b_0)^2 \ge 1,$$
   strictly separating rank-1 pairwise representations from full-rank multiplicative compositions $A B$.
5. **Cross-Interface Contact Rigidity Stiffness Floor.** Connecting two rigid domains by $e \in \mathbb{N}$ harmonic contacts of stiffness $k > 0$ gives exact relative-shift energy $\sum_{i=1}^e \frac{1}{2} k \|\Delta\|^2 = e \cdot \frac{1}{2} k \|\Delta\|^2$, so achieving required interface stiffness $K_{\mathrm{req}} \le e k$ holds if and only if $e \ge K_{\mathrm{req}} / k$.

## Proof Summary

- **Theorem 1.** Polynomial expansion gives the exact four-factor Heron identity; each factor is nonnegative under the triangle inequalities.
- **Theorem 2.** Multiplicativity and transpose invariance of the determinant give $\det(M^\top M) = \det(M^\top)\det(M) = (\det M)^2 \ge 0$.
- **Theorem 3.** Combining $d_{12} \le d_{13} + d_{23} \le u_{13} + u_{23}$ with $d_{12} \ge d_{13} - d_{23} \ge l_{13} - u_{23}$ and its symmetric counterpart proves containment; monotonicity of $\min$ and $\max$ proves width contraction.
- **Theorem 4.** Expanding $(1 - a_0 b_0)^2 + (a_0 b_1)^2 + (a_1 b_0)^2 + (1 - a_1 b_1)^2$ matches $1 + (1 - a_0 b_0 - a_1 b_1)^2 + (a_0 b_1 - a_1 b_0)^2$ identically, proving the sharp universal floor $1$ attained at $a = b = e_1$.
- **Theorem 5.** Summing the constant contact energy over $e$ contacts and dividing by $k > 0$.

## Literature Context

- L. Liberti, C. Lavor, N. Maculan, and A. Mucherino (2014), *Euclidean Distance Geometry and Applications*, SIAM Review 56(1):3–69, <https://doi.org/10.1137/120875909>.
- L. M. Blumenthal (1953), *Theory and Applications of Distance Geometry*, Oxford University Press.
- G. M. Crippen and T. F. Havel (1988), *Distance Geometry and Molecular Conformation*, Research Studies Press / Wiley.

## Verification

- Lean 4.34.1 / Mathlib formalization: [TriangleClosure.lean](../../formal/Formal/Geometry/TriangleClosure.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Exact rational oracle: [triangle_closure.py](../../solved/triangle_closure.py); tests: [test_triangle_closure.py](../../tests/test_triangle_closure.py).
