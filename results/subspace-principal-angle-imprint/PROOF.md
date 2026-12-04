# Principal Angles Between Subspaces, Two-Donor Edit Collision, and Orthogonalization

## Problem and Prior Work

Principal angles between linear subspaces quantify projector separation and conditioning of multi-constraint linear edits (Björck & Golub 1973, [doi:10.1090/S0025-5718-1973-0348991-3](https://doi.org/10.1090/S0025-5718-1973-0348991-3)).

## Main Theorems

1. **Rank-1 Projector Frobenius Identity**: For unit vectors $u, v$, $\|u u^\top - v v^\top\|_F^2 = 2(1 - \langle u, v \rangle^2)$.
2. **Two-Donor Minimum-Norm Simultaneous Edit**: For unit vectors $u, v$ with $c = \langle u, v \rangle$ ($c^2 < 1$), $w^* = \frac{a - bc}{1 - c^2} u + \frac{b - ac}{1 - c^2} v$ uniquely solves $\langle w, u \rangle = a, \langle w, v \rangle = b$ with minimal squared norm $(a^2 + b^2 - 2abc)/(1 - c^2)$ and exact Pythagorean excess $\|w\|^2 = \|w^*\|^2 + \|w - w^*\|^2$.
3. **Whitened Cosine Positive-Scale Invariance**: Cosine similarity is identically invariant under positive rescaling $s > 0$.
4. **Gram-Schmidt Orthogonalized Donor-2 Residual**: For unit $u$, $v_\perp = v - \langle v, u \rangle u$ obeys $\langle v_\perp, u \rangle = 0$ and $\|v\|^2 = \langle v, u \rangle^2 + \|v_\perp\|^2$.
5. **Collinear Opposing-Edit Blow-Up**: For $(a, b) = (1, -1)$ and $c \in (0, 1)$, $\|w^*\|^2 = 2/(1 - c) > 2$, blowing up as $\ge 2/\varepsilon$ whenever $1 - c \le \varepsilon$.

## Verification

Formalized in [SubspaceAngle.lean](../../formal/Formal/Geometry/SubspaceAngle.lean) and tested in [subspace_angle.py](../../solved/subspace_angle.py) and [test_subspace_angle.py](../../tests/test_subspace_angle.py).
