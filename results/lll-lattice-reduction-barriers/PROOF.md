# LLL Lattice Basis Reduction, Lovasz Condition, and Hermite-Minkowski Barriers

## Problem and Prior Work

Polynomial-time lattice basis reduction (Lenstra, Lenstra & Lovász 1982, [doi:10.1007/BF01457454](https://doi.org/10.1007/BF01457454)) pairs Gram-Schmidt size reduction with the Lovász exchange criterion to guarantee bounded shortest-vector approximation factors and strict potential decay.

## Main Theorems

1. **2D Lovász Condition Lower Bound**: For orthogonal $b_1^*, b_2^*$ with $|\mu| \le 1/2$ and $\delta \|b_1^*\|^2 \le \|b_2^* + \mu b_1^*\|^2$, we have $(\delta - 1/4)\|b_1^*\|^2 \le \|b_2^*\|^2$ (and $\frac{1}{2}\|b_1^*\|^2 \le \|b_2^*\|^2$ at $\delta = 3/4$).
2. **Inductive LLL Approximation Factor**: If $\alpha s_k \le s_{k+1}$ ($\alpha > 0$) for all $k$, then $s_0 \le (1/\alpha)^j s_j$ (yielding the classic $2^{n-1}$ LLL SVP factor at $\alpha = 1/2$).
3. **Hadamard Gram-Schmidt Volume Inequality**: Orthogonal decompositions $b_i = b_i^* + p_i$ imply $\prod_i \|b_i^*\|^2 \le \prod_i \|b_i\|^2$.
4. **2D Gauss-Reduced Hermite-Minkowski Bound**: A 2D Gauss-reduced basis satisfies $\|b_1^*\|^2 \le \frac{2}{\sqrt{3}}\sqrt{\|b_1^*\|^2 \|b_2^*\|^2}$.
5. **Strict Lovász Swap Potential Contraction**: Failing the Lovász criterion strictly drops the swap ratio below $\delta < 1$.

## Verification

Formalized in [LLLLattice.lean](../../formal/Formal/Geometry/LLLLattice.lean) and tested in [lll_lattice.py](../../solved/lll_lattice.py) and [test_lll_lattice.py](../../tests/test_lll_lattice.py).
