# Lagrangian Weak Duality, Complementary Slackness, Branch-and-Bound, and Polyak Steps

## Problem and Prior Work

Lagrangian duality, complementary slackness, and convex subgradient methods provide exact dual lower bounds and global optimality certificates for constrained and combinatorial optimization (Boyd & Vandenberghe 2004, [doi:10.1017/CBO9780511804441](https://doi.org/10.1017/CBO9780511804441)).

## Main Theorems

1. **Exact Lagrangian Weak Duality**: For primal-feasible $x^*$ ($g_i(x^*) \le 0$), $\lambda \ge 0$, and $d \le L(x^*, \lambda)$, $d \le f(x^*)$.
2. **Complementary Slackness Optimality Certificate**: Global minimization of $L(\cdot, \lambda)$ ($\lambda \ge 0$) plus $\lambda_i g_i(x^*) = 0$ implies $L(x^*, \lambda) = f(x^*)$ and $f(x^*) \le f(x)$ for every feasible $x$.
3. **Branch-and-Bound Pruning Soundness**: If $f(x_{\mathrm{inc}}) \le \mathrm{lb} \le f(x)$ on branch $S$, no $x \in S$ strictly improves on $x_{\mathrm{inc}}$.
4. **Polyak Step-Size Exact Contraction**: In any real inner product space, $x^+ = x - \frac{f(x) - f^*}{\|g\|^2} g$ obeys $\|x^+ - x^*\|^2 \le \|x - x^*\|^2 - (f(x) - f^*)^2/\|g\|^2 < \|x - x^*\|^2$.
5. **Dual Function Concavity Envelope**: For $\theta \in [0, 1]$, $\theta d_1 + (1 - \theta) d_2 \le L(x, \theta\lambda_1 + (1 - \theta)\lambda_2)$ pointwise in $x$.

## Verification

Formalized in [LagrangeDual.lean](../../formal/Formal/Stats/LagrangeDual.lean) and tested in [lagrange_dual.py](../../solved/lagrange_dual.py) and [test_lagrange_dual.py](../../tests/test_lagrange_dual.py).
