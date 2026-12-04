# L-Smooth Descent, Polyak-Lojasiewicz Convergence, and Nesterov Acceleration

## Problem and Prior Work

Gradient methods under smoothness and the Polyak-Łojasiewicz condition (Polyak 1963, [doi:10.1016/0041-5553(63)90382-3](https://doi.org/10.1016/0041-5553(63)90382-3)) and optimal accelerated momentum methods (Nesterov 2004, [doi:10.1007/978-1-4419-8853-9](https://doi.org/10.1007/978-1-4419-8853-9)) establish sharp step-size stability walls and condition-number contraction laws.

## Main Theorems

1. **$L$-Smooth Optimal Step Size**: $\eta - \frac{L}{2}\eta^2 = \frac{1}{2L} - \frac{L}{2}(\eta - 1/L)^2 \le \frac{1}{2L}$, uniquely maximized at $\eta^* = 1/L$.
2. **Polyak-Łojasiewicz Convergence**: $e_{k+1} \le (1 - \mu/L) e_k$ implies $e_k \le (1 - \mu/L)^k e_0 \le e^{-k\mu/L} e_0$.
3. **Quadratic $2/L$ Instability Wall**: $|1 - \eta L| < 1 \iff 0 < \eta < 2/L$, while $\eta > 2/L$ strictly amplifies every nonzero error.
4. **Condition-Number Iteration Floor**: $e^{-k/\kappa} \le \varepsilon \iff k \ge \kappa \ln(1/\varepsilon) > 0$.
5. **Nesterov Acceleration Dominance**: For every $\kappa > 1$, $0 < \frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} + 1} < \frac{\kappa - 1}{\kappa + 1} < 1$.

## Verification

Formalized in [SmoothPLOpt.lean](../../formal/Formal/Stats/SmoothPLOpt.lean) and tested in [smooth_pl_opt.py](../../solved/smooth_pl_opt.py) and [test_smooth_pl_opt.py](../../tests/test_smooth_pl_opt.py).
