# Ledoit-Wolf Optimal Covariance Shrinkage and Marchenko-Pastur Conditioning Barriers

## Problem and Prior Work

High-dimensional sample covariance matrices suffer rank deficiency ($n < p$) and Marchenko-Pastur eigenvalue spreading, motivating Frobenius-optimal linear shrinkage (Ledoit & Wolf 2004, [doi:10.1016/s0047-259x(03)00096-4](https://doi.org/10.1016/s0047-259x(03)00096-4)).

## Main Theorems

1. **Ledoit-Wolf Optimal Shrinkage**: For variance $b^2 > 0$ and target bias $d^2 > 0$, $R(\alpha) = (1 - \alpha)^2 b^2 + \alpha^2 d^2$ is uniquely minimized at $\alpha^* = b^2/(b^2 + d^2) \in (0, 1)$, achieving $b^2 d^2/(b^2 + d^2) < \min(b^2, d^2)$.
2. **Strict Condition-Number Contraction**: Shrinking eigenvalues $0 < \lambda_{\min} < \lambda_{\max}$ toward $\mu \in [\lambda_{\min}, \lambda_{\max}]$ with $\alpha \in (0, 1)$ strictly lowers condition ratio below $\lambda_{\max}/\lambda_{\min}$.
3. **Sample-Covariance $n < p$ Rank Wall**: Whenever $n < p$, rank deficiency is at least $p - n \ge 1$ and $n/p < 1$.
4. **Marchenko-Pastur Condition Explosion**: For $\gamma \in (0, 1)$, $\kappa(\gamma) = ((1 + \sqrt{\gamma})/(1 - \sqrt{\gamma}))^2 > 1$ increases strictly in $\gamma$ and exceeds $1/(1 - \sqrt{\gamma})^2$.
5. **Regularized Discriminant SNR Stability**: For $\Delta \neq 0$, $\lambda \ge 0$, $\alpha > 0$, $0 < \Delta^2/(\lambda + \alpha) \le \Delta^2/\alpha$ even when $\lambda = 0$.

## Verification

Formalized in [LedoitWolf.lean](../../formal/Formal/Stats/LedoitWolf.lean) and tested in [ledoit_wolf.py](../../solved/ledoit_wolf.py) and [test_ledoit_wolf.py](../../tests/test_ledoit_wolf.py).
