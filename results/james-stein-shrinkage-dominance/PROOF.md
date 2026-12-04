# Empirical-Bayes Shrinkage, Positive-Part James-Stein Dominance, and Target Encoding

## Problem and Prior Work

Empirical-Bayes shrinkage estimation (Efron & Morris 1975, [doi:10.1080/01621459.1975.10479864](https://doi.org/10.1080/01621459.1975.10479864)) demonstrates strict MSE dominance over unregularized MLE in dimensions $d \ge 3$ and motivates smoothed categorical target encoding and hierarchical variance pooling.

## Main Theorems

1. **Optimal Empirical-Bayes Shrinkage**: For $\sigma^2 > 0$ and offset $d$, $R(\alpha) = (1-\alpha)^2\sigma^2 + \alpha^2 d^2$ is uniquely minimized at $\alpha^* = \sigma^2/(\sigma^2 + d^2)$ with risk $\sigma^2 d^2/(\sigma^2 + d^2) < \sigma^2$.
2. **Baranchik Positive-Part Dominance**: Whenever $s < 0$, $y \neq 0$, and $\langle y, \theta \rangle \ge 0$, truncating to $0$ strictly reduces squared error $\|0 \cdot y - \theta\|^2 < \|s y - \theta\|^2$.
3. **Stein $d \ge 3$ Dominance vs. $d = 2$**: For $d \ge 3$, $d\sigma^2 - (d - 2)^2\sigma^4 c < d\sigma^2$, while at $d = 2$ the reduction term vanishes.
4. **Smoothed Target-Encoding Optimality**: $(n/(n+m))^2(\sigma^2/n) + (m/(n+m))^2\tau^2$ is globally minimized at $m^* = \sigma^2/\tau^2$ with MSE $\sigma^2\tau^2/(n\tau^2 + \sigma^2) < \sigma^2/n$.
5. **Hierarchical Precision Pooling**: $v_{\mathrm{post}} = (1/v_p + n/\sigma^2)^{-1}$ is strictly smaller than both $v_p$ and $\sigma^2/n$.

## Verification

Formalized in [JamesStein.lean](../../formal/Formal/Stats/JamesStein.lean) and tested in [james_stein.py](../../solved/james_stein.py) and [test_james_stein.py](../../tests/test_james_stein.py).
