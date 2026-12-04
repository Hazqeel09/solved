# Three-Axis Noise Scaling, Ridge Effective Degrees of Freedom, and Mallows Cp

## Problem and Prior Work

Classical bias-variance risk estimation (Mallows 1973, [doi:10.1080/00401706.1973.10489103](https://doi.org/10.1080/00401706.1973.10489103)) interacts directly with power-law data/parameter scaling and spectral ridge regularization to define three-axis risk floors.

## Main Theorems

1. **Three-Axis Scaling Risk Floor**: For $A, B, N, P, \beta, \sigma, \mathrm{df} > 0$, $L(P) = E_0 + A N^{-\alpha} + B P^{-\beta} + \sigma^2 \mathrm{df}/N > E_0 + \sigma^2 \mathrm{df}/N$ and strictly decreases in $P$.
2. **Ridge Effective Degrees of Freedom**: For $0 < \lambda_1 < \lambda_2$, $\mathrm{df}(\lambda) = \sum_i s_i^2/(s_i^2 + \lambda) \in [0, |\iota|]$ is nonincreasing in $\lambda$ and strictly decreasing whenever some $s_i \neq 0$.
3. **Exact Mallows $C_p$ Identity**: When $\mathbb{E}[\mathrm{RSS}] = (n - p)\sigma^2 + B^2$, $\mathbb{E}[\mathrm{RSS}]/\sigma^2 - n + 2p = p + B^2/\sigma^2 \ge p$, with equality iff $B = 0$.
4. **Compute-Optimal Symmetric Power-Law Floor**: Subject to $6NP = C$, $A N^{-\alpha} + B P^{-\alpha} \ge 2\sqrt{AB}(C/6)^{-\alpha/2}$.
5. **Noise-Dominated Capacity Overfitting**: Increasing $\mathrm{df}_1 < \mathrm{df}_2$ without bias reduction raises risk by exact excess $\sigma^2(\mathrm{df}_2 - \mathrm{df}_1)/N > 0$.

## Verification

Formalized in [NoiseScaling.lean](../../formal/Formal/Stats/NoiseScaling.lean) and tested in [noise_scaling.py](../../solved/noise_scaling.py) and [test_noise_scaling.py](../../tests/test_noise_scaling.py).
