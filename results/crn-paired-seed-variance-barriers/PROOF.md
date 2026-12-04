# Common Random Numbers, Antithetic Variates, Seat-Swapping, and Stratification

## Problem and Prior Work

Paired-seed variance reduction via Common Random Numbers (Glasserman & Yao 1992, [doi:10.1287/mnsc.38.6.884](https://doi.org/10.1287/mnsc.38.6.884)), antithetic coupling, mirrored seat swapping, and stratification tighten comparative simulation estimates without bias.

## Main Theorems

1. **CRN Paired Variance & Speedup**: For $\sigma_X, \sigma_Y > 0$, $\sigma_X^2 + \sigma_Y^2 - 2\rho\sigma_X\sigma_Y < \sigma_X^2 + \sigma_Y^2 \iff \rho > 0$, with exact speedup $1/(1 - \rho)$ when $\sigma_X = \sigma_Y, \rho < 1$.
2. **Antithetic Variance Reduction**: $(1 + \rho)\sigma^2/2 < \sigma^2/2 \iff \rho < 0$, vanishing identically at $\rho = -1$.
3. **Seat-Swapped Bias Cancellation**: Averaging mirrored seat assignments eliminates arbitrary first-player bias $b$ identically.
4. **Stratified Law-of-Total-Variance Reduction**: $\sum_i w_i (v_i + (\mu_i - \bar\mu)^2) = \sum_i w_i v_i + \sum_i w_i (\mu_i - \bar\mu)^2 \ge \sum_i w_i v_i$.
5. **RNG Desynchronization Jump**: Losing seed correlation from $\rho_{\mathrm{sync}}$ to $\rho_{\mathrm{desync}}$ inflates variance by exact jump $2(\rho_{\mathrm{sync}} - \rho_{\mathrm{desync}})\sigma_X\sigma_Y > 0$.

## Verification

Formalized in [CRNVariance.lean](../../formal/Formal/Stats/CRNVariance.lean) and tested in [crn_variance.py](../../solved/crn_variance.py) and [test_crn_variance.py](../../tests/test_crn_variance.py).
