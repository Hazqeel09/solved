# Federated Client Drift, Top-k Compression Contraction, and Error Feedback

## Problem and Prior Work

Communication-efficient distributed optimization combines contractive gradient sparsification with error feedback (Stich, Cordonnier & Jaggi 2018, [doi:10.48550/arXiv.1809.07599](https://doi.org/10.48550/arXiv.1809.07599)) and client-drift control across heterogeneous devices (Karimireddy et al. 2020, [doi:10.48550/arXiv.1910.06378](https://doi.org/10.48550/arXiv.1910.06378)).

## Main Theorems

1. **Exact Top-$k$ Contraction**: Keeping the $k$ largest squared coordinates of $x \in \mathbb{R}^d$ bounds discarded energy by $(1 - k/d)\sum_i x_i^2$.
2. **Parallel Unbiased Compression Averaging**: Averaging $M \ge 1$ independent $\omega$-compressed gradients lowers excess variance to $(\omega/M) G^2$.
3. **Hilbert-Space Client-Drift Decomposition**: $\sum_i \|g_i\|^2 = M\|\bar g\|^2 + \sum_i \|g_i - \bar g\|^2 \ge M\|\bar g\|^2$.
4. **Error-Feedback Absorbing Ball**: Under $e_{t+1} \le (1 - \delta)(e_t + G)$ ($\delta \in (0, 1]$), $e_0 \le \frac{1 - \delta}{\delta} G$ implies $e_t \le \frac{1 - \delta}{\delta} G$ for all $t \ge 0$.
5. **Communication-Computation Pareto**: $t_{\mathrm{comm}}/H + c H \ge 2\sqrt{c t_{\mathrm{comm}}}$, uniquely minimized at $H^* = \sqrt{t_{\mathrm{comm}}/c}$.

## Verification

Formalized in [FedCompress.lean](../../formal/Formal/Stats/FedCompress.lean) and tested in [fed_compress.py](../../solved/fed_compress.py) and [test_fed_compress.py](../../tests/test_fed_compress.py).
