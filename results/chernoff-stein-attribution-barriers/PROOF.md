# Neyman-Pearson Optimality, Chernoff-Bhattacharyya Ceilings, and Attribution Length

## Problem and Prior Work

Likelihood-ratio hypothesis testing (Neyman & Pearson 1933, [doi:10.1098/rsta.1933.0009](https://doi.org/10.1098/rsta.1933.0009)) and asymptotic error exponents (Chernoff 1952, [doi:10.1214/aoms/1177729330](https://doi.org/10.1214/aoms/1177729330)) yield sharp finite-sample attribution length requirements.

## Main Theorems

1. **Finite-Space Neyman-Pearson Optimality**: Any threshold test $\varphi^*$ accepting for $p > \tau q$ and rejecting for $p < \tau q$ maximizes detection power $\sum p_x \varphi_x$ among all tests with no larger false-positive rate.
2. **Chernoff-Bhattacharyya Overlap Ceiling**: For $t \in (0, 1)$, $\sum_x \min(p_x, q_x) \le \sum_x p_x^t q_x^{1-t}$.
3. **Product-Sequence Exponential Decay**: For $B \in (0, 1)$ and $C = -\ln B > 0$, $B^L = e^{-LC}$ strictly decreases with $L$.
4. **Minimum Document-Length Floor**: $e^{-LC} \le \varepsilon \iff L \ge \ln(1/\varepsilon)/C > 0$.
5. **Multi-Class Union-Bound Chernoff Floor**: Across $M$ rival classes with $C_j \ge C_{\min}$, $\sum_j e^{-L C_j} \le M e^{-L C_{\min}}$.

## Verification

Formalized in [ChernoffStein.lean](../../formal/Formal/Stats/ChernoffStein.lean) and tested in [chernoff_stein.py](../../solved/chernoff_stein.py) and [test_chernoff_stein.py](../../tests/test_chernoff_stein.py).
