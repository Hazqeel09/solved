# Noisy Binary Search, E-Process Log-Wealth Floors, and Exposure-Ledger Barriers

## Problem and Prior Work

Noisy binary search (Karp & Kleinberg 2007, [doi:10.1145/1283383.1283478](https://doi.org/10.1145/1283383.1283478)) and anytime-valid e-process safe testing (Grünwald, de Heide & Koolen 2024, [doi:10.1093/jrsssb/qkae011](https://doi.org/10.1093/jrsssb/qkae011)) govern sequential decision procedures under noise and repeated peeking.

## Main Theorems

1. **Deterministic Bisection Query Wall**: Binary queries halve width $W / 2^{k+1} = (W / 2^k)/2$, and $2^k < N$ implies $k$ queries cannot separate $N$ items.
2. **Noisy-Bisect Union-Bound Allocation**: Allocating per-step error $p_i \le \delta / k$ across $k \ge 1$ steps bounds total union error $\sum_{i=1}^k p_i \le \delta$.
3. **Fan-Grama-Liu Log-Wealth Quadratic Lower Bound**: For every real $u \ge -1/2$, $\ln(1 + u) \ge u - u^2$.
4. **E-Process Sample-Complexity Floor**: For $\alpha \in (0, 1)$ and growth rate $g > 0$, $n g \ge \ln(1/\alpha) \iff n \ge \ln(1/\alpha)/g > 0$.
5. **Exposure-Ledger $M$-Peek Bonferroni Inflation**: Testing $M \ge 1$ checkpoints at per-peek level $\alpha/M$ inflates the e-value barrier from $1/\alpha$ to $M/\alpha$ (strictly for $M > 1$).

## Verification

Formalized in [NoisyBisect.lean](../../formal/Formal/Stats/NoisyBisect.lean) and tested in [noisy_bisect.py](../../solved/noisy_bisect.py) and [test_noisy_bisect.py](../../tests/test_noisy_bisect.py).
