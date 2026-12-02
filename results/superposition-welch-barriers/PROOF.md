# Welch Coherence Lower Bound, Sparse Recovery Spark, and Overcomplete Superposition Capacity

## Problem Statement

Establish five exact frame-theory, compressed-sensing, and superposition-interference theorems in $\mathbb{R}^d$:

1. **Welch (1974) Coherence Lower Bound.** For $d \ge 1$, $n \ge 2$ unit vectors $v_1, \dots, v_n \in \mathbb{R}^d$, $\sum_{i,j} \langle v_i, v_j\rangle^2 \ge n^2/d$, off-diagonal squared Gram energy satisfies $\sum_{i \ne j} \langle v_i, v_j\rangle^2 \ge n(n - d)/d$, and worst-case squared pairwise coherence obeys $\mu_{\max}^2 \ge (n - d)/(d(n - 1))$.
2. **Donoho–Elad Mutual-Coherence Sparse Recovery Wall.** For $k$ unit vectors with pairwise coherence $|\langle v_i, v_j\rangle| \le \mu$, every $x \in \mathbb{R}^k$ satisfies $\|\sum_i x_i v_i\|_2^2 \ge (1 - (k - 1)\mu)\sum_i x_i^2$.
3. **Superposition Feature Readout Interference Floor.** When $k$ unit features are active simultaneously with mutual coherence $\mu$, readout error obeys $|\langle \sum_j v_j, v_{i_0}\rangle - 1| \le (k - 1)\mu$.
4. **Regular Simplex Exact Attainment.** For $n = d + 1$ ($d \ge 1$), pairwise inner product $-1/d$ attains the Welch coherence bound $1/d^2 = (n - d)/(d(n - 1))$ sharply.
5. **Overcomplete Dictionary Coherence Capacity Ceiling.** Under coherence budget $\mu$ with $d\mu^2 < 1$, Welch's bound enforces $n \le d(1 - \mu^2)/(1 - d\mu^2)$.

## Literature Context

- L. R. Welch (1974), *Lower bounds on the maximum cross correlation of signals*, IEEE Trans. Information Theory 20(3):397–399, <https://doi.org/10.1109/TIT.1974.1055219>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [WelchSuperpos.lean](../../formal/Formal/Geometry/WelchSuperpos.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [welch_superpos.py](../../solved/welch_superpos.py); tests: [test_welch_superpos.py](../../tests/test_welch_superpos.py).
