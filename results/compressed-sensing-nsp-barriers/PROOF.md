# Compressed Sensing Null-Space Property, Robust l1 Stability, and RIP Barriers

## Problem and Prior Work

Exact sparse signal recovery by $\ell_1$ minimization (Candès, Romberg & Tao 2006, [doi:10.1109/TIT.2005.862083](https://doi.org/10.1109/TIT.2005.862083)) is sharply characterized by the Null-Space Property and its robust $\rho$-NSP stability constant (Cohen, Dahmen & DeVore 2009, [doi:10.1090/S0894-0347-08-00610-3](https://doi.org/10.1090/S0894-0347-08-00610-3)).

## Main Theorems

1. **Exact Null-Space Property Recovery**: If $x$ is supported on $S$ and $h$ obeys $\|h_S\|_1 < \|h_{S^c}\|_1$, then $\|x\|_1 < \|x + h\|_1$.
2. **Robust $\rho$-NSP $\ell_1$ Stability**: Any $\ell_1$ minimizer $\hat x$ ($\|\hat x\|_1 \le \|x\|_1$) whose error $h = \hat x - x$ obeys $\|h_S\|_1 \le \rho \|h_{S^c}\|_1$ ($\rho \in (0, 1)$) satisfies $\|h\|_1 \le \frac{1 + \rho}{1 - \rho} \cdot 2\|x_{S^c}\|_1$.
3. **$2s$-RIP Injectivity & Sandwich**: $(1 - \delta)\|z\|^2 \le \|Az\|^2 \le (1 + \delta)\|z\|^2$ ($\delta < 1$) forces injectivity and bounds energy ratio to $[1 - \delta, 1 + \delta]$.
4. **$\ell_1 / \ell_2$ Sparsity Ratio Ceiling**: For support $S$, $\|x_S\|_1 \le \sqrt{|S|} \|x_S\|_2$.
5. **Constructive $2s$-Spark Obstruction**: Any nonzero $u - v \in \ker A$ immediately yields distinct $u \neq v$ with $Au = Av$.

## Verification

Formalized in [SparseNSP.lean](../../formal/Formal/Geometry/SparseNSP.lean) and tested in [sparse_nsp.py](../../solved/sparse_nsp.py) and [test_sparse_nsp.py](../../tests/test_sparse_nsp.py).
