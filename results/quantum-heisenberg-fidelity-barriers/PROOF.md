# Schrodinger-Robertson Uncertainty, Fuchs-van de Graaf, Heisenberg Limit, and No-Cloning

## Problem and Prior Work

Fundamental quantum information bounds encompass Robertson's uncertainty relation (Robertson 1929, [doi:10.1103/PhysRev.34.163](https://doi.org/10.1103/PhysRev.34.163)), fidelity vs. trace-distance distinguishability (Fuchs & van de Graaf 1999, [doi:10.1109/18.761271](https://doi.org/10.1109/18.761271)), Heisenberg metrology scaling, no-cloning, and depolarizing contraction.

## Main Theorems

1. **Complex Schrödinger-Robertson Uncertainty**: For complex vectors $u = a + ib$, $v = c + id$, $(\operatorname{Re}\langle u, v\rangle)^2 + (\operatorname{Im}\langle u, v\rangle)^2 \le \|u\|^2 \|v\|^2$.
2. **Two-Sided Fuchs-van de Graaf Bounds**: For distributions $p, q$ with $\sqrt{F} = \sum \sqrt{p_i q_i}$, $1 - \sqrt{F} \le \mathrm{TV}(p, q) \le \sqrt{1 - F}$.
3. **Heisenberg vs. SQL Metrology**: For $N > 1$, $1/N < 1/\sqrt{N}$ with exact quantum enhancement ratio $\sqrt{N} > 1$.
4. **Wootters-Zurek No-Cloning Obstruction**: Inner-product preservation $c = c^2$ holds iff $c \in \{0, 1\}$, forbidding cloning whenever $0 < c < 1$.
5. **Pauli Depolarizing Fidelity Contraction**: For $p \in (0, 1)$, $d \ge 2$, and $1/d < F_{\mathrm{in}}$, $1/d < (1 - p) F_{\mathrm{in}} + p/d < F_{\mathrm{in}}$.

## Verification

Formalized in [QuantumBounds.lean](../../formal/Formal/Physics/QuantumBounds.lean) and tested in [quantum_bounds.py](../../solved/quantum_bounds.py) and [test_quantum_bounds.py](../../tests/test_quantum_bounds.py).
