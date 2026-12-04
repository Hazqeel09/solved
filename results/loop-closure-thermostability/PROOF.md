# Loop-Closure Entropy, Gibbs-Helmholtz Thermostability, and Cold Denaturation

## Problem and Prior Work

Polymer ring-closure statistics govern conformational entropy loss upon cyclization or disulfide cross-linking (Jacobson & Stockmayer 1950, [doi:10.1063/1.1747547](https://doi.org/10.1063/1.1747547)), while positive heat-capacity change $\Delta C_p > 0$ induces concave Gibbs-Helmholtz stability curves with both thermal unfolding and cold denaturation.

## Main Theorems

1. **Jacobson-Stockmayer Loop Entropy Monotonicity**: For gas constant $R > 0$ and loop lengths $1 \le n_1 < n_2$, $\Delta S(n) = -\frac{3}{2} R \ln n$ satisfies $\Delta S(n_2) < \Delta S(n_1) \le 0$ and $\Delta S(n_1) - \Delta S(n_2) = \frac{3}{2} R \ln(n_2/n_1)$.
2. **Cyclization Stabilization Free Energy**: Cross-linking a loop of length $n > 1$ at temperature $T > 0$ contributes $\Delta\Delta G = T \frac{3}{2} R \ln n > 0$, strictly increasing in $T$ and $n$.
3. **Exact Maximum-Stability Temperature**: For $T_m > 0$ and $\Delta C_p > 0$,
   $$\Delta G(T) = \Delta H_m \left(1 - \frac{T}{T_m}\right) - \Delta C_p \left((T_m - T) + T \ln \frac{T}{T_m}\right)$$
   has unique global maximum over $T > 0$ at $T_s = T_m \exp(-\Delta H_m / (T_m \Delta C_p))$ with $\Delta G'(T_s) = 0$ and exact shortfall $\Delta G(T_s) - \Delta G(T) = \Delta C_p T (T_s/T - 1 - \ln(T_s/T)) \ge 0$.
4. **Strict Concavity and Cold Denaturation**: The first derivative $\Delta G'(T)$ has exact derivative $-\Delta C_p / T < 0$ for all $T > 0$ and is strictly decreasing, proving destabilization both below and above $T_s$.
5. **Linear Melting-Temperature Shift**: Adding stabilizing $\Delta\Delta G > 0$ at $\Delta H_m = \Delta S_m T_m$ ($\Delta S_m > 0$) raises $T_m$ by $\Delta T_m = \Delta\Delta G / \Delta S_m > 0$.

## Verification

Formalized in [LoopEntropy.lean](../../formal/Formal/Biophysics/LoopEntropy.lean) and tested in [loop_entropy.py](../../solved/loop_entropy.py) and [test_loop_entropy.py](../../tests/test_loop_entropy.py).
