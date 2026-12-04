# Le Cam Two-Point, Pinsker-KL, Fano, and Assouad Minimax Lower-Bound Barriers

## Problem and Prior Work

Information-theoretic minimax lower bounds (Le Cam 1973, [doi:10.1214/aos/1193342380](https://doi.org/10.1214/aos/1193342380)) relate estimation risk to Total Variation, Kullback-Leibler divergence, Fano's mutual-information ceiling, and Assouad hypercube coordinates.

## Main Theorems

1. **Le Cam Two-Point Minimax Floor**: For probability vectors $p, q$, separation $\Delta > 0$, and $e_0 + e_1 \ge 1$, $\max(\Delta \sum p e_0, \Delta \sum q e_1) \ge (\Delta/2)(1 - \mathrm{TV}(p, q))$.
2. **Le Cam + Pinsker KL Floor**: Whenever $\mathrm{TV} \le \sqrt{\mathrm{KL}/2}$, Le Cam's floor exceeds $(\Delta/2)(1 - \sqrt{\mathrm{KL}/2})$, strictly positive for $\mathrm{KL} < 2$.
3. **Symmetric Fano Error Floor**: For $M \ge 2$ hypotheses, $\ln M - I \le \ln 2 + P_e \ln M$ implies $P_e \ge 1 - (I + \ln 2)/\ln M$.
4. **Assouad Hypercube Additive Separation**: Per-coordinate risk $r_j \ge c$ yields total Hamming risk $\sum_{j=1}^d r_j \ge dc$.
5. **KL-Tensorization Sample Wall**: If $\mathrm{KL}_1 \le \kappa \Delta^2$, achieving $n \mathrm{KL}_1 \ge c_0$ forces $n \ge c_0 / (\kappa \Delta^2)$.

## Verification

Formalized in [FanoLeCam.lean](../../formal/Formal/Stats/FanoLeCam.lean) and tested in [fano_lecam.py](../../solved/fano_lecam.py) and [test_fano_lecam.py](../../tests/test_fano_lecam.py).
