# Taped DAG Pebbling, Cut-Glue Invariance, and Griewank Checkpointing Barriers

## Problem and Prior Work

Optimal register/pebble scheduling on expression trees (Sethi & Ullman 1970, [doi:10.1145/321607.321620](https://doi.org/10.1145/321607.321620)) and memory-recomputation checkpointing on reverse-mode execution tapes (Griewank 1992, [doi:10.1080/10556789208805505](https://doi.org/10.1080/10556789208805505)) establish exact space-time lower floors for taped computation graphs.

## Main Theorems

1. **Sethi-Ullman Strahler Binary-Tree Law**: A complete binary expression tree of height $h$ obeys $S(0) = 1$, $S(h + 1) = \max(S(h), S(h)) + 1 = h + 2$, hence $S(h) = h + 1$.
2. **Topological-Cut Live Memory Floor**: Any cut $S$ of live values with sizes $w_i \ge w_{\min}$ forces peak buffer memory $M_{\mathrm{peak}} \ge |S| w_{\min}$.
3. **Compositional Cut/Glue Invariance**: Sequential composition satisfies $((h \circ g) \circ f)(x) = (h \circ (g \circ f))(x)$ and preserves output under any replacement $g'$ agreeing on the cut digest $f(x)$.
4. **Griewank $\sqrt{T}$ Checkpointing Trade-Off**: For $T, M > 0$, $M + T/M \ge 2\sqrt{T}$ with unique global equality at $M = \sqrt{T}$ and strict excess $(M - \sqrt{T})^2 / M > 0$ otherwise.
5. **Affine Copy-Discard Slot Conservation**: Net live slots $L_0 + n_{\mathrm{alloc}} + n_{\mathrm{copy}} - n_{\mathrm{disc}} \le L_0 \iff n_{\mathrm{alloc}} + n_{\mathrm{copy}} \le n_{\mathrm{disc}}$.

## Verification

Formalized in [TapePebble.lean](../../formal/Formal/Geometry/TapePebble.lean) and tested in [tape_pebble.py](../../solved/tape_pebble.py) and [test_tape_pebble.py](../../tests/test_tape_pebble.py).
