# Formalization notes: `attention-geometry-barriers`

- Module: `formal/Formal/Stats/AttentionGeom.lean`, namespace `Formal.Stats.AttentionGeom`;
  imports `Formal.Stats.EckartYoung` (batch-owned new module, entry `ridge-loo-capacity-barriers`).
- Toolchain: Lean 4.34.1, Mathlib.

| PROOF.md result | Lean theorem | Content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Stats.AttentionGeom.window_truncation_error` | `p` distribution, `eta < 1`: `sum q = 1`, `sum |q-p| = 2 eta`, output error `<= 2 eta M`. |
| 2 | `Formal.Stats.AttentionGeom.softmax_shift_and_lip` | `n > 0`: shift invariance, `max <= LSE <= max + log n`, `|LSE z' - LSE z| <= delta`. |
| 3 | `Formal.Stats.AttentionGeom.attention_dobrushin_step` | row-stochastic `A`, diameter bound `D`: `0 <= ov <= 1` and `||(Av)_i1 - (Av)_i2|| <= (1-ov) D` (renamed from `attention_dobrushin_collapse`). |
| 4 | `Formal.Stats.AttentionGeom.attention_dobrushin_iterated` | `A : N -> Matrix`, row-stochastic, `delta t <= overlap` for all row pairs, diameter `D` for `v0`: both the layerwise iterate and the product-matrix action have pair distances `<= (prod (1 - delta t)) * D`. |
| 4 (corollary) | `Formal.Stats.AttentionGeom.attention_diameter_collapse` | uniform `delta in (0,1]`: bound `(1-delta)^k D` and convergence to `0`. |
| 4 (support) | `act_mul`, `act_one`, `iterate_eq_act_prodMat`, `prodMat_stochastic` (all `Formal.Stats.AttentionGeom.`) | action is multiplicative; products of stochastic matrices are stochastic. |
| 5(a) | `Formal.Stats.AttentionGeom.linear_attn_rank_wall_matrix` | `d <= N`: all `M` with `M.rank <= d` have `N - d <= ||I - M||_F^2`; and exists `M` of rank `<= d` with equality. Also `Formal.Stats.AttentionGeom.tailSq_identity`. |
| 5(b) | `Formal.Stats.AttentionGeom.linear_attn_feature_wall` | `Phi_Q Phi_K^T` with `N x d` factors. |
| 5(c) | `Formal.Stats.AttentionGeom.linear_attn_rank_wall` | rows in an orthonormal family of size `d` (arbitrary coefficients). |
| 6 | `Formal.Stats.AttentionGeom.multihead_drop_error_bound` | triangle bound; under pairwise orthogonality, Pythagorean sums. |

## Modelling assumptions taken as hypotheses

- Attention-only layer iteration `v_{t+1} = A_t . v_t` (no skips/MLP).
- `delta t` lower-bounds the overlap of every pair of rows of `A t` (hypothesis `hδ`).

## Not formalized

- Dong et al.'s doubly-exponential bound for pure self-attention networks; interaction with residual connections.
- Tightness of the Dobrushin factor (only in Python tests).
- Attainment of `max z` / `max z + log n` / Lipschitz constant 1 in result 2.
- A fixed witness for the attainment in 5(a).

## Trust

Kernel-checked Lean; axiom audit generated in `formal/FormalTests/Axioms.lean` by the integrator.
