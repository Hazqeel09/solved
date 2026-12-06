# Attention bounds: window truncation, softmax/LSE stability, iterated Dobrushin contraction, rank-d linear-attention wall, head dropping

## Setting

Real numbers; token values lie in a normed real vector space `E`. An attention matrix `A` is
row-stochastic: `A_ij >= 0`, `sum_j A_ij = 1`. The action on token values is `(A.v)_i = sum_j A_ij v_j`.
Layers without skip connections or MLPs are modelled by `v_{t+1} = A_t . v_t` (modelling assumption:
this is the isolated attention-only dynamics studied by Dong-Cordonnier-Loukas 2021, not a full transformer).
`overlap(A; i1, i2) = sum_j min(A_{i1 j}, A_{i2 j})`. The Frobenius norm is `||M||_F^2 = sum_ij M_ij^2`.

## Results

1. **Window truncation:** if `p` is a distribution, `W` a window with out-of-window mass `eta < 1`, and
   `q_j = p_j/(1-eta)` on `W` (else `0`), then `sum q = 1`, `sum |q_j - p_j| = 2 eta` (so `TV(p,q) = eta`), and for
   `||v_j|| <= M`, `||sum q_j v_j - sum p_j v_j|| <= 2 eta M`. Lean: `window_truncation_error`.
2. **Softmax/LSE:** softmax is invariant to a common shift; `max z <= LSE(z) <= max z + ln n`; if
   `|z'_i - z_i| <= delta` then `|LSE(z') - LSE(z)| <= delta`. Lean: `softmax_shift_and_lip`.
   (Inequalities only; attainment of the bounds is not formalized.)
3. **One-step Dobrushin contraction** (Dobrushin 1956; Seneta 2006, Ch. 3; Dong et al. 2021 cite the classical stochastic-matrix analysis as background): if all pairwise
   distances of `v` are `<= D`, then for rows `i1,i2`:
   `||(A.v)_{i1} - (A.v)_{i2}|| <= (1 - overlap(A; i1,i2)) D`. Lean: `attention_dobrushin_step`.
4. **Iterated Dobrushin contraction:** let `A_t` be row-stochastic and `delta_t <= overlap(A_t; i1,i2)` for all
   rows `i1,i2` (a lower bound for the minimum overlap, i.e. `1 - delta_t` bounds the Dobrushin coefficient).
   If `v_0` has pairwise distances `<= D`, then after `k` layers every pair of tokens satisfies
   `||v_k(a) - v_k(b)|| <= prod_{t<k} (1 - delta_t) D`, and the same bound holds for the rows of the product matrix
   `A_{k-1} ... A_0` applied to `v_0`. Lean: `attention_dobrushin_iterated` (with `iterate`, `prodMat`,
   `iterate_eq_act_prodMat`, `prodMat_stochastic`). If `delta_t >= delta in (0,1]` for all `t`: the bound is
   `(1-delta)^k D -> 0`. Lean: `attention_diameter_collapse`.
5. **Rank wall.** (a) Every real `N x N` matrix `M` with `rank M <= d <= N` has `||I_N - M||_F^2 >= N - d`,
   and some matrix of rank `<= d` has `||I_N - M||_F^2 = N - d`. Lean: `linear_attn_rank_wall_matrix`.
   (b) For `Phi_Q, Phi_K : N x d`, `M = Phi_Q Phi_K^T` has rank `<= d`, so `||I_N - M||_F^2 >= N - d`. Lean:
   `linear_attn_feature_wall`. (c) Elementary form: rows of `M` in an orthonormal family of size `d`.
   Lean: `linear_attn_rank_wall`.
6. **Head dropping:** `||sum_h o_h - sum_{h notin S} o_h|| <= sum_{h in S} ||o_h||`; if heads are mutually
   orthogonal then the squared norm of the sum, and of the dropped part, are sums of squared norms.
   Lean: `multihead_drop_error_bound`.

## Proofs

1. `sum|q-p| = (1/(1-eta) - 1)(1-eta) + eta = 2 eta`; output bound by the triangle inequality and `||v|| <= M`.
2. Shift cancels in the ratio; `exp(max) <= sum exp <= n exp(max)`; the bound `LSE(z') <= LSE(z) + delta`
   follows from `exp(z'_j) <= e^delta exp(z_j)` and symmetric.
3. Put `pos_j = (A_{i1 j}-A_{i2 j})_+`, `neg_j = (A_{i2 j}-A_{i1 j})_+`, both with sum `1 - overlap`.
   Then `(1-ov)((Av)_{i1} - (Av)_{i2}) = sum_{a,b} pos_a neg_b (v_a - v_b)`, whose norm is at most
   `(1-ov)^2 D`. Divide by `1-ov` (the case `ov = 1` has equal rows).
4. Induction on `k`: apply 3 to `v_k` (diameter bound `P_k D`, which is `>= 0`) and use `1 - ov <= 1 - delta_k`;
   `act (A*B) v = act A (act B v)` gives the product-matrix form; stochasticity of products by induction.
   The geometric limit uses `(1-delta)^k -> 0` for `0 <= 1-delta < 1`.
5. Apply the Eckart-Young-Mirsky theorem of entry `ridge-loo-capacity-barriers`
   (`Formal.Stats.EckartYoung.eym_matrix`) to `A = I_N`, all of whose singular values are `1`
   (since `I* I = I`), so the tail `sum_{j>=d} sigma_j^2 = N - d`. For (b), `rank(Phi_Q Phi_K^T) <= rank Phi_Q <= d`.
   (c) is the projection argument `||e_j - proj||^2 = 1 - sum_l e_l(j)^2 + ...`, summed over `j`.
6. Triangle inequality; Pythagoras for orthogonal vectors.

## Novelty and prior work

Known. Dobrushin coefficient and products of stochastic matrices: Dobrushin 1956; Seneta, *Non-negative
Matrices and Markov Chains*, 2nd ed. 2006, Thm 3.1 (coefficient of ergodicity); applied to attention
rank collapse: Dong-Cordonnier-Loukas 2021 contrast their own (doubly-exponential, for pure self-attention
networks without skips or MLPs) rate with this classical stochastic-matrix analysis; result 4 formalizes the classical argument, not their bound. The rank wall is a direct consequence of Eckart-Young-Mirsky applied to the
identity (see also Katharopoulos et al. 2020 for the linear-attention setting). Novelty: **known**.
Search record: none needed; no novelty is claimed.

## Verification

Lean: `formal/Formal/Stats/AttentionGeom.lean` (imports `Formal.Stats.EckartYoung`). Python:
`solved/attention_geometry.py`, `tests/test_attention_geometry.py`: exact rational attention matrices
and token values, iterated diameters compared with the product-of-coefficients bound (random, fixed
seed), equality cases (a 2-token matrix where the bound is attained) and slack cases, product-matrix
equivalence, brute-force search over all rank-`<=d` matrices on a rational grid (`N = 2, 3`) confirming
the floor `N - d` and its attainment, random feature-map factorizations.

## Scope and limitations

- The collapse statement is for attention-only layers (no residual connections, no MLP, no layer norm).
  With skip connections the contraction does not hold in this form.
- `delta_t` must be a lower bound on the overlap of *all* pairs of rows; the Lean statement takes it as a hypothesis.
- Tightness of the contraction factor is exhibited only in Python tests (not Lean).
- The attainment in result 5(a) is an existence statement; the witness (a rank-`d` truncation of `I_N`) is not fixed in Lean.
- No claim about trained transformers.
