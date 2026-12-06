# Null-space constrained linear edits: least-norm solutions of linear constraints

Textbook linear algebra in a real inner-product space. This is not a model of any language model; weight
editing (ROME, Meng et al. 2022, arXiv:2202.05262; AlphaEdit, Fang et al. 2024, arXiv:2410.02355) is
motivation only.

## Setting

`E` a real inner-product space. Base weight `w`, edit key `k`, target value `v`, preserved keys
`p_1, ..., p_m`. An edit is a vector `w'` read through `x |-> <w', x>`. Constraints: `<w', p_j> = <w, p_j>`
for all `j` (preservation) and `<w', k> = v` (target). "Cost" is `||w' - w||^2`. In results 3 and 4,
`k = kPar + kPerp` with `kPar = sum_j c_j p_j` (so `kPar` is in the span of the preserved keys),
`<kPerp, p_j> = 0` for all `j`, and `kPerp != 0`. No linear independence of the `p_j` is needed in Lean;
the Python implementation does require it (it solves a Gram system).

## Results

1. (Elementary) For linear maps `W, D : E -> F`, `P : E -> E` with `P x_i = 0` for all `i`:
   `(W + D P)(x_i) = W(x_i)`. `nullspace_zero_drift`.
2. (Least-norm solution of one linear constraint; Luenberger 1969, ch. 3, projection theorem) For `k != 0`, put
   `w* = w + ((v - <w,k>)/||k||^2) k`. Then `<w*,k> = v`, and for every `w'` with `<w',k> = v`,
   `||w'-w||^2 = ||w*-w||^2 + ||w'-w*||^2`; `w*` is the unique minimiser (any `w'` with
   `||w'-w|| <= ||w*-w||` equals `w*`). `min_norm_rank1_edit`, `min_norm_rank1_unique`.
3. (Component of `k` orthogonal to the preserved span) With `wStar = w + (delta/||kPerp||^2) kPerp`,
   `delta = v - <w,k>`: all `<wStar,p_j> = <w,p_j>`, `<wStar,k> = v`, `||wStar-w||^2 = delta^2/||kPerp||^2`
   and `delta^2/||k||^2 <= ||wStar-w||^2`. `null_proj_rank1_edit`.
4. (Constrained least norm) Under the hypotheses of 3, for every `w'` meeting all constraints,
   `||w'-w||^2 = ||wStar-w||^2 + ||w'-wStar||^2`, so `wStar` is the minimum-norm edit that preserves all keys
   and hits the target (unique: any feasible `w'` with `||w'-w|| <= ||wStar-w||` equals `wStar`, `null_proj_rank1_unique`); and `||wStar-w||^2 ||k||^2 = (||k||^2/||kPerp||^2) delta^2`, i.e. the cost equals the
   unconstrained minimum `delta^2/||k||^2` times `||k||^2/||kPerp||^2`. `null_proj_rank1_optimal`.
5. (Elementary) For `w_1 = w + a_1 u_1`, `w_2 = w_1 + a_2 u_2`: `<w_2,k_1> - <w_1,k_1> = a_2 <u_2,k_1>` and
   `||w_2-w||^2 = a_1^2||u_1||^2 + a_2^2||u_2||^2 + 2 a_1 a_2 <u_1,u_2>`. `seq_edit_orthogonality`.
   The drift on `k_1` vanishes iff `a_2 = 0` or `<u_2,k_1> = 0`. `seq_edit_zero_drift_iff`.
6. (Elementary; one direction only) If `k = sum c_j p_j` then every `w'` preserving all `<.,p_j>` has
   `<w',k> = <w,k>`; so no preserving edit reaches a target `v != <w,k>`. `edit_capacity_wall`.
   The converse (feasibility when `k` is outside the span) is not formalized.

## Proofs

(1) Substitute. (2) `<w*,k> = <w,k> + delta = v`; `w*-w` is parallel to `k` and `<w'-w*,k> = 0`, so the
cross term in the expansion of `||(w*-w)+(w'-w*)||^2` vanishes; uniqueness from `||w'-w*||^2 = 0`.
(3) `<kPerp,p_j> = 0` and `<kPerp,k> = ||kPerp||^2` (as `<kPar,kPerp> = 0`); norm of a scalar multiple;
`||k||^2 = ||kPar||^2 + ||kPerp||^2 >= ||kPerp||^2`. (4) For a feasible `w'`, `d = w'-wStar` satisfies
`<d,p_j> = 0` (both preserve `p_j`), hence `<d,kPar> = 0`, and `<d,k> = v - v = 0`, so `<d,kPerp> = 0`;
`wStar-w` is parallel to `kPerp`, so the cross term vanishes. `<kPar,kPerp> = sum c_j <p_j,kPerp> = 0`.
(5) Expand. (6) Linearity of the inner product.

## Novelty and prior work

Known (all results). Least-norm solutions of linear constraints: Luenberger, Optimization by Vector Space
Methods (1969), minimum-norm chapter (projection theorem); section number not checked. Rank-one edits with a covariance-weighted key appear in
ROME (Meng et al. 2022); null-space projection of an update appears in AlphaEdit (Fang et al. 2024); neither
paper is formalized here. The identities above are not claimed new.

## Verification

Lean module `formal/Formal/Stats/NullspaceEdit.lean`. Python `solved/nullspace_edit.py`,
`tests/test_nullspace_edit.py`: exact rational matrices; the constrained edit is compared with the
normal-equation solution `w + A^T (A A^T)^{-1}(b - A w)` on random dimensions and constraint sets;
optimality against feasible competitors displaced along a hand-computed kernel; cost ratio `25/16`;
capacity wall, dependent preserved keys (singular Gram system) and dimension mismatch rejected.

## Scope and limitations

Nothing is claimed about neural networks, factual-recall editing, or the effectiveness of any method.
Real inner-product spaces only (no covariance-weighted inner product).
