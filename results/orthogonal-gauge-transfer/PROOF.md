# RMSNorm orthogonal gauge invariance, optimal scalar rescaling, orthogonal-transport consistency, FFN-to-GLU identity, and linear CKA

## Setting

Real matrices and vectors. `Q` is *orthogonal* when `Q^T Q = I` (square, hence also `Q Q^T = I`).
`RMSNorm_eps(x) = x / sqrt(eps + ||x||^2/d)`. For data matrices `X : n x p`, `Y : n x q` (rows are the
same `n` examples; columns are features, assumed **column-centred** for the intended use of CKA), linear
CKA (Kornblith et al. 2019, eq. 4) is
`CKA(X,Y) = ||X^T Y||_F^2 / (||X^T X||_F ||Y^T Y||_F)`.
The *direct-transfer error* between representations of equal shape is `||X - Y||_F^2` (using one
representation in place of the other with no fitted map). This is a definition chosen here to make the
decoupling statement precise, not a quantity from the literature.

## Results

1. **RMSNorm equivariance and residual-stream gauge** (SliceGPT, Ashkboos et al. 2024, Sec. 3): for orthogonal
   `Q`, `||Qx||^2 = ||x||^2`, `RMSNorm(Qx) = Q RMSNorm(x)`, and
   `Q^T (Q W_out) f((W_in Q^T) RMSNorm(Qx)) = W_out f(W_in RMSNorm(x))` for every `f`.
   Lean: `rmsnorm_orthogonal_equivar`. (Elementary.)
2. **Optimal scalar rescaling** (one-parameter least squares; this is *not* the orthogonal Procrustes problem):
   for `u != 0`, `s* = <u,y>/||u||^2` satisfies `||s u - y||^2 = ||s* u - y||^2 + (s - s*)^2 ||u||^2` for all `s`.
   Lean: `optimal_scalar_scale_pythagoras` (renamed from `scaled_procrustes_opt_scale`).
3. **Transport consistency** (elementary): for orthogonal `Omega_m`, `T_{m->n} = Omega_n Omega_m^T` has
   `T_{m->m} = I` and `T_{b->c} T_{a->b} = T_{a->c}`; and if `T_BC` is `L`-Lipschitz,
   `||T_BC(T_AB x) - z|| <= L ||T_AB x - y|| + ||T_BC y - z||`. Lean: `chained_transfer_triangle`.
4. **FFN-to-GLU identity and block drop** (elementary): with gate `W_gate = 0`, `b_gate = c 1`, `sigma(c) != 0`
   and value weights `W/sigma(c)`, `b/sigma(c)`, the GLU coordinate equals `W x + b`; and if `||u|| = ||u+f|| = r`,
   `<u,u+f> = r^2 cos(theta)` then `||f||^2 = 2 r^2 (1 - cos theta)`. Lean: `glu_morph_exact_equivalence`.
5. **Linear CKA: invariance** (Kornblith et al. 2019, Sec. 3): for orthogonal `Q`, `R` and `c, c' != 0`,
   `CKA(c X Q, c' Y R) = CKA(X, Y)`. Lean: `cka_orthogonal_scale_invariant` (support: `frobSq_orth_mul_left`,
   `frobSq_orth_mul_right`, `frobSq_smul`, `gram_transform`, `frobSq_gram_transform`, `frobSq_eq_trace`).
6. **CKA does not control direct transfer:** if `X != 0` (`||X||_F^2 > 0`) then `CKA(X, X) = 1`
   (`cka_self_eq_one`); for `Y = -X`: `CKA(X,Y) = 1` and `||X - Y||_F^2 = 4 ||X||_F^2`; and for every bound `B`
   there is `c != 0` with `CKA(X, cX) = 1` and `||X - cX||_F^2 > B` (`||X - cX||_F^2 = (1-c)^2 ||X||_F^2`).
   Lean: `cka_direct_transfer_decoupling`. Concrete instance (`n = 2`, one feature, `X = (1,-1)^T`, centred, `||X||_F^2 = 2`):
   `CKA = 1`, direct-transfer error `8`: `cka_decoupling_instance`.

## Proofs

1. `||Qx||^2 = x^T Q^T Q x`; scalar factor commutes with `Q`; `(W_in Q^T) Q = W_in`, `Q^T Q W_out = W_out`.
2. Expand `||t u - y||^2 = t^2||u||^2 - 2t<u,y> + ||y||^2` and complete the square.
3. Associativity and `Omega^T Omega = I`; triangle inequality with the Lipschitz bound.
4. Algebra `sigma(c) * (W x/sigma(c) + b/sigma(c)) = W x + b`; expand `||u+f||^2` and `<u,u+f>`.
5. `(cXQ)^T (c'YR) = c c' Q^T (X^T Y) R`; `||Q^T M R||_F^2 = ||M||_F^2` for orthogonal `Q`, `R` (trace cyclicity,
   `Q Q^T = I`); likewise for `X^T X`, `Y^T Y` with scalars `c^2`, `c'^2` (their norms square-root to `c^2`, `c'^2`); the factors cancel.
6. `CKA(X,X) = ||X^T X||_F^2 / ||X^T X||_F^2 = 1` when `X^T X != 0`, which follows from `||X||_F^2 = tr(X^T X) > 0`;
   then apply 5 with `Q = R = I`, `c = 1`, and compute `X - cX = (1-c) X`. If `X` is centred then so is `cX`, `-X`, so the examples
   are legitimate CKA inputs; the Lean theorem itself does not require centring.

## Novelty and prior work

Known. Invariance of CKA to orthogonal transformations and isotropic scaling is stated and proved in
Kornblith et al. 2019 (Sec. 3 and Appendix); RMSNorm/orthogonal gauge is the computational-invariance
argument of SliceGPT (arXiv 2401.15024) and QuaRot (arXiv 2404.00456); items 2-4 are elementary. The
observation that CKA `= 1` is compatible with arbitrarily large `||X - Y||_F` is immediate from the
invariances. Novelty: **known**; no new research claim. No novelty search was performed.

## Verification

Lean: `formal/Formal/Stats/OrthoGauge.lean`. Python: `solved/ortho_gauge.py`, `tests/test_ortho_gauge.py`:
exact rational CKA squared (`CKA^2` is rational) computed two independent ways (feature-space formula and
the kernel formula `tr(KL)^2/(tr(K^2) tr(L^2))` with `K = XX^T`, `L = YY^T`), invariance checks with exact rational
orthogonal matrices (Pythagorean rotations, permutation, reflection) and scalings including negative ones, the
decoupling example with exact errors, CKA values `0` and `1/16` for hand-computed unrelated pairs,
a property check `0 <= CKA^2 <= 1` on random centred data (not proved in Lean), input validation
(non-centred, zero representation, non-orthogonal `Q`, shape mismatch).

## Scope and limitations

- `CKA <= 1` (a Cauchy-Schwarz fact, Kornblith et al.) is not formalized; only used as a Python property test.
- CKA is defined by its formula for any pair of matrices; centring is a precondition of the intended use, not enforced in Lean.
- Result 6 shows CKA does not control the *identity-map* transfer error; a fitted (e.g. linear regression) transfer map would
  behave differently, and nothing is claimed about it.
- Results 1, 3, 4 are elementary identities; nothing about trained models or quantization is claimed.
- The orthogonal Procrustes problem (Schoenemann 1966) is not formalized.
