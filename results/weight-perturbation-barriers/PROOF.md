# Weight-perturbation bounds: Schur norm certificate, layer and depth propagation, quantization ceiling, Net2WiderNet widening, argmax margin

## Setting

All objects are real. `A : m x n` matrices act on `x in R^n`; `||x||_2` is the Euclidean norm;
`||A||_1` is the maximum absolute column sum and `||A||_inf` the maximum absolute row sum.
`ReLU` acts coordinatewise. No modelling assumptions beyond the stated hypotheses; this is pure
inequality/identity material about finite-dimensional real vectors.

## Results

1. **Schur-test bound** (Horn-Johnson, *Matrix Analysis*, 2nd ed., Section 5.6): for all real `A`, `x`:
   `||A x||_2^2 <= ||A||_1 ||A||_inf ||x||_2^2`. Lean: `Formal.Stats.WeightPerturb.schur_spectral_bound`.
2. **Affine + ReLU layer drift** (elementary; cf. Bartlett-Foster-Telgarsky 2017, Section 3 on layerwise Lipschitz composition
   telescoping): if `||W' v|| <= L_W' ||v||` and `||(W'-W) v|| <= L_D ||v||` for all `v`, then
   `||ReLU(W'x'+b') - ReLU(Wx+b)|| <= L_W' ||x'-x|| + L_D ||x|| + ||b'-b||`.
   Lean: `Formal.Stats.WeightPerturb.relu_layer_error_bound`.
3. **Depth recursion and residual ceiling** (elementary, discrete Gronwall): if `e_0 = 0`,
   `e_{k+1} <= L_k e_k + eps_k`, `L_k >= 0`, then `e_N <= sum_{l<N} eps_l prod_{l<j<N} L_j`;
   for `alpha_j >= 0`, `prod_{j<N}(1+alpha_j) <= exp(sum_{j<N} alpha_j)`.
   Lean: `Formal.Stats.WeightPerturb.deep_composition_error`.
4. **Quantization ceiling** (elementary): if `|DW_ij| <= D/2` for all entries (`D >= 0`), then
   `sum_ij DW_ij^2 <= m n D^2/4` and `||DW||_1 ||DW||_inf <= m n D^2/4`.
   Lean: `Formal.Stats.WeightPerturb.quantization_error_ceiling`.
5. **Function-preserving widening (Net2WiderNet)** (Chen-Goodfellow-Shlens 2016, Section 2.3 (Algorithm 1)): for a
   one-hidden-layer network with `n` hidden units, any surjection `g : [n'] -> [n]`, new unit `i`
   copying incoming weights/bias of unit `g(i)` and outgoing weight `U_{a,g(i)} / #g^{-1}(g(i))`,
   the output coordinate `a` is unchanged for every input `x` and every activation `sigma`.
   Lean: `Formal.Stats.WeightPerturb.net2wider_function_preserving`.
6. **Argmax margin stability and attainment of the margin threshold**: if
   `z_y - z_j > 2 delta` for all `j != y` and `|z'_k - z_k| <= delta`, then `z'_j < z'_y` for
   all `j != y`; and for every `delta >= 0` there exist logits `a` (two classes) with margin exactly
   `2 delta` and a perturbation of size `<= delta` that creates a tie (so the strict threshold
   `2 delta` cannot be lowered). Lean: `Formal.Stats.WeightPerturb.argmax_margin_stability`.

## Proofs

1. Row `i`: `|(Ax)_i| <= sum_j |A_ij||x_j|`; Cauchy-Schwarz with weights `|A_ij|` gives
   `(Ax)_i^2 <= (sum_j |A_ij|)(sum_j |A_ij| x_j^2) <= ||A||_inf sum_j |A_ij| x_j^2`. Summing over `i` and
   swapping sums, `sum_i |A_ij| <= ||A||_1`, so `||Ax||^2 <= ||A||_inf ||A||_1 ||x||^2`.
2. ReLU is 1-Lipschitz coordinatewise, hence in `l2`. Write
   `W'x'+b' - (Wx+b) = W'(x'-x) + (W'-W)x + (b'-b)` and apply the triangle inequality and the two
   operator bounds.
3. Induction on `N`: `e_{N+1} <= L_N e_N + eps_N` and the induction hypothesis (with `L_N >= 0`) give the
   sum, using `prod_{Ico(l+1,N+1)} = prod_{Ico(l+1,N)} * L_N` for `l < N`. For the product,
   `1 + a <= e^a` and induction.
4. Each squared entry is `<= (D/2)^2`; sum over `m n` entries. Row sums `<= n D/2`, column sums
   `<= m D/2`, multiply.
5. Group the sum over new units by the fibre of `g`: `sum_i F(g i)/c(g i) = sum_j sum_{i in g^{-1}(j)} F(j)/c(j) = sum_j F(j)`
   because each fibre has `c(j) > 0` elements (surjectivity) and `F(j) = U_{a j} sigma(h_j)`. The copied
   incoming weights give `h'_i = h_{g(i)}`. The `k`-copy widening of one neuron is the special case.
6. `z'_y >= z_y - delta > z_j + delta >= z'_j`. Witness: `a = (2 delta, 0)`, `a' = (delta, delta)`.

## Novelty and prior work

Everything here is classical or standard: Schur-test bound (Horn-Johnson Section 5.6), Lipschitz/telescoping
layer bounds (e.g. Bartlett-Foster-Telgarsky 2017), Net2WiderNet (Chen et al. 2016), margin
robustness. The contribution is a Lean formalization and an exact-rational Python cross-check.
Novelty: **known**. No new research claim is made. Search record (2026-12-06): the cited primary
sources above were checked (Crossref/arXiv titles verified); no attempt at a novelty search was needed
because no novelty is claimed.

## Verification

Lean module `formal/Formal/Stats/WeightPerturb.lean` (kernel-checked, no `sorry`). Python
`solved/weight_perturbation.py`, `tests/test_weight_perturbation.py`: exact `Fraction` checks, the
quantization ceiling against actual round-to-nearest on a grid (independent oracle), the Schur
bound on random integer matrices and vectors, and Net2WiderNet against brute-force evaluation of the
original and widened networks for several non-linear activations and random surjections.

## Scope and limitations

- The quantization ceiling is the trivial entrywise bound; it is stated because it is used in
  applications, not because it is deep. The previous "widening" statement (a scalar identity
  `sum_r (u/k) sigma(h) = u sigma(h)`) was trivial and has been replaced by result 5.
- Result 3 assumes the recursion as a hypothesis (`hstep`); no network is derived from it.
- No claim is made about the tightness of results 1-4; only the threshold in 6 is shown attained.
- Results 1-6 are about worst-case certificates, not about trained-network performance.
