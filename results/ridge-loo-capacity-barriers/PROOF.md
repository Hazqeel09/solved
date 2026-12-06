# Ridge optimality, Sherman-Morrison, spectral degrees of freedom, OBS pruning, and the Eckart-Young-Mirsky theorem

Note on the identifier: the entry id contains "loo" for historical reasons. **This entry contains no
leave-one-out theorem.** Ridge LOO identities (via Sherman-Morrison) are not proved here.

## Setting

Real scalars. `X : n x p`, `y in R^n`, `lam >= 0`. `J(w) = ||Xw - y||^2 + lam ||w||^2`.
For the Eckart-Young-Mirsky (EYM) theorem: `E`, `F` finite-dimensional real inner-product spaces,
`T : E -> F` linear, `sigma_0 >= sigma_1 >= ...` the singular values of `T` (square roots of the
eigenvalues of `T*T`, Mathlib's `LinearMap.singularValues`), `n = dim E`. The Hilbert-Schmidt squared
norm of `M : E -> F` is `||M||_HS^2 = sum_i ||M b_i||^2` for any orthonormal basis `(b_i)` of `E`
(basis-independent); for matrices with the standard basis it is the squared Frobenius norm
`sum_ij M_ij^2`. `df(lam)` in result 3 is **defined** as `sum_j s_j/(s_j + lam)` for given
non-negative `s_j` (the Gram eigenvalues); its identification with `tr(X (X^T X + lam I)^{-1} X^T)` is not proved here.

## Results

1. **Ridge optimality** (Hoerl-Kennard 1970): if `wHat` satisfies the normal equations
   `X^T (X wHat - y) + lam wHat = 0` and `lam >= 0`, then for every `w`:
   `J(w) = J(wHat) + ||X(w - wHat)||^2 + lam ||w - wHat||^2`, hence `J(wHat) <= J(w)`.
   Lean: `ridge_normal_global_opt`. (Existence of `wHat` is not part of the statement.)
2. **Sherman-Morrison** (Sherman-Morrison 1950; Bartlett 1951): if `A Ainv = Ainv A = I` and
   `d = 1 + s v^T Ainv u != 0` then `(A + s u v^T)^{-1} = Ainv - (s/d) (Ainv u)(v^T Ainv)` (two-sided).
   Lean: `sherman_morrison_inv_exact`.
3. **Monotonicity of spectral df and shrinkage:** for `s_j >= 0`, `0 < lam1 <= lam2`:
   `0 <= df(lam2) <= df(lam1) <= p` and `sum (c_j/(s_j+lam2))^2 <= sum (c_j/(s_j+lam1))^2`.
   Lean: `hat_df_monotone_bounds`.
4. **Optimal Brain Surgeon** (Hassibi-Stork 1993): for symmetric PSD `H` with inverse `Hinv`,
   `Hinv_qq > 0`, the update `delta* = -(w_q/Hinv_qq) Hinv e_q` satisfies `delta*_q = -w_q`, has quadratic
   cost `w_q^2/(2 Hinv_qq)`, and minimizes `(1/2) delta^T H delta` over all `delta` with `delta_q = -w_q`.
   Lean: `obs_quadratic_pruning`. (The quadratic model of the loss is the modelling assumption of OBS, not derived here.)
5. **Eckart-Young-Mirsky in the Frobenius/Hilbert-Schmidt norm** (Eckart-Young 1936; Mirsky 1960;
   Horn-Johnson, *Matrix Analysis*, Thm 7.4.9.1):
   (a) every linear `S` with `rank S <= r` satisfies `sum_{j >= r} sigma_j(T)^2 <= ||T - S||_HS^2`
   (`eym_lower_bound`);
   (b) there exists `S` with `rank S <= r` and `||T - S||_HS^2 = sum_{j >= r} sigma_j(T)^2` (`eym_attained`;
   the proof exhibits the truncated SVD, but the Lean statement is the existential);
   (c) hence `min { ||T-S||_HS^2 : rank S <= r } = sum_{j>=r} sigma_j^2` (`eym_min_value`), and for `r = 0`,
   `||T||_HS^2 = sum_j sigma_j^2` (`hsSq_eq_sum_singularValues`);
   (d) for real `m x n` matrices `A` (singular values of `toEuclideanLin A`): every `B` with
   `rank B <= r` has `sum_{j>=r} sigma_j^2 <= sum_ij (A_ij - B_ij)^2`, and some `B` of rank `<= r` attains it
   (`eym_matrix`).
6. **Lemma (SVD-form floor)** `rank_floor_orthonormal_targets`: if `u_0..u_{m-1}` are orthonormal,
   `sigma` is non-negative non-increasing and `yHat_j` lie in an `r`-dimensional subspace, then
   `sum_{j>=r} sigma_j^2 <= sum_j ||sigma_j u_j - yHat_j||^2`. This is the Bessel-plus-rearrangement
   step used in 5(a); on its own it is not the EYM theorem (the target is already in SVD form).

## Proofs

1. Expand `J(wHat + d)`; the cross term is `2 d^T (X^T(X wHat - y) + lam wHat) = 0`.
2. Multiply out `B * Binv`, using `A Ainv = I`; same on the other side.
3. Termwise monotonicity of `t -> s/(s+t)` and `t -> (c/(s+t))^2`, and `s/(s+lam) <= 1`.
4. Write `delta = delta* + eta` with `eta_q = 0`; `delta*` is `H`-orthogonal to `eta` because `H Hinv e_q = e_q`,
   so the cost is `delta*^T H delta* + eta^T H eta >= delta*^T H delta*`.
5. (a) Let `v_0..v_{n-1}` be the orthonormal eigenbasis of `T*T` (eigenvalues `sigma_j^2`, descending).
   Then `<T v_i, T v_j> = sigma_i^2 [i = j]`, so `u_j = T v_j / sigma_j` (for `sigma_j > 0`, `j < K = rank T`)
   are orthonormal. By basis independence, `||T - S||_HS^2 = sum_i ||T v_i - S v_i||^2`, and `S v_i` lies in
   the range of `S`, of dimension `d <= r`. Apply result 6 on the `K` indices with `sigma_j > 0` (the remaining terms
   are `>= 0` and `sigma_j = 0` for `j >= K`); if `K <= d` the tail is `0`. Basis independence:
   `||M||_HS^2 = sum_k ||M^* f_k||^2` for any orthonormal basis `f` of `F`, by Parseval twice.
   (b) Take `S = sum_{j<r} <v_j, .> T v_j`; then `(T - S) v_i = 0` for `i < r` and `= T v_i` otherwise, so
   the cost is `sum_{i>=r} sigma_i^2`; the range is spanned by `<= r` vectors.
   (d) specialise to `toEuclideanLin`, using `rank B = dim range`.
   6. Orthogonal projection onto the span of an orthonormal basis `e` of the subspace gives
   `||sigma_j u_j - yHat_j||^2 >= sigma_j^2 (1 - sum_l <u_j,e_l>^2)`; Bessel gives `sum_j sum_l <u_j,e_l>^2 <= r`,
   and since `sigma_j^2` is non-increasing a bathtub (rearrangement) argument yields the tail bound.

## Novelty and prior work

All results are textbook: ridge (Hoerl-Kennard 1970), Sherman-Morrison (1950), OBS (Hassibi-Stork 1993),
EYM (Eckart-Young 1936, Mirsky 1960). Novelty: **known**; the contribution is formalization. Mathlib
(checked 2026-12-06 in the pinned version) contains the singular values and the spectral theorem but no
Eckart-Young-Mirsky theorem (grep for "Eckart" returns nothing); this entry's `EckartYoung.lean` appears to be the
first Lean statement of EYM here, but the search of external Lean libraries was not exhaustive.

## Verification

Lean: `formal/Formal/Stats/RidgeCapacity.lean`, `formal/Formal/Stats/EckartYoung.lean`. Python
`solved/ridge_capacity.py`, `tests/test_ridge_capacity.py`: exact rational matrices built from explicit
rational orthogonal factors; truncated SVD attains the tail exactly; brute-force search over all rank-1
matrices `x y^T` on a rational grid for a `2 x 2` matrix (floor holds for every candidate and is attained);
random rank-`r` factorizations never beat the floor; singular values cross-checked against `sympy`;
rank computed by exact Gaussian elimination.

## Scope and limitations

- No LOO result. `df` is a defined formula (see Setting). Ridge result 1 assumes a solution of the normal equations.
- EYM is stated for the Frobenius/Hilbert-Schmidt norm only (not the spectral norm, nor general unitarily invariant norms).
- Uniqueness of the minimizer is not claimed (it fails when `sigma_{r-1} = sigma_r`).
- Real scalars only.
