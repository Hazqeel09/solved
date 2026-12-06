# Split leakage, design effect, isotropic projection nulls, McShane-Whitney envelopes and ridge leave-one-out

## Setting

- Scaffold model (modelling assumption, definitions in Lean): scaffolds `g` in a finite set `s`, integer sizes `m_g >= 1`, `N = sum m_g`, `mbar = N/|s|`. Each molecule is in training independently with probability `f in (0,1)`. A test molecule with `m_g - 1` scaffold-mates has a training mate with probability `coll_g = 1 - (1-f)^(m_g-1)`. `p_coll = (1/N) sum m_g coll_g`, `p_unif = (1/|s|) sum coll_g`. A scaffold-memorizer is assumed to have risk `R_in` on collided test points and `R_ood` otherwise, so `R_rand := (1 - p_coll) R_ood + p_coll R_in`.
- Clusters: `G` clusters of `m` observations, variance `sigma^2`, correlation `rho` inside a cluster, 0 across: `clusterCov`. `deff = 1 + (m-1) rho` and `N_eff = G m/deff` are definitions.
- Projection null: `P` symmetric idempotent `n x n`; a finite label ensemble `(w, y)` with `sum_w w y_i y_j = sigma^2 delta_ij` (isotropy; hypothesis).
- Lipschitz data: pseudometric space `X`, points `x_i`, values `y_i`, `L >= 0`, `|y_i - y_j| <= L d(x_i, x_j)`.
- Ridge: rows `x_j in R^p`, penalty `lam >= 0`, `A = lam I + sum_j x_j x_j^T`, `b = sum_j y_j x_j`, `beta_hat = A^-1 b`, leverage `h_i = x_i^T A^-1 x_i`.

## Results

1. (Scaffold leakage under the model; Chebyshev's sum inequality) `Formal.Stats.SplitLeakage.scaffold_leakage_floor`. (a) `R_ood - R_rand = p_coll (R_ood - R_in)` (**by definition of `R_rand`**); (b) `p_unif <= p_coll`; (c) `p_unif <= 1 - (1-f)^(mbar-1)`; (d) `f (1 - 1/mbar) <= p_coll`.
2. (Kish 1965, Survey Sampling) (a) `kish_cluster_design_effect`: for `rho in [0,1]`, `1 <= deff <= m`, `varMean = sigma^2/N_eff`, `G <= N_eff <= G m`, `N_eff = G` at `rho = 1` (**algebra of the defined `N_eff`**). (b) `kish_design_effect_from_covariance`: with covariance `clusterCov`, `Var(mean) = (sum_{a,b} cov(a,b))/(G m)^2 = (sigma^2/(G m))(1 + (m-1) rho)` and `sigma^2/Var(mean) = G m/(1+(m-1) rho)` (for `rho >= 0`, `G, m > 0`). This derives the design effect.
3. (Quadratic-form expectation; standard, cf. Seber and Lee 2003) `isotropic_projection_energy`. Under the isotropy hypothesis, `E||P y||^2 = sigma^2 tr P`, `E||y||^2 = sigma^2 n`, so the ratio of expectations is `tr P/n`. This is **not** `E[R^2]` (a ratio inside the expectation can differ even for isotropic ensembles: `n = 2`, `P = e_1 e_1^T`, `y = (+-2, 0)` w.p. `1/8` each and `(0, +-2/sqrt 3)` w.p. `3/8` each have `E[y y^T] = I` but `E[R^2] = 1/4` while `tr P/n = 1/2`), and it is **not** a Y-randomization null: permutation ensembles of a fixed vector are not isotropic (Python shows `E||Py||^2` differs).
4. (McShane 1934; Whitney 1934) `mcshane_whitney_minimax`. `f_-(z) = max_i (y_i - L d(z,x_i))`, `f_+(z) = min_i (y_i + L d(z,x_i))` (`n >= 1`): `f_- <= f_+`; every `L`-Lipschitz interpolant `f` has `f_- <= f <= f_+`; both envelopes interpolate and are `L`-Lipschitz; `(f_+ - f_-)(z)/2 <= L d(z, x_i)` for all `i`; the midpoint has distance `(f_+ - f_-)/2` to both envelopes; every real `yhat` has `max(|yhat - f_-|, |yhat - f_+|) >= (f_+ - f_-)/2`; equality of that max with `(f_+ - f_-)/2` forces `yhat = (f_- + f_+)/2` (uniqueness); and for every `L`-Lipschitz interpolant `f`, `|yhat - f(z)| <= max(|yhat - f_-(z)|, |yhat - f_+(z)|)`, so the worst case over the whole class equals the max over the two envelopes.
5. (Ridge/OLS leave-one-out; Allen 1974; derivation via the Sherman-Morrison idea, Sherman and Morrison 1950) `ridge_loo_identity`. If `det A` is a unit and `beta_loo` solves the normal equations of the data without observation `i`, then `(1 - h_i)(y_i - x_i^T beta_loo) = y_i - x_i^T beta_hat`, and if `h_i != 1` then `y_i - x_i^T beta_loo = (y_i - x_i^T beta_hat)/(1 - h_i)`. No self-consistency hypothesis.
6. `ridge_leverage_bounds`. For `lam > 0`: `0 <= h_i < 1`. (`ridgeGram_det_isUnit` shows `A` is invertible for `lam > 0`.)
7. `ridge_training_mse_le_loo_mse`. For `lam > 0` and `beta_loo(i)` solving the leave-`i`-out normal equations for each `i`: `sum_i (y_i - x_i^T beta_hat)^2 <= sum_i (y_i - x_i^T beta_loo(i))^2`.
8. (Conditional, kept for comparison) `loo_residual_of_self_consistent_smoother`. For a matrix `H` with `H_ii < 1` and vectors `yloo` satisfying the **hypothesis** `yloo_i = sum_{j != i} H_ij y_j + H_ii yloo_i`, `y_i - yloo_i = (y_i - yhat_i)/(1 - H_ii)`, and if all `H_ii >= 0` the training sum of squares is at most the LOO one. The hypothesis is the claimed identity restated; Results 5 to 7 are the derived statements.

## Proofs

1 (b) Chebyshev: `coll_g` is nondecreasing in `m_g`, so `sum_{g,g'} (m_g - m_g')(coll_g - coll_g') >= 0`, which expands to `|s| sum m_g coll_g >= N sum coll_g`. (c) Tangent-line (Jensen) bound for the convex function `x -> (1-f)^(x-1)` at `mbar`, averaged (`sum (m_g - mbar) = 0`). (d) `m coll >= f (m-1)`: equality at `m = 1`; for `m >= 2` use `(1-f)^(m-1) <= 1-f`. Sum and divide by `N`.

2 (b) `clusterCov a b = rho sigma^2 [a.1 = b.1] + (1-rho) sigma^2 [a = b]`; row sums are `sigma^2 (rho m + 1 - rho)`; there are `G m` rows.

3 Expand `||P y||^2 = sum_{i,j,k} P_ij P_ik y_j y_k`, apply isotropy, use symmetry and idempotence: `sum_i (P^2)_ii = tr P`.

4 Bracketing: `f(z) >= y_i - L d(z,x_i)` from Lipschitz at `x_i` and `f(x_i) = y_i`. `f_- <= f_+` from consistency and the triangle inequality. Interpolation: `i`-th term at `z = x_i` is `y_i`, and `f_- <= f_+`. Lipschitz: a max/min of `L`-Lipschitz functions. Minimax: for any `yhat`, `max(|yhat - f_-|, |yhat - f_+|) >= (f_+ - f_-)/2` by the triangle inequality, equality iff `yhat` is the midpoint. Class worst case: `f(z)` lies in `[f_-, f_+]`, and `|yhat - .|` is convex.

5 Let `r = y_i - x_i^T beta_loo`, `v = A^-1 x_i`. Full and leave-out Gram matrices differ by `x_i x_i^T` and right-hand sides by `y_i x_i`, so `A beta_loo = b - r x_i`. Apply `A^-1`: `beta_loo = beta_hat - r v`. Hence `x_i^T beta_loo = x_i^T beta_hat - r h_i`, i.e. `(1-h_i) r = y_i - x_i^T beta_hat`. No inversion of the leave-out matrix is needed.

6 With `v = A^-1 x_i`: `h_i = x_i^T v = v^T A v = lam v^T v + sum_j (x_j^T v)^2 >= 0`; the `j = i` term is `h_i^2`, so `h_i >= lam v^T v + h_i^2`. If `h_i >= 1` then `h_i^2 >= h_i` and `lam v^T v <= 0`, so `v = 0`, `h_i = 0`, a contradiction. Invertibility: `A v = 0` gives `lam v^T v + sum (x_j^T v)^2 = 0`, so `v = 0`.

7 Result 5 gives `(y_i - yhat_i)^2 = (1-h_i)^2 (y_i - ytilde_i)^2 <= (y_i - ytilde_i)^2` since `0 <= h_i < 1`.

## Novelty and prior work

Known. Result 1: size-weighted vs uniform averages (Chebyshev's sum inequality) and Jensen, applied to a standard scaffold-collision model (cf. Bemis and Murcko 1996 for scaffolds); Result 2: Kish 1965; Result 3: standard quadratic-form moment; Result 4: McShane 1934, Whitney 1934; Results 5 to 7: the PRESS/leverage identity of Allen 1974 (derivation via Sherman-Morrison 1950 in solved-system form). Y-randomization as a QSAR practice: Rucker, Rucker and Meringer 2007 (motivation only, not proved here; their ensemble is permutation-based and is not the isotropic ensemble above). Novelty: known.

## Verification

Lean: `formal/Formal/Stats/SplitLeakage.lean`. Python (`solved/split_leakage.py`, `tests/test_split_leakage.py`): collision rate from enumeration of all train/test assignments; Chebyshev/Jensen/floor on random size profiles; design effect from a full covariance matrix; Rademacher-ensemble check of `E||Py||^2 = sigma^2 tr P` with an exact hat matrix, and a permutation-ensemble counterexample; McShane envelopes against exhaustive enumeration of integer-valued 1-Lipschitz functions on a path metric (with uniqueness of the midpoint); exact-fraction ridge/OLS refits for the LOO identity and the MSE ordering, plus the leverage-1 / singular edge cases.

## Scope and limitations

- Result 1(a) and Result 2(a) are definitional identities; the collision model is an assumption.
- Result 3 needs isotropy; it is a ratio of expectations, not `E[R^2]`, and permutation nulls (Y-randomization) are outside.
- Results 5 to 7 are for ridge/OLS with the stated Gram matrix; no weights, no intercept handling beyond including a constant column.
- Result 6 and 7 need `lam > 0`; for OLS (`lam = 0`) Result 5 holds under invertibility and `h_i != 1`.
