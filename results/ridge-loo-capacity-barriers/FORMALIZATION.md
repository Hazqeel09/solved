# Formalization notes: `ridge-loo-capacity-barriers`

- Modules: `formal/Formal/Stats/RidgeCapacity.lean` (namespace `Formal.Stats.RidgeCapacity`) and
  `formal/Formal/Stats/EckartYoung.lean` (namespace `Formal.Stats.EckartYoung`, new; imports `RidgeCapacity`).
- Toolchain: Lean 4.34.1, Mathlib (pinned in `formal/lake-manifest.json`).

| PROOF.md result | Lean theorem | Content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Stats.RidgeCapacity.ridge_normal_global_opt` | `lam >= 0`, `wHat` satisfying normal equations (hypothesis `hnorm`): exact excess identity and `ridgeObj wHat <= ridgeObj w`. |
| 2 | `Formal.Stats.RidgeCapacity.sherman_morrison_inv_exact` | `A * Ainv = 1`, `Ainv * A = 1`, `denom != 0`: two-sided inverse of `A + s * vecMulVec u v`. |
| 3 | `Formal.Stats.RidgeCapacity.hat_df_monotone_bounds` | `s2 j >= 0`, `0 < lam1 <= lam2`; `effectiveDf` is a defined formula. |
| 4 | `Formal.Stats.RidgeCapacity.obs_quadratic_pruning` | `H` symmetric PSD, `H * Hinv = 1`, `Hinv q q > 0`: value `w_q^2/(2 Hinv q q)` and global minimality among `delta` with `delta q = -w_q`. |
| 5(a) | `Formal.Stats.EckartYoung.eym_lower_bound` | `T S : E ->l[R] F` finite-dim real inner-product spaces, `finrank S.range <= r`, any orthonormal basis `b`: `tailSq T r <= hsSq b (T - S)`, where `tailSq T r = sum_{j in Ico r (finrank E)} (T.singularValues j)^2`. |
| 5(b) | `Formal.Stats.EckartYoung.eym_attained` | exists `S`, `finrank S.range <= r`, `hsSq b (T - S) = tailSq T r` (existential; the witness is the truncated SVD in the proof only). |
| 5(c) | `Formal.Stats.EckartYoung.eym_min_value`, `Formal.Stats.EckartYoung.hsSq_eq_sum_singularValues` | conjunction of (a) and (b); `hsSq b T = tailSq T 0`. |
| 5(d) | `Formal.Stats.EckartYoung.eym_matrix` | `A : Matrix (Fin m) (Fin n) R`: for all `B` with `B.rank <= r`, `tailSq (toEuclideanLin A) r <= sum_ij (A i j - B i j)^2`, and some `B` of rank `<= r` attains equality. |
| 5 (support) | `Formal.Stats.EckartYoung.hsSq_basis_indep`, `hsSq_eq_adjoint`, `svd_inner`, `svd_norm_sq`, `hsSq_matrix`, `rank_eq_finrank_range_euclidean` | basis independence of `hsSq`; orthogonality and norms of `T v_i` for the eigenbasis of `T*T`; Frobenius form; rank = dim range. |
| 6 | `Formal.Stats.RidgeCapacity.rank_floor_orthonormal_targets` | orthonormal `u : Fin m -> E`, `sigma` non-negative non-increasing, orthonormal `e : Fin r -> E`, arbitrary coefficients `c`, `r <= m`: tail sum `<=` total residual. (Renamed from `rank_capacity_floor`.) |

## Modelling assumptions taken as hypotheses

- Result 1: `wHat` satisfies the normal equations (hypothesis).
- Result 4: the quadratic loss model is the OBS setting; positive semidefiniteness and `H * Hinv = 1` are hypotheses.
- Result 3: `effectiveDf` is a definition, not derived from a hat matrix.

## Not formalized

- Any leave-one-out statement (none is claimed).
- Uniqueness of the EYM minimizer; EYM in the spectral norm; general unitarily invariant norms.
- Identification of `effectiveDf` with a trace of the ridge hat matrix.

## Trust

Kernel-checked Lean; axiom audit generated in `formal/FormalTests/Axioms.lean` by the integrator.
