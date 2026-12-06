# Euclidean distance matrices (Schoenberg), a three-point repair floor, and the TM-score of a fixed profile

## Setting

- `E` is a real inner-product space; `n ≥ 1`; points `x : Fin n → E`; `D_ij = ‖x_i − x_j‖²`.
  The double-centred matrix of a square array `D` is
  `G_ij = −(1/2)(D_ij − D_i· − D_·j + D_··)` with row/column means `D_i· = (1/n) Σ_k D_ik`,
  `D_·j = (1/n) Σ_k D_kj` and grand mean `D_·· = (1/n²) Σ_{k,l} D_kl`.
  `D` has *negative type* if `Σ v_i v_j D_ij ≤ 0` whenever `Σ v_i = 0`.
- TM-score of a fixed profile: `d : Fin L → [0, ∞)` are per-residue deviations under one fixed
  superposition; `d₀ > 0` is a free scale; `RMSD² = (1/L) Σ d_i²`;
  `TM(d) = (1/L) Σ (1 + (d_i/d₀)²)⁻¹`. This is NOT the published TM-score (Zhang and Skolnick
  2004), which is a maximum over superpositions with `d₀ = d₀(L_target)` (see Scope).

## Results

1. (Easy direction of Schoenberg's theorem; Schoenberg 1935, Young-Householder 1938.) For any
   `x : Fin n → E`, `n ≥ 1`, with `y_i = x_i − x̄`, `G_ij = ⟨y_i, y_j⟩`: for every `v` with
   `Σ v_i = 0`, `Σ v_i v_j D_ij = −2 ‖Σ v_i x_i‖² ≤ 0`; for every `v`,
   `Σ v_i v_j G_ij = ‖Σ v_i y_i‖² ≥ 0`; `G` is the double-centred matrix of `D`; and
   `Σ_{i,j} D_ij = 2n Σ ‖y_i‖²`.
   `Formal.Geometry.DistGeom.schoenberg_gram_psd`.
2. (Schoenberg's theorem, converse direction included; Schoenberg 1935, Young and Householder 1938;
   Gower 1966.) Let `n ≥ 1` and let `D` be a real `n×n` array with `D_ij = D_ji`, `D_ii = 0`.
   The following are equivalent: (a) there are `x_1, …, x_n ∈ ℝⁿ` with `D_ij = ‖x_i − x_j‖²`;
   (b) `D` has negative type; (c) the double-centred matrix `G` of `D` is positive semidefinite
   (`Σ v_i v_j G_ij ≥ 0` for all `v`). The embedding dimension is bounded here by `n`
   (the rank of `G`, at most `n − 1`, is not formalized).
   `Formal.Geometry.DistGeom.schoenberg_realizability` (two equivalences: (a)⇔(c), (a)⇔(b)).
3. (Single-triangle repair floor; elementary.) If `d₁₃ > d₁₂ + d₂₃`, `δ = d₁₃ − d₁₂ − d₂₃`, then
   every `(t₁₂, t₂₃, t₁₃)` with `t₁₃ ≤ t₁₂ + t₂₃` (no other constraint is imposed) satisfies
   `(t₁₂−d₁₂)² + (t₂₃−d₂₃)² + (t₁₃−d₁₃)² ≥ δ²/3` and
   `max(|t₁₂−d₁₂|, |t₂₃−d₂₃|, |t₁₃−d₁₃|) ≥ δ/3`; both bounds are attained at
   `(d₁₂ + δ/3, d₂₃ + δ/3, d₁₃ − δ/3)`. Uniqueness of the minimiser is not claimed.
   `Formal.Geometry.DistGeom.triangle_repair_floor`.
4. (Regular simplices; elementary.) (a) For `a > 0` there are no `d + 2` points of `ℝ^d` with all
   pairwise distances equal to `a`. (b) If `n ≥ 2` points of a real inner-product space lie in the
   closed ball of radius `R` about `0`, then `(1/(n(n−1))) Σ_{i,j} ‖x_i − x_j‖² ≤ (2n/(n−1)) R²`.
   Attainment in (b) is not formalized.
   `Formal.Geometry.DistGeom.simplex_dimension_wall`.
5. (TM-score of a fixed profile versus RMSD; elementary, Jensen's inequality.) For `L ≥ 1`,
   `d_i ≥ 0`, `d₀ > 0`, with `ū = RMSD²/d₀²`:
   `(1 + ū)⁻¹ ≤ TM(d) ≤ 1 − 1/L + 1/(L (1 + L ū))`; the lower bound is an equality iff all `d_i` are
   equal; for every `r ≥ 0` the profile `d_0 = √L r`, `d_i = 0` (`i ≥ 1`) has `RMSD = r` and attains
   the upper bound.
   `Formal.Geometry.DistGeom.tm_score_rmsd_envelope`.
6. (Radius-of-gyration floor; reverse triangle inequality.) For weights `w_i ≥ 0`, any
   `X, Y : Fin n → E` and linear isometry `R`:
   `|R_g(X) − R_g(Y)| ≤ (Σ w_i ‖X_i − R Y_i‖²)^{1/2}` with `R_g(X)² = Σ w_i ‖X_i‖²`.
   `Formal.Geometry.DistGeom.rg_superposition_floor`.

## Proofs

**1.** `y_i − y_j = x_i − x_j`, so `D_ij = ‖y_i‖² + ‖y_j‖² − 2G_ij`. Since `Σ_k y_k = 0`, `G` has zero
row and column sums; summing gives `D_i· = ‖y_i‖² + T/n`, `D_·· = 2T/n` (`T = Σ‖y_k‖²`) and then
`−(1/2)(D_ij − D_i· − D_·j + D_··) = G_ij`. The quadratic forms are `‖Σ v_i y_i‖²`; for zero-sum
`v`, the terms `v_i v_j ‖x_i‖²` sum to 0 and `Σ v_i v_j D_ij = −2‖Σ v_i x_i‖²`.

**2.** (a)⇒(b) and (a)⇒(c) are Result 1. (b)⇒(c): for symmetric `D` and any `v`, with
`m = (Σ v_k)/n` and `u = v − m·1` (zero-sum), expanding the double sum gives the identity
`Σ v_i v_j G_ij = −(1/2) Σ u_i u_j D_ij` (the terms with `D_i·`, `D_·j`, `D_··` combine with `Σ u = 0`
to cancel), so (b) gives `Σ v_i v_j G_ij ≥ 0`. (c)⇒(a) (the converse): `G` is a symmetric
positive semidefinite real matrix, so `G = Aᵀ A` for a real `n×n` matrix `A` (spectral theorem or
Cholesky; in Mathlib `CStarAlgebra.nonneg_iff_eq_star_mul_self`). Put `x_i` = the `i`-th column of `A`
in `ℝⁿ`: `⟨x_i, x_j⟩ = G_ij`, so `‖x_i − x_j‖² = G_ii + G_jj − 2G_ij`. For `D` symmetric with zero
diagonal, `G_ii = −(1/2)(−2D_i· + D_··)`, so
`G_ii + G_jj − 2G_ij = D_ij` (direct substitution).

**3.** Let `a = t₁₂ − d₁₂`, `b = t₂₃ − d₂₃`, `c = t₁₃ − d₁₃`. The constraint gives `a + b − c ≥ δ > 0`.
Cauchy-Schwarz: `(a + b − c)² ≤ 3(a² + b² + c²)`, so the sum of squares is `≥ δ²/3`; and
`a + b − c ≤ 3 max(|a|,|b|,|c|)`. At `a = b = δ/3`, `c = −δ/3` all are equalities.

**4.** (a) The `d + 1` vectors `x_k − x_0` have Gram matrix `(a²/2)(I + 𝟙𝟙ᵀ)` (from
`⟨u,v⟩ = (‖u‖² + ‖v‖² − ‖u−v‖²)/2`), which is positive definite, so they are linearly independent;
impossible in `ℝ^d`. (b) With `y_i = x_i − x̄`: `Σ_{i,j} ‖x_i−x_j‖² = 2n Σ‖y_i‖² = 2n(Σ‖x_i‖² − n‖x̄‖²) ≤ 2n² R²`.
Divide by `n(n−1)`.

**5.** Put `u_i = (d_i/d₀)²`, `ū = mean(u)`, `g(u) = 1/(1+u)` is convex on `[0, ∞)`. Jensen gives
`mean g(u_i) ≥ g(ū)`, with equality iff all `u_i` equal (strict convexity), iff all `d_i` equal as
`d_i ≥ 0`. For the upper bound, `0 ≤ u_i ≤ Lū` and convexity give
`g(u_i) ≤ 1 − (u_i/(Lū)) (1 − g(Lū))`; summing over `i` and dividing by `L` gives
`TM ≤ 1 − (1 − g(Lū))/L`. For the outlier profile `u_0 = Lū`, `u_i = 0` this is an equality.

**6.** `‖X_i − R Y_i‖² = ‖X_i‖² + ‖Y_i‖² − 2⟨X_i, R Y_i⟩` (`R` isometric), and by Cauchy-Schwarz twice
`Σ w_i ⟨X_i, R Y_i⟩ ≤ R_g(X) R_g(Y)`, so `Σ w_i ‖X_i − R Y_i‖² ≥ (R_g(X) − R_g(Y))²`.

## Novelty and prior work

Results 1 and 2 are Schoenberg's theorem (Schoenberg 1935, doi:10.2307/1968654; Schoenberg 1938,
doi:10.1090/S0002-9947-1938-1501980-0) in the finite-point-set formulation of Young and Householder
(1938, doi:10.1007/BF02287916), see also Gower (1966, doi:10.1093/biomet/53.3-4.325). Results 3, 4 and
6 are elementary. Result 5 is Jensen's inequality for `u ↦ 1/(1+u)`, applied to the TM-score
(Zhang and Skolnick 2004, doi:10.1002/prot.20264) of a fixed profile. Recorded searches (2026-12-06, web search, standard mode; no arXiv-API
or Scholar-specific searches beyond these): (i) "TM-score RMSD relationship bound Jensen inequality
Lorentzian 1/(1+(d/d0)^2) mean" and (ii) "arxiv TM-score lower bound upper bound RMSD proof
deviation profile Jensen": definitions of TM-score and general Jensen references, no statement of
the envelope; (iii) "github Lean 4 Mathlib Schoenberg theorem Euclidean distance matrix embedding
positive semidefinite formalization": background on the criterion, and arXiv:2409.15600, which
reports Lean formalization of Gram-entry algebra only and cites Schoenberg classically; no Lean
formalization of the embedding theorem found (Mathlib source was also grepped, no
`EuclideanDistanceMatrix`); the search may be incomplete. The entry is recorded as `mixed`:
Results 1 to 4 and 6 are known or elementary (the Lean proof of Result 2 appears to be new as a
formalization, which is not a mathematical novelty claim); Result 5 is an elementary observation
with no earlier statement found.

## Verification

`formal/Formal/Geometry/DistGeom.lean`, see `FORMALIZATION.md`. Python (`solved/distance_geometry.py`,
`tests/test_distance_geometry.py`) uses exact `Fraction` arithmetic: an exact rational `LDL^T`
factorization of the double-centred matrix reconstructs `D_ij = Σ_k d_k (L_ik − L_jk)²` for random
integer point clouds (fixed seeds, dimensions 1 to 5), the rank is bounded by the cloud dimension,
and non-embeddable inputs (a violated triangle; the star metric `K_{1,3}`) are rejected, with
a brute-force zero-sum witness `vᵀDv > 0`; random zero-sum vectors confirm negative type for
embeddable inputs; the TM envelope is checked against direct TM computation on random rational
profiles, with attainment and slack cases; plus the existing repair-floor and `R_g` tests.

## Scope and limitations

Not claimed: any statement about the published TM-score (max over superpositions, `d₀(L)` with
`d₀ = 1.24 (L − 15)^{1/3} − 1.8`, normalisation by the target length). The repair floor covers one
violated triangle and one inequality only, not metric repair in general. The embedding dimension is
bounded by `n` in Lean. No uniqueness, rank or "sharpness" claim beyond the stated attainment.
