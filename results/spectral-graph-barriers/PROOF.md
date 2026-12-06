# Weighted-graph Laplacian identities and Cheeger's inequality with a variational lambda_2

## Setting

`w : Fin n -> Fin n -> R` is symmetric with nonnegative entries (loops allowed). Degrees `d_i = sum_j w_ij`, `vol(S) = sum_{i in S} d_i`, `cut(S) = sum_{i in S, j not in S} w_ij`, energy `E(x) = (1/2) sum_{i,j} w_ij (x_i - x_j)^2`, `D(x) = sum_i d_i x_i^2`.

- `lambda2 = inf { E(x)/D(x) : sum_i d_i x_i = 0, D(x) > 0 }` (variational definition; that it equals the second-smallest eigenvalue of the normalized Laplacian is Courant-Fischer and is **not** formalized or needed).
- `h = inf { cut(S)/vol(S) : 0 < vol(S), 2 vol(S) <= vol(V) }` (Cheeger constant).
- The Cheeger theorems assume that some `S` with `0 < vol(S)` and `2 vol(S) <= vol(V)` exists (otherwise both infima are over empty sets).

## Results

1. (Standard) `E(x) = sum_i x_i sum_j w_ij (x_i - x_j) >= 0`, and `E(x) = 0` iff `x_i = x_j` whenever `w_ij > 0`. `Formal.Geometry.SpectralGraph.laplacian_quadratic_psd`.
2. (Standard test vector, Chung 1997 Thm 2.2 proof) For `0 < vol(S), vol(S^c)` the vector `x_S = 1/vol(S)` on `S`, `-1/vol(S^c)` off `S` satisfies `sum d x_S = 0`, `D(x_S) = 1/vol(S) + 1/vol(S^c)`, `E(x_S)/D(x_S) = cut(S) (1/vol(S) + 1/vol(S^c)) <= 2 cut(S)/min(vol S, vol S^c)`. `...SpectralGraph.cut_indicator_rayleigh`.
3. (Standard) `E(x) <= 2 D(x)`, with equality iff `x_i + x_j = 0` on every positive-weight edge. `...SpectralGraph.normalized_laplacian_le2`.
4. (Elementary) `w <= w'` entrywise implies `E_w(x) <= E_w'(x)`. `...SpectralGraph.rayleigh_edge_monotone`.
5. (Sweep lemma; Chung 1997 Lemma 2.3 style) For `f` nonnegative, nonincreasing on `Fin (m+1)` with `f_last = 0`, `D(f) > 0`, if `phi vol(S_k) <= cut(S_k)` for every prefix `S_k = {0..k}` at which `f_{k+1} < f_k`, then `phi^2/2 <= E(f)/D(f)`. `...SpectralGraph.cheeger_coarea_sweep`.
6. **Cheeger, easy direction** (Alon-Milman 1985; Chung 1997, Thm 2.2): `lambda2/2 <= h`. `Formal.Geometry.SpectralCheeger.cheeger_easy`.
7. **Cheeger, hard direction** (Dodziuk 1984; Alon-Milman 1985; normalized form `h^2/2 <= lambda2 <= 2h` is Chung 1997, Thm 2.2): `h^2/2 <= lambda2`, i.e. `h <= sqrt(2 lambda2)`. `...SpectralCheeger.cheeger_hard`.
8. Both: `...SpectralCheeger.cheeger_inequality`.

## Proofs

(1) Expand and symmetrize; zero energy forces each nonnegative term to vanish. (2) Direct computation splitting sums over `S`, `S^c`. (3) `(x_i - x_j)^2 + (x_i + x_j)^2 = 2(x_i^2 + x_j^2)`. (4) termwise. (5) Abel/coarea: with `gap_k = f_k^2 - f_{k+1}^2 >= 0`, `D(f) = sum_k gap_k vol(S_k)` and `sum_{i<j} w_ij (f_i^2 - f_j^2) = sum_k gap_k cut(S_k)`; the sweep hypothesis gives `phi D <= S := sum_{i<j} w_ij (f_i^2-f_j^2)`; Cauchy-Schwarz over `i<j` gives `S^2 <= (sum w (f_i-f_j)^2)(sum w (f_i+f_j)^2) <= E(f) * 2 D(f)`; divide.

(6) For admissible `S`, `x_S` is a feasible test vector and `vol(S) <= vol(S^c)`, so `lambda2 <= E/D <= 2 cut(S)/vol(S)`; take the infimum over `S`.

(7) Let `phi = h` and `f` with `sum d f = 0`, `D(f) > 0`. Choose a weighted median `c` (a value of `f`) with `vol{f>c} <= vol(V)/2` and `vol{f<c} <= vol(V)/2` (`exists_median`). Put `g = f - c`, `p = max(g,0)`, `q = max(-g,0)`. Then `D(g) = D(f) + c^2 vol(V) >= D(f)` (uses `sum d f = 0`), `E(g) = E(f)`, `D(g) = D(p) + D(q)`, and `E(p) + E(q) <= E(g)` (pointwise `(p_i-p_j)^2 + (q_i-q_j)^2 <= (g_i-g_j)^2` since `p_i q_i = 0`). Each of `p, q` is nonnegative with support of volume `<= vol(V)/2`, vanishes somewhere, and every set `S` inside the support has `h vol(S) <= cut(S)` (trivial if `vol S = 0`). Sorting vertices by value (`Tuple.sort`) and applying the sweep lemma gives `(h^2/2) D(p) <= E(p)` and likewise for `q`. Hence `(h^2/2) D(f) <= (h^2/2) D(g) <= E(p)+E(q) <= E(g) = E(f)`. Taking the infimum over `f` (an infimum; attainment is not proved) gives `h^2/2 <= lambda2`; `h >= 0` gives `h <= sqrt(2 lambda2)`.

## Novelty and prior work

Known. Cheeger-type inequality for graphs: Dodziuk, Trans. AMS 284 (1984), doi:10.1090/S0002-9947-1984-0743744-X; Alon and Milman, JCTB 38 (1985), doi:10.1016/0095-8956(85)90092-9; textbook proof: Chung, *Spectral Graph Theory* (1997), Thm 2.2, doi:10.1090/cbms/092. The formalization (finite weighted graph, variational lambda2, median/sweep proof) is a re-derivation; no novelty is claimed. No new literature search was needed beyond locating these references; Mathlib has no Cheeger inequality (checked by grep of `Mathlib/Combinatorics` and `Mathlib/Analysis` for "Cheeger", 2026-12-06).

## Verification

Lean modules `formal/Formal/Geometry/SpectralGraph.lean` and `formal/Formal/Geometry/SpectralCheeger.lean`. Python (`tests/test_spectral_graph.py`) uses independent oracles: brute-force Cheeger constant over all vertex subsets, and exact rational eigenvalue counting for `L x = lambda D x` (characteristic polynomial by Faddeev-LeVerrier, Descartes' rule on the real-rooted polynomial, Sylvester inertia). The oracle is validated against known spectra of C4, K4, P3 and K2 (where `lambda2/2 = h = 1`, the easy inequality holds with equality), then used on named and seeded random weighted graphs (both inequalities, disconnected case, random orthogonal vectors, cut indicator).

## Scope and limitations

- `lambda2` is variational; the eigenvector/eigenvalue identification is not formalized.
- Tightness of the easy inequality is only observed (K2) in tests, not proved; the hard inequality is not claimed tight.
- Graphs without an admissible set (`0 < vol S <= vol(V)/2`) are excluded by hypothesis.
