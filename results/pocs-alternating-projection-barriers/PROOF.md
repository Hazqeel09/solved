# Alternating projections between subspaces (von Neumann), Fejér and nonexpansiveness of convex projections

## Setting

`E` is a real inner-product space. For a closed convex set `C` and `x ∈ E`, `p = P_C x` denotes a nearest point of `C` to `x`; by the standard variational characterization (Mathlib: `norm_eq_iInf_iff_real_inner_le_zero`), `p ∈ C` and `⟨x − p, y − p⟩ ≤ 0` for all `y ∈ C`.

For the subspace part, `E` is **finite-dimensional**, `A, B ⊆ E` are subspaces, `P_A, P_B` the orthogonal projections, `M = A ∩ B`, and
`T = P_B P_A − P_M`, `c = ‖T‖` (operator norm). The alternating sequence is `x_0 = x`, `x_{k+1} = P_B P_A x_k`.

## Results

1. (Fejér, from the variational inequality; Bauschke–Borwein 1996, Sec. 2.) If `⟨x − p, y − p⟩ ≤ 0` then `‖p − y‖² + ‖x − p‖² ≤ ‖x − y‖²`. `fejer_proj_contraction`.
2. If `C` is convex, `p ∈ C` is a nearest point of `C` to `x` (`‖x−p‖ ≤ ‖x−w‖` for `w ∈ C`) and `y ∈ C`, then `‖p − y‖² + ‖x − p‖² ≤ ‖x − y‖²`. `fejer_of_nearest`.
3. (Firm nonexpansiveness; Bauschke–Borwein 1996.) If `⟨x − p, q − p⟩ ≤ 0` and `⟨y − q, p − q⟩ ≤ 0`, then `‖p − q‖² ≤ ⟨x − y, p − q⟩` and `‖p − q‖ ≤ ‖x − y‖`. `proj_nonexpansive`.
4. (Relaxed projection.) For `ω ∈ (0, 2)`, `x⁺ = x + ω(p − x)` and `⟨x − p, y − p⟩ ≤ 0`: `‖x⁺ − y‖² ≤ ‖x − y‖² − ω(2 − ω)‖x − p‖²`, and `ω(2−ω) = 1 − (ω−1)² ≤ 1`. `relaxed_pocs_rate`. Moreover `ω(2 − ω) = 1 ⟺ ω = 1`. `relaxed_coeff_eq_one_iff`.
5. (Von Neumann 1950, with a geometric rate.) In finite dimension, `c = ‖P_B P_A − P_{A∩B}‖ < 1` and for all `x` and `k ≥ 0`, `‖x_k − P_{A∩B} x‖ ≤ c^k ‖x‖`. `alt_proj_geometric_rate` (with `altRate_lt_one`, `altDiff_norm_lt`, `altOp_pow_sub`).
6. `x_k → P_{A∩B} x`. `alt_proj_tendsto`.
7. (Monotone gap; Cheney–Goldstein 1959.) Let `P_A, P_B` be nearest-point maps onto sets `A, B` (`P_A x ∈ A`, `‖x − P_A x‖ ≤ ‖x − a‖` for `a ∈ A`, similarly for `B`). From `b_0` put `b_{k+1} = P_B P_A b_k` and `g_k = ‖P_A b_k − P_B P_A b_k‖`. Then `g_{k+1} ≤ g_k`, and `δ ≤ g_k` whenever `δ ≤ ‖a − b‖` for all `a ∈ A, b ∈ B`. `alt_proj_gap_antitone`.
8. (Recursion.) If `0 ≤ q < 1` and `e_{k+1} ≤ q e_k`, then `e_k ≤ q^k e_0`, strictly below `e_0` for `k > 0` when `e_0 > 0`. `geometric_decay_of_step`. (This is only the recursion, not a statement about projections.)

## Proofs

**1.** Expand `x − y = (x − p) − (y − p)`: `‖x−y‖² = ‖x−p‖² − 2⟨x−p, y−p⟩ + ‖y−p‖² ≥ ‖x−p‖² + ‖y−p‖²`.

**2.** The nearest-point property gives `‖x − p‖ = inf_{w∈C} ‖x − w‖`; Mathlib's characterization turns this into the variational inequality; apply 1.

**3.** `⟨x−y, p−q⟩ − ‖p−q‖² = −⟨x−p, q−p⟩ − ⟨y−q, p−q⟩ ≥ 0` (write `x − y = (x−p) − (y−q) + (p−q)`). The Lipschitz bound follows from Cauchy–Schwarz.

**4.** `x⁺ − y = (x − y) − ω(x − p)`. By 1's decomposition, `⟨x−y, x−p⟩ ≥ ‖x−p‖²`, so `‖x⁺−y‖² ≤ ‖x−y‖² − (2ω − ω²)‖x−p‖²`. And `1 − ω(2−ω) = (ω−1)²` is zero only at `ω = 1`.

**5.** Put `P = P_M`. Since `M ⊆ A, B`: `P P_A = P P_B = P` and `P_A P = P_B P = P`. Hence `S = P_B P_A` satisfies `SP = PS = P` and `P² = P`, so for `n ≥ 1`, `S^n − P = (S − P)^n` by induction. For `x ≠ 0`, `‖(S − P)x‖ < ‖x‖`: indeed `(S−P)x = S(x − Px)`, `‖S(x − Px)‖ ≤ ‖x − Px‖ ≤ ‖x‖` and `‖x‖² = ‖Px‖² + ‖x − Px‖²`; equality throughout forces `Px = 0` and `‖P_B P_A x‖ = ‖P_A x‖ = ‖x‖`, so `x ∈ A` and `x ∈ B` (a projection preserves norm only on its range), so `x ∈ M`, `x = Px = 0`, a contradiction. In finite dimension the unit sphere is compact and `x ↦ ‖(S−P)x‖` is continuous, so its maximum on the sphere is attained at some unit `m`, giving `‖S − P‖ ≤ ‖(S−P)m‖ < 1`. Then `‖x_k − Px‖ = ‖(S−P)^k x‖ ≤ c^k‖x‖` for `k ≥ 1`; `k = 0` is `‖x − Px‖ ≤ ‖x‖`.

**6.** `c^k‖x‖ → 0`.

**7.** With `a = P_A b_k`, `b' = P_B a ∈ B`, `b'' = P_A b'`: `‖b'' − P_B b''‖ ≤ ‖b'' − b'‖ ≤ ‖b' − a‖ = g_k` (nearest-point property of `P_B` against `b' ∈ B`, then of `P_A` against `a ∈ A`). The lower bound is the separation hypothesis applied to `P_A b_k ∈ A`, `P_B P_A b_k ∈ B`.

**8.** Induction.

## Novelty and prior work

Known. Result 5 is von Neumann's theorem (1950, *Functional Operators II*; theorem number not re-verified) in finite dimension; the quantity `c = ‖P_B P_A − P_{A∩B}‖` equals the cosine of the Friedrichs angle between `A` and `B` (Kayalar and Weinert 1988; Deutsch and Hundal 1997), and the literature gives the sharper `‖(P_B P_A)^k − P_M‖ = c^{2k−1}` (Kayalar and Weinert 1988), which implies the weaker bound `c^k` proved here. The identification of `c` with the Friedrichs cosine, and sharpness of the rate, are **not** formalized. Results 1, 3, 4 are standard (Bauschke and Borwein 1996). Result 7 is the elementary monotonicity of Cheney and Goldstein (1959).

Searched (2026-12-06): Mathlib (`grep` for alternating projection, von Neumann projection, Halperin: none found; mean ergodic theorem exists in `MeanErgodic.lean` but gives the Cesàro, not the alternating, statement); Crossref/arXiv title lookups for the cited papers. No novelty claim is made.

## Verification

Lean: `formal/Formal/Geometry/POCSProject.lean`. Python (`solved/pocs_project.py`, `tests/test_pocs_project.py`), exact `Fraction` arithmetic unless noted:

* Subspace projections by Gram–Schmidt; `P_{A∩B}` computed independently through a rational null space of `[V | −W]`; tests of idempotence, orthogonality of residuals, membership of the intersection basis.
* Strict contraction `‖(P_B P_A − P_M)x‖² < ‖x‖²` checked exactly on 80 random subspace pairs.
* The two-line case `A = span(1,0)`, `B = span(3,4)` has the closed form `‖x_k‖ = (3/5)^{2k−1}‖P_A x‖`, checked exactly; the numerically computed operator norm (mpmath, 50 digits, not a certificate) equals `3/5`.
* Random pairs: the error `‖x_k − P_M x‖² ≤ c^{2k}‖x‖²` with `c` the computed operator norm (high-precision float, not a certificate).
* Degenerate pairs (orthogonal, equal, nested subspaces) converge in one step.
* Nearest points of boxes are checked against grid search; gap monotonicity and the lower bound on disjoint boxes; zero gap on overlapping boxes; Fejér inequality on random box projections; relaxation coefficient grid.

## Scope and limitations

* Result 5 is for two subspaces in a finite-dimensional real space; infinite dimension (where the rate may be arbitrarily slow), closed convex sets (Bregman, Halperin, Bauschke–Borwein convergence), and convergence of the gap to `dist(A, B)` are not formalized.
* The earlier claim "disjoint sets enforce a residual gap" is replaced by result 7; without a separation hypothesis `δ` the lower bound is vacuous, and the theorem says only that the gap sequence is nonincreasing.
* Results 1, 3, 4 take the variational inequalities as hypotheses; result 2 derives them for nearest points of convex sets.
