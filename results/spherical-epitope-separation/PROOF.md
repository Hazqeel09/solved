# Dispersion obstructions to spherical separation, a simplex pairwise-span bound, minimum enclosing ball uniqueness, and bipartite cover weak duality

The catalogue id contains the word "epitope". That is a historical label only: nothing in this entry
is specific to biology, and no application claim is made.

## Setting

- `E` is a real inner-product space (Lean: `[NormedAddCommGroup E] [InnerProductSpace ℝ E]`). Points
  `r : ι → E`, `f : κ → E`; `R ⊆ ι` (required) and `F ⊆ κ` (forbidden) are finite index sets.
- For a finite set `S`, weights `w : ι → ℝ` with `Σ_{i∈S} w_i = 1` ("affine weights"; probability weights
  additionally have `w_i ≥ 0`), define the barycenter `x_w = Σ w_i r_i` and the dispersion
  `V_w(S, r) = Σ w_i ‖r_i − x_w‖²`.
- A ball `B̄(p, ρ)` *covers* `R` if `‖r_i − p‖ ≤ ρ` for all `i ∈ R`. It *clears* `F` by `ρ_excl ≥ 0` if
  `‖f_j − p‖ ≥ ρ_excl` for all `j ∈ F`. A sphere *separates* `R` from `F` if `R` is covered and
  `‖f_j − p‖ > ρ` for all `j ∈ F`.
- Part 4 (existence of a minimum enclosing ball) additionally assumes `E` is finite-dimensional.
- Part 5 uses a finite bipartite conflict graph `Econf ⊆ α × β` with real vertex weights
  `wR : α → ℝ`, `wF : β → ℝ`. A *cover* is a pair `(A, B)` with every edge `(a, b)` having `a ∈ A` or
  `b ∈ B`. A *packing* is `y : Econf → ℝ_{≥0}` with vertex loads `Σ_{e ∋ a} y_e ≤ wR(a)` (for `a ∈ A`)
  and `Σ_{e ∋ b} y_e ≤ wF(b)` (for `b ∈ B`). There are no modelling assumptions beyond these definitions.

## Results

1. **Huygens–Steiner and pairwise identities** (classical; e.g. Huygens–Steiner parallel-axis theorem).
   For affine weights and any `p ∈ E`:
   `Σ w_i ‖r_i − p‖² = ‖x_w − p‖² + V_w` and `V_w = ½ Σ_{i,j} w_i w_j ‖r_i − r_j‖²`.
   Lean: `huygens_steiner`, `dispersion_eq_half_pairwise`.
2. **Dispersion bound for covering balls** (elementary corollary of 1). For probability weights on `R` and a
   ball covering `R` with radius `ρ`: `‖x_w − p‖² + V_w(R) ≤ ρ²`. Lean: `enclosing_ball_dispersion_bound`.
3. **Obstruction to separation by a sphere of any radius** (barycentre form of the lifting argument behind
   Kirchberger 1903 and Lay 1971; the statement and proof here are direct, not quoted from those papers).
   If probability weights `w_R` on `R` and `w_F` on `F` satisfy `x_{w_R} = x_{w_F}` and
   `V_{w_F}(F) ≤ V_{w_R}(R)`, there are no `p ∈ E`, `ρ ≥ 0` with `‖r_i − p‖ ≤ ρ` (all `i ∈ R`) and
   `‖f_j − p‖ > ρ` (all `j ∈ F`). Lean: `barycenter_dispersion_obstruction`.
4. **Two-sided and single-point clearance bounds** (elementary corollaries of 1, 2 and the triangle
   inequality). For **probability** weights `w_R` on `R` and `w_F` on `F` (nonnegative, summing to 1; the bounds are false for general affine weights, e.g. `R={0,1}`, `w_R=(−1,2)`), if `B̄(p, ρ)` covers `R` and clears `F` by `ρ_excl ≥ 0`, then
   `√max(0, ρ_excl² − V_{w_F}) ≤ ‖x_{w_F} − x_{w_R}‖ + √(ρ² − V_{w_R})`; and for any single `f ∈ E`,
   `‖f − p‖ ≤ ‖f − x_{w_R}‖ + √(ρ² − V_{w_R}(R))` (probability weights on `R`). Lean: `two_sided_dispersion_obstruction`,
   `forbidden_trap_clearance_bound`.
5. **Simplex pairwise-span bound** (not Jung's theorem; the regular simplex being extremal is classical, but no
   citation for this exact statement was verified). If `m ≥ 1`, points `r_0, …, r_m` lie in `B̄(p, ρ)` and `‖r_i − r_j‖ ≥ D ≥ 0` for `i ≠ j`,
   then `D² ≤ (2(m+1)/m) ρ²`. Lean: `simplex_pairwise_span_bound`.
6. **Attainment** (regular simplex). For every `m ≥ 1`, `ρ > 0` there are `r_0, …, r_m, f ∈ ℝ^{m+1}` with
   `‖r_i − f‖ = ρ`, `‖r_i − r_j‖² = (2(m+1)/m) ρ²` for `i ≠ j`, and the only `p` with all
   `‖r_i − p‖ ≤ ρ` is `p = f`. So the constant in 5 is attained, and the forbidden point `f` has
   pairwise clearance `ρ` from every required point but clearance `0` from the only covering centre.
   Lean: `regular_simplex_sharp_witness`.
7. **Midpoint shrinkage** (parallelogram law). If `B̄(p₁, ρ)` and `B̄(p₂, ρ)` both cover `R`, then
   `‖r_i − (p₁+p₂)/2‖² ≤ ρ² − ¼‖p₁ − p₂‖²` for all `i ∈ R`. Lean: `enclosing_ball_midpoint_shrink`.
8. **Uniqueness of the minimum enclosing ball centre.** For nonempty finite `R`: if `p₁, p₂` cover `R`
   with radius `ρ*`, and `ρ* ≤ ρ` for every covering radius `ρ` of every centre (that is, `ρ*` is the
   minimum), then `p₁ = p₂`. Lean: `meb_center_unique`.
9. **Existence and uniqueness of the minimum enclosing ball centre in finite dimension.** If `E` is
   finite-dimensional and `R` is a nonempty finite family, there is exactly one `p` minimising
   `q ↦ max_{i∈R} ‖r_i − q‖`. Lean: `meb_exists_unique`. (Existence and uniqueness of the MEB are
   classical, e.g. Welzl 1991.)
10. **Weak duality for weighted bipartite vertex cover versus fractional packing** (elementary LP weak
    duality; for the full LP duality see Schrijver 2003, Ch. 16 / König–Egerváry). For a cover `(A, B)`
    and a packing `y` as in Setting: `Σ_e y_e ≤ Σ_{a∈A} wR(a) + Σ_{b∈B} wF(b)`.
    Lean: `bipartite_cover_weak_duality`. **Strong duality is not claimed or formalized.**
11. **Star gap.** On `K_{1,k}` with unit weights, the cover `A = {0}, B = ∅` costs `1`, and every cover
    with `A = ∅` has cost `≥ k` (it must contain all `k` forbidden vertices). Lean: `one_sided_drop_gap`.

## Proofs

1. Write `r_i − p = (r_i − x_w) + (x_w − p)` and expand; the cross term is
   `⟨Σ w_i (r_i − x_w), x_w − p⟩ = ⟨x_w − (Σ w_i) x_w, x_w − p⟩ = 0`. For the pairwise formula put
   `p = r_j` in the first identity, multiply by `w_j`, and sum over `j`:
   `Σ_{i,j} w_i w_j ‖r_i − r_j‖² = Σ_j w_j ‖x_w − r_j‖² + V_w = 2 V_w`.
2. By 1, `‖x_w − p‖² + V_w = Σ w_i ‖r_i − p‖² ≤ Σ w_i ρ² = ρ²` since `w_i ≥ 0` and `Σ w_i = 1`.
3. Suppose `(p, ρ)` separates. By 2 for `R`, `‖x_R − p‖² + V_R ≤ ρ²`. For `F`, strict exclusion and some
   `w_{F,j₀} > 0` (the weights sum to 1) give `ρ² < Σ w_{F,j} ‖f_j − p‖² = ‖x_F − p‖² + V_F` by 1. With
   `x_R = x_F` and `V_F ≤ V_R`: `ρ² < ‖x_R − p‖² + V_F ≤ ‖x_R − p‖² + V_R ≤ ρ²`, a contradiction.
4. By 1 for `F`, `ρ_excl² ≤ ‖x_F − p‖² + V_F`, so `√max(0, ρ_excl² − V_F) ≤ ‖x_F − p‖`; by 2,
   `‖x_R − p‖ ≤ √(ρ² − V_R)`; the triangle inequality `‖x_F − p‖ ≤ ‖x_F − x_R‖ + ‖x_R − p‖` finishes.
   The single-point form is the same with `f` in place of `x_F`.
5. Take uniform weights `1/(m+1)` on the `m+1` points. By 1 (pairwise form) `V = (1/(2(m+1)²)) Σ_{i≠j}
   ‖r_i − r_j‖² ≥ (m/(2(m+1))) D²` since there are `(m+1)m` ordered pairs; by 2, `V ≤ ρ²`.
6. Put `s = ρ √((m+1)/m)` and `r_i = s (e_i − (1/(m+1)) 𝟙) ∈ ℝ^{m+1}`, `f = 0`. Then `‖r_i‖² = s² m/(m+1) = ρ²`,
   `‖r_i − r_j‖² = 2s² = (2(m+1)/m) ρ²`, `x_w = 0` and `V = ρ²` for uniform weights. If all `‖r_i − p‖ ≤ ρ`,
   2 gives `‖p‖² + ρ² ≤ ρ²`, so `p = 0 = f`.
7. With `u = r_i − p₁`, `v = r_i − p₂`: `‖u+v‖² + ‖u−v‖² = 2(‖u‖² + ‖v‖²) ≤ 4ρ²`, `‖u − v‖ = ‖p₁ − p₂‖`
   and `r_i − (p₁+p₂)/2 = (u+v)/2`.
8. If `p₁ ≠ p₂`, then `0 < ‖p₁ − p₂‖ ≤ 2ρ*` (triangle inequality through some `r_{i₀}`), so `ρ* > 0` and
   by 7 the midpoint covers `R` with radius `√(ρ*² − ¼‖p₁ − p₂‖²) < ρ*`, contradicting minimality of `ρ*`.
9. The function `g(q) = max_{i∈R} ‖r_i − q‖` is continuous and satisfies `g(q) ≥ ‖q‖ − ‖r_{i₀}‖`, so it
   tends to `+∞` along the cocompact filter; in a finite-dimensional (hence proper) space a continuous
   coercive function attains its minimum. Any two minimisers satisfy the hypotheses of 8 with
   `ρ* = min g`.
10. For an edge `e = (a, b)` covered by `A` or `B` and `y_e ≥ 0`: `y_e ≤ 1[a∈A] y_e + 1[b∈B] y_e`. Summing
    over edges and regrouping by endpoint, `Σ_e y_e ≤ Σ_{a∈A} Σ_{e∋a} y_e + Σ_{b∈B} Σ_{e∋b} y_e ≤
    Σ_{a∈A} wR(a) + Σ_{b∈B} wF(b)` by the capacity bounds.
11. `A = {0}, B = ∅` covers every edge of `K_{1,k}` at cost 1. If `A = ∅`, the edge `(0, j)` forces `j ∈ B`
    for every `j`, so `B` is everything and the cost is `k`.

## Novelty and prior work

Status: **known**. Every result above is classical or an elementary corollary of classical identities:

- Parallel-axis / Huygens–Steiner identity, parallelogram law: textbook Hilbert-space geometry.
- Separation by spheres via the paraboloid lifting: Kirchberger, *Math. Ann.* 57 (1903) 509–540
  (doi:10.1007/BF01445182); Lay, "On separation by spherical surfaces", *Amer. Math. Monthly* 78 (1971)
  1112–1113 (doi:10.1080/00029890.1971.11992956); Edelsbrunner, *Algorithms in Combinatorial Geometry*
  (Springer 1987, doi:10.1007/978-3-642-61568-9).
- Jung's theorem (**not proved here**): Jung, *J. reine angew. Math.* 123 (1901) 241–257
  (doi:10.1515/crll.1901.123.241): a set of diameter `d` in `ℝⁿ` lies in a ball of radius
  `d √(n/(2(n+1)))`. Result 5 is a different statement (minimum separation versus enclosing radius for
  `m+1` points); the regular simplex is extremal in both. Result 5 is proved directly above; no
  published source for this exact statement was verified.
- Minimum enclosing ball existence and uniqueness: Welzl, *Smallest enclosing disks (balls and
  ellipsoids)*, LNCS 555 (1991) 359–370 (doi:10.1007/BFb0038202).
- Bipartite vertex cover / matching duality: König (1931), Egerváry (1931); Schrijver, *Combinatorial
  Optimization* (Springer 2003), Ch. 16.

Search record (2026-12-06): Crossref title/DOI lookups for Lay 1971 (the DOI previously recorded in the
catalogue, `…11992954`, resolves to a different paper; the correct DOI is `…11992956`), Jung 1901,
Kirchberger 1903, Welzl 1991; no search for a prior treatment of the specific *weighted
dispersion* phrasing of result 3 was exhaustive. No claim of novelty is made.

## Verification

Lean module `formal/Formal/Geometry/SphericalSeparation.lean` (namespace `Solved.Geometry.Spherical`)
proves results 1–11. Python tests (`tests/test_spherical_separation.py`) use exact `Fraction` arithmetic and
independent oracles:

- an exact brute-force 2-D minimum enclosing disk (all candidate supports) to test the pairwise-span bound
  and centre uniqueness;
- direct evaluation of distances for random centres to test the separation obstruction;
- the regular simplex for `m = 1..7` with exact coordinates;
- exhaustive minimum-weight vertex cover versus an Edmonds–Karp max-flow packing on random small bipartite
  graphs (weak duality; equality of the two values is observed on these instances as finite evidence, and
  is not a theorem of this entry);
- the star gap by enumeration.

## Scope and limitations

- Jung's theorem is not proved. Strong duality for weighted bipartite vertex cover (König–Egerváry,
  total unimodularity, or max-flow min-cut) is not proved.
- Results 9 uses finite dimension. Results 3–4 are obstructions (necessary conditions); no converse
  (sufficiency of a separating sphere) is claimed.
- Result 10 is elementary LP weak duality and result 11 is a one-line count; they are included for
  completeness, not as research content.
- No application (including biology) is claimed.
