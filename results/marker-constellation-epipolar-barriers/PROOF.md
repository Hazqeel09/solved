# Epipolar ghost statistics derived on a uniform model, with elementary constellation-identifiability bounds

## Setting

Motivation only: matching marker detections between rectified stereo views.

Finite probability model (a stated modelling assumption). The image has `H ≥ 1` integer pixel rows. `m` other targets have rows `Y_1..Y_m`, independent and uniform on `{0..H−1}`; the sample space is `{0..H−1}^m` with the uniform measure. A reference target at row `y₀` has *ghost candidates*: the targets with `|Y_j − y₀| ≤ δ` (integer half-width `δ ≥ 0`). `B(y₀) = {y : |y − y₀| ≤ δ}`.

Deterministic part: real normed space, bounded localisation noise.

## Results

1. (Linearity of expectation; standard) For `m ≥ 1`: `E[#{j : Y_j ∈ B}] = m |B| / H` for every row set `B`. The exact number of configurations with no ghost is `(H − |B|)^m`, so `P(no ghost) = (1 − |B|/H)^m`, and `P(some ghost) ≤ m|B|/H`. Lean: `Formal.Geometry.MarkerEpipolar.expected_ghosts_eq`, `Formal.Geometry.MarkerEpipolar.no_ghost_count`, `Formal.Geometry.MarkerEpipolar.some_ghost_le`, with the counting lemma `Formal.Geometry.MarkerEpipolar.card_coord_mem`.
2. (Band size, with attainment) `|B(y₀)| ≤ 2δ+1`, with equality when `δ ≤ y₀` and `y₀+δ < H`. Hence the expected ghosts per reference are `≤ m(2δ+1)/H`, with equality in the interior. Lean: `Formal.Geometry.MarkerEpipolar.epipolar_expected_ghosts` (uses `band_card_le`, `band_card_interior`).
3. (Averaged over a uniform reference row) With `m+1` independent uniform targets, the expected number of ghost candidates of target 0 among the other `m` equals `m N/H²`, `N = Σ_{y₀}|B(y₀)| ≤ (2δ+1)H`. Lean: `Formal.Geometry.MarkerEpipolar.epipolar_expected_ghosts_avg`. (The closed form `N = (2δ+1)H − δ(δ+1)` for `δ < H` is checked by enumeration in Python only, not in Lean.)
4. (Elementary) `|‖q_i−q_j‖ − ‖p_i−p_j‖| ≤ 2ε` when `‖q−p‖ ≤ ε`. Lean: `Formal.Geometry.MarkerEpipolar.edge_length_perturb`.
5. (Elementary, with witness) If `4ε < d₂−d₁` every pair of measurements within `2ε` keeps `e₁ < e₂`; if `d₂−d₁ ≤ 4ε` there exist measurements (the proof uses `e₁ = d₁+2ε`, `e₂ = d₂−2ε`) with `e₂ ≤ e₁`; the statement is about two scalars, and no claim is made that such a swap is realized by points (for edges sharing a vertex `4ε` need not be attainable). Lean: `Formal.Geometry.MarkerEpipolar.constellation_ident`.
6. (Elementary; scalar normal-only model) Modelling assumption: only the components of the vertex perturbations NORMAL to the base are considered, so we study the scalar `(h+δ₃) − ((1−t)δ₁+tδ₂)` at foot parameter `t∈[0,1]`, a quantity with the sign of the altitude (not its exact value) with `|δ_i| ≤ ε`, `h>0`. In this model it stays `> 0` for all perturbations iff `2ε < h`; if `h ≤ 2ε` there exist perturbations (the proof uses `δ₁=δ₂=ε`, `δ₃=−ε`) giving `≤ 0`. This is NOT a statement about a triangle under arbitrary vertex noise: with in-plane noise along the base the orientation can flip even when `2ε < h` (counterexample: `p₁=(0,0)`, `p₂=(1,0)`, `p₃=(1/2,10)`, `h=10`, `ε=3/5`; moving `p₁` by `+ε` and `p₂` by `−ε` along the base changes the orientation cross product from 10 to −2; checked in the tests). Lean: `Formal.Geometry.MarkerEpipolar.altitude_orient_wall`.
7. (Elementary) Third-view parallax of a depth-offset ghost: `|fb₃/z − fb₃/(z+Δz)| = fb₃|Δz|/(z(z+Δz)) ≥ fb₃|Δz|/(z(z+|Δz|))`, and `> 2σ_u` when `2σ_u z(z+|Δz|) < fb₃|Δz|`. Lean: `Formal.Geometry.MarkerEpipolar.third_view_reproj_lb`.

## Proofs

R1. Write the count as `Σ_f Σ_j 1[f(j)∈B]`; swap sums. For fixed `j`, `{f : f(j)∈B}` is the product set with coordinate `j` restricted to `B`, of size `|B| H^{m−1}` (`Fintype.card_piFinset`). Dividing by `H^m` gives `m|B|/H`. No-ghost configurations form the product set `(Bᶜ)^m`, of size `(H−|B|)^m`. The union bound is `card_biUnion_le`.
R2. `B(y₀)` maps injectively into `[y₀−δ, y₀+δ] ⊂ ℕ`; in the interior the image is the whole interval.
R3. Split `{0..H−1}^{m+1} ≅ {0..H−1} × {0..H−1}^m` (`Fin.consEquiv`), apply R1 for each fixed reference row, sum the `m|B(y₀)|/H`, divide by `H`.
R3 closed form (not in Lean). For `δ < H` the number of ordered pairs with `|a−b| ≤ δ` is `H` (diagonal) plus `2 Σ_{k=1}^{δ}(H−k)` (pairs at distance `k`, two orders), i.e. `H + 2δH − δ(δ+1) = (2δ+1)H − δ(δ+1)`; for `δ ≥ H` all `H²` pairs qualify.
R4 to R7. Triangle inequality and linear arithmetic; see the Lean proofs.

## Novelty and prior work

`novelty: known`. Expected false-match counts as (number of candidates) times (band area/image area) are the basis of a-contrario "number of false alarms" matching (Moisan and Stival; Sabater, Almansa and Morel, "Meaningful Matches in Stereovision", IEEE TPAMI 2012, arXiv:1112.1187). R1 to R3 are discrete instances of linearity of expectation. Search record 2026-12-06: arXiv API (two queries on epipolar false matches and Lean/assignment), web search (epipolar band false-match expectation), Mathlib grep for stereo/epipolar content (none). No earlier machine-checked treatment of these discrete counts found; the search may be incomplete. This is not claimed as new research.

## Verification

Lean: `formal/Formal/Geometry/MarkerEpipolar.lean`. Python `tests/test_marker_epipolar.py`: exhaustive enumeration of all `H^m` configurations for small `H, m, δ, row` against the closed forms (expectation, no-ghost probability, averaged expectation, pair counts); brute-force band sizes including the interior-equality case; union bound; degenerate cases (`m=0`, band covering the image); a seeded Monte Carlo sanity check, labelled non-certificate.

## Scope and limitations

Rows only (one-dimensional image coordinate), uniform independent targets, integer band. Real images are not uniform; no claim about detector performance. Continuous (non-integer) rows are not formalized. R4 to R7 are elementary, and R6 holds only in the normal-perturbation model.
