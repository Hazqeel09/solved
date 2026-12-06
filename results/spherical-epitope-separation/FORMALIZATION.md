# Formalization: `spherical-epitope-separation`

- **Module:** [`formal/Formal/Geometry/SphericalSeparation.lean`](../../formal/Formal/Geometry/SphericalSeparation.lean)
- **Namespace:** `Solved.Geometry.Spherical`
- **Toolchain:** Lean 4.34.1 + Mathlib (commit pinned in `formal/lake-manifest.json`)

Definitions: `barycenter S w r = ∑ i ∈ S, w i • r i`; `dispersion S w r = ∑ i ∈ S, w i * ‖r i - barycenter S w r‖ ^ 2`;
`coverRadius R hR r q = R.sup' hR (fun i => ‖r i - q‖)`.

| PROOF.md result | Lean theorem (`Solved.Geometry.Spherical.*`) | Exact content of the Lean statement |
|---|---|---|
| 1 (identity) | `huygens_steiner` | `E` real inner-product space, `S` finset, `∑ i ∈ S, w i = 1`: `∑ w i * ‖r i - p‖^2 = ‖barycenter S w r - p‖^2 + dispersion S w r` for all `p`. No sign condition on `w`. |
| 1 (pairwise) | `dispersion_eq_half_pairwise` | Same hypotheses: `dispersion S w r = (1/2) * ∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖r i - r j‖^2`. |
| 2 | `enclosing_ball_dispersion_bound` | `0 ≤ w i` on `R`, `∑ w = 1`, `∀ i ∈ R, ‖r i - p‖ ≤ ρ`: `‖barycenter R w r - p‖^2 + dispersion R w r ≤ ρ^2`. |
| 3 | `barycenter_dispersion_obstruction` | Probability weights `wR` on `R`, `wF` on `F`, `barycenter R wR r = barycenter F wF f`, `dispersion F wF f ≤ dispersion R wR r`: `¬ ∃ p ρ, 0 ≤ ρ ∧ (∀ i ∈ R, ‖r i - p‖ ≤ ρ) ∧ (∀ j ∈ F, ρ < ‖f j - p‖)`. |
| 4 | `two_sided_dispersion_obstruction` | Probability weights on `R`, `F`; `0 ≤ ρ_excl`; `∀ i ∈ R, ‖r i - p‖ ≤ ρ`; `∀ j ∈ F, ρ_excl ≤ ‖f j - p‖`: `Real.sqrt (ρ_excl^2 - V_F) ≤ ‖x_F - x_R‖ + Real.sqrt (ρ^2 - V_R)` (`Real.sqrt` is `0` on negative arguments, matching `max(0, ·)`). |
| 4 | `forbidden_trap_clearance_bound` | Probability weights on `R`, a covering ball `(p, ρ)`, any `f : E`: `‖f - p‖ ≤ ‖f - barycenter R w r‖ + √(ρ² − dispersion R w r)`. |
| 5 | `simplex_pairwise_span_bound` | `0 < m`, `r : Fin (m+1) → E`, `0 ≤ D`, `∀ i, ‖r i - p‖ ≤ ρ`, `∀ i ≠ j, D ≤ ‖r i - r j‖`: `D^2 ≤ (2 * (m+1) / m) * ρ^2`. |
| 6 | `regular_simplex_sharp_witness` | `0 < m`, `0 < ρ`: there are `r : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1))` and `f` with `∀ i, ‖r i - f‖ = ρ`, `∀ i ≠ j, ‖r i - r j‖^2 = (2*(m+1)/m) * ρ^2`, and `∀ p, (∀ i, ‖r i - p‖ ≤ ρ) → p = f`. |
| 7 | `enclosing_ball_midpoint_shrink` | If `p₁`, `p₂` both cover `R` with radius `ρ`: `∀ i ∈ R, ‖r i - (1/2) • (p₁ + p₂)‖^2 ≤ ρ^2 - (1/4) * ‖p₁ - p₂‖^2`. |
| 8 | `meb_center_unique` | `R` nonempty; `p₁`, `p₂` cover `R` with radius `ρ_star`; `hmin : ∀ q ρ, 0 ≤ ρ → (∀ i ∈ R, ‖r i - q‖ ≤ ρ) → ρ_star ≤ ρ`: `p₁ = p₂`. (`hmin` says `ρ_star` is the minimal covering radius; existence of such a `ρ_star` is result 9.) |
| 9 | `meb_exists_unique` | `[FiniteDimensional ℝ E]`, `R` nonempty: `∃! p, ∀ q, coverRadius R hR r p ≤ coverRadius R hR r q`. |
| 10 | `bipartite_cover_weak_duality` | `Econf : Finset (α × β)`, `y e ≥ 0` on `Econf`, load bounds `∑_{e ∋ a} y e ≤ wR a` for `a ∈ A` and `∑_{e ∋ b} y e ≤ wF b` for `b ∈ B`, and `∀ e ∈ Econf, e.1 ∈ A ∨ e.2 ∈ B`: `∑ e ∈ Econf, y e ≤ ∑ a ∈ A, wR a + ∑ b ∈ B, wF b`. Weak duality only. |
| 11 | `one_sided_drop_gap` | On `Fin 1 × Fin k` with unit weights: a cover of total weight `1` exists, and every `B` such that `A = ∅` covers all edges has `(k : ℝ) ≤ ∑ b ∈ B, 1`. |

## Modelling assumptions taken as hypotheses

None. Results 3 and 4 are conditional on the stated barycenter/dispersion hypotheses, which are
ordinary hypotheses of the obstruction theorems, not assumptions about any physical model.

## Not formalized

- Jung's theorem (diameter versus enclosing radius). The Lean theorem `simplex_pairwise_span_bound` is a
  different, simpler statement and is not Jung's theorem.
- Strong duality (König–Egerváry, or LP duality) for weighted bipartite vertex cover versus fractional
  packing. Only weak duality (result 10) is proved; the equality observed in the Python tests on random small
  graphs is finite evidence, not a proof.
- Any converse of results 3 and 4 (existence of a separating sphere).
- Kirchberger's theorem is cited as background only.

## Trust

All theorems are kernel-checked. The generated file
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) records, for every theorem
listed in the catalogue entry, that it depends only on `propext`, `Classical.choice`, `Quot.sound`. The
repository checker rejects `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `unsafe` and
`debug.skipKernelTC`.

Renamed in this revision: `bipartite_reconciliation_duality` is now `bipartite_cover_weak_duality`.
