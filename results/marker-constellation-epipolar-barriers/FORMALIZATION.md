# Formalization notes: `marker-constellation-epipolar-barriers`

Module: [`formal/Formal/Geometry/MarkerEpipolar.lean`](../../formal/Formal/Geometry/MarkerEpipolar.lean). Namespace `Formal.Geometry.MarkerEpipolar`. Lean 4.34.1 with Mathlib. Status: `complete` (every result R1 to R7 has a Lean theorem; the closed form for `N` in R3 is explicitly marked as Python-only in PROOF.md and is not a result).

| PROOF.md result | Lean theorem | Content |
| --- | --- | --- |
| R1 | `Formal.Geometry.MarkerEpipolar.card_coord_mem` | `#{f : Fin m → Fin H \| f j ∈ B} = |B| H^(m−1)`. |
| R1 | `Formal.Geometry.MarkerEpipolar.expected_ghosts_eq` | `1 ≤ m`, `0 < H`: `(Σ_f #{j \| f j∈B})/H^m = m|B|/H` in ℝ. |
| R1 | `Formal.Geometry.MarkerEpipolar.no_ghost_count` | `#{f \| ∀ j, f j∉B} = (H−|B|)^m`. |
| R1 | `Formal.Geometry.MarkerEpipolar.some_ghost_le` | `#{f \| ∃ j, f j∈B} ≤ m(|B|H^(m−1))`. |
| R2 | `Formal.Geometry.MarkerEpipolar.epipolar_expected_ghosts` | `1≤m`, `0<H`: expectation `= m|band|/H ≤ m(2δ+1)/H`; equality if `δ ≤ y₀`, `y₀+δ<H` (uses `band_card_le`, `band_card_interior`). |
| R3 | `Formal.Geometry.MarkerEpipolar.epipolar_expected_ghosts_avg` | `m+1` coordinates: average expectation `= m N/H²` and `N ≤ (2δ+1)H`. |
| R4 | `Formal.Geometry.MarkerEpipolar.edge_length_perturb` | seminormed group, `‖q−p‖≤ε` both points. |
| R5 | `Formal.Geometry.MarkerEpipolar.constellation_ident` | `ε≥0`; strict order if `4ε<d₂−d₁`; existence of a swap otherwise. |
| R6 | `Formal.Geometry.MarkerEpipolar.altitude_orient_wall` | `h>0`, `t∈[0,1]`; iff-style wall with existence of collapsing perturbations (proof uses `(ε,ε,−ε)`). |
| R7 | `Formal.Geometry.MarkerEpipolar.third_view_reproj_lb` | `f,b₃,z>0`, `z+Δz>0`. |

## Modelling assumptions taken as hypotheses

R6 (`altitude_orient_wall`) is the scalar model `(h+δ₃) − ((1−t)δ₁+tδ₂)` with perturbations normal to the base only; in-plane perturbations are not modelled and can flip orientation with `2ε<h` (see PROOF.md R6 and the counterexample test). R5 is about two scalars `d₁,d₂`, not about realized point swaps.

The probability model (uniform independent integer rows, represented as the finite space `Fin m → Fin H` with counting measure) is the definition of the setting, not derived. Band half-width is an integer `δ`.

## Not formalized

Measure-theoretic (continuous) uniform model; closed form of `N`; any 2D epipolar-line geometry.

## Trust

Kernel-checked; axiom audit generated into `formal/FormalTests/Axioms.lean` by the integrator.
