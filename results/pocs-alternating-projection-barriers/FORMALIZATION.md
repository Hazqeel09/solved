# Statement correspondence: `pocs-alternating-projection-barriers`

Module: [POCSProject.lean](../../formal/Formal/Geometry/POCSProject.lean), namespace `Formal.Geometry.POCSProject`. Toolchain: Lean 4.34.1 with Mathlib.

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Formal.Geometry.POCSProject.fejer_proj_contraction` | real inner-product space; `inner (x−p) (y−p) ≤ 0` implies `‖p−y‖²+‖x−p‖² ≤ ‖x−y‖²`. |
| 2 | `Formal.Geometry.POCSProject.fejer_of_nearest` | `C` convex, `p ∈ C`, `∀ w ∈ C, ‖x−p‖ ≤ ‖x−w‖`, `y ∈ C` imply the same inequality. |
| 3 | `Formal.Geometry.POCSProject.proj_nonexpansive` | the two variational inequalities imply `‖p−q‖² ≤ inner (x−y) (p−q)` and `‖p−q‖ ≤ ‖x−y‖`. |
| 4 | `Formal.Geometry.POCSProject.relaxed_pocs_rate`, `Formal.Geometry.POCSProject.relaxed_coeff_eq_one_iff` | `0<ω<2` and the variational inequality: descent inequality, `ω(2−ω) = 1−(ω−1)² ≤ 1`; and `ω(2−ω) = 1 ↔ ω = 1` for all real `ω`. |
| 5 | `Formal.Geometry.POCSProject.alt_proj_geometric_rate` | `E` finite-dimensional real inner-product space, `A B` submodules: `0 ≤ altRate A B < 1` and `∀ x k, ‖altSeq A B x k − P_{A⊓B} x‖ ≤ altRate A B ^ k * ‖x‖`, where `altRate A B = ‖P_B P_A − P_{A⊓B}‖`. Helpers: `altRate_lt_one`, `altDiff_norm_lt`, `altOp_pow_sub`, `altSeq_eq_pow`. |
| 6 | `Formal.Geometry.POCSProject.alt_proj_tendsto` | `altSeq A B x` tends to `P_{A⊓B} x`. |
| 7 | `Formal.Geometry.POCSProject.alt_proj_gap_antitone` | nearest-point maps `PA PB` onto sets `A B` (as hypotheses), sequence `altB`: the gap is nonincreasing and bounded below by any `δ` separating `A` and `B`. |
| 8 | `Formal.Geometry.POCSProject.geometric_decay_of_step` | `0≤q<1`, `e (k+1) ≤ q e k`: `e k ≤ q^k e 0`, and `e k < e 0` for `k>0`, `e 0>0`. |

## Modelling assumptions taken as hypotheses

* Results 1, 3, 4: the variational inequalities are hypotheses (derived for nearest points of convex sets in result 2 only).
* Result 7: `PA`, `PB` are assumed to be nearest-point maps; existence of nearest points (closed convex sets in a Hilbert space) is not part of the statement.

## Not formalized

* The identification of `‖P_B P_A − P_{A⊓B}‖` with the cosine of the Friedrichs angle (Kayalar–Weinert 1988; Deutsch–Hundal 1997) and the sharp exponent `2k − 1`.
* Infinite dimension, arbitrarily slow convergence, convergence of alternating projections between general closed convex sets, and convergence of the gap to `dist(A, B)` (Bauschke–Borwein 1996).
* The old `friedrichs_alt_proj` and `infeasible_pocs_gap` no longer exist: the first assumed the recursion it concluded from (now `geometric_decay_of_step`, honestly named); the second was a restatement of its hypothesis (replaced by result 7).

## Trust

Kernel-checked; no `sorry`, `admit`, `native_decide` or added axioms. The axiom audit is generated into `formal/FormalTests/Axioms.lean` by the integrator.
