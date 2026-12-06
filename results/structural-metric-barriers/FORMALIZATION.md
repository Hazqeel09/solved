# Formalization: `structural-metric-barriers`

- Module: `formal/Formal/Geometry/StructMetric.lean`, namespace `Formal.Geometry.StructMetric`.
- Toolchain: Lean 4 with Mathlib as pinned in `formal/lake-manifest.json` (the repository build).
- Status: `complete` for the results stated in PROOF.md, which are about scores of a fixed deviation profile
  (and, in Result 5, a supremum over a family of profiles). The published TM-score and GDT
  definitions are not formalized.

Definitions in the module: `tmScore s d d₀`, `msd s d`, `cutoffFrac s d t`, `gdtTS s d`
(cutoffs 1, 2, 4, 8), `tmOpt s d d₀` and `gdtOpt s d` (suprema over a family `d : A → ι → ℝ`).

| PROOF.md result | Lean theorem | Exact Lean statement |
| --- | --- | --- |
| 1 | `Formal.Geometry.StructMetric.gdt_ts_tm_bridge_bounds` | `s : Finset ι` nonempty, `d i ≥ 0` on `s`, `d₀ > 0`: with `w t = (1 + (t/d₀)²)⁻¹` and `f₁ f₂ f₄ f₈ = cutoffFrac s d _`, the two-sided layer-cake bounds on `tmScore s d d₀`. |
| 2 | `Formal.Geometry.StructMetric.tm_cutoff_upper_bound` | Same hypotheses and `t ≥ 0`: `f_t / (1 + (t/d₀)²) ≤ tmScore ∧ tmScore ≤ f_t + (1 − f_t)/(1 + (t/d₀)²)`. |
| 3 | `Formal.Geometry.StructMetric.gdt_ts_rmsd_markov_floor` | `s` nonempty, `d` arbitrary real (no sign hypothesis): `1 − (85/256) msd s d ≤ gdtTS s d`. |
| 4 | `Formal.Geometry.StructMetric.outlier_rmsd_tm_decoupling` | `L ≥ 2`, `d₀ > 0`, `M > 0`: `∃ d : Fin L → ℝ`, `d ≥ 0`, `M² ≤ msd univ d`, `1 − 1/L ≤ tmScore univ d d₀`, `1 − 1/L ≤ gdtTS univ d`. |
| 5 | `Formal.Geometry.StructMetric.superposition_conflict` | For the fixed structure `conflictR = ![0,0,0,12]` and `d t i = |conflictR i − t|`: `∀ t, msd (d t) − msd (d 3) = (t − 3)²`; `∀ t ≠ 3, msd (d 3) < msd (d t)`; `tmScore (d 3) 1 < tmScore (d 0) 1`; `gdtTS (d 3) < gdtTS (d 0)`; `tmScore (d 3) 1 < tmOpt d 1`; `gdtTS (d 3) < gdtOpt d` (translations `t ∈ ℝ`; `gdtOpt` is the single-superposition variant). |

Helper lemmas (not cited as results): `cutoffFrac_markov_lower`, `tmScore_le_one`, `gdtTS_le_one`.

## Modelling assumptions taken as hypotheses

- The deviation profile `d` is an input; no geometry (coordinates, rotation, Kabsch) is modelled.
  In Result 5 the profile family is the explicit 1D translation family.
- `d₀` is a free positive parameter, not `d₀(L)`; the aligned set and the normalisation set coincide.

## Not formalized

- The published TM-score (maximum over rigid motions, `d₀(L_target)`, normalisation by the target
  length) and GDT-TS (separate maximum per cutoff).
- That the RMSD-optimal superposition of a 3D structure is unique, or that Kabsch's rotation is
  optimal. Result 5 is a translation-only 1D example whose RMSD-optimal translation is proved
  unique in Lean (`∀ t ≠ 3`).
- Sharpness of Results 1 to 3.

## Trust

Kernel-checked Lean 4. The axiom audit is generated in `formal/FormalTests/Axioms.lean` and must
list only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No `sorry`,
`native_decide` or custom axioms.
