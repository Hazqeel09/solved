# Formalization Notes: Multi-Drug Synergy, Resistance Escape, and Broad-Spectrum Pharmacology

All five theorems in [`PROOF.md`](PROOF.md) are formalized completely in Lean 4.34.1 / Mathlib with zero `sorry`, `admit`, or custom axioms in [`formal/Formal/Biophysics/DrugResist.lean`](../../formal/Formal/Biophysics/DrugResist.lean):

| Theorem | Lean declaration | Key content |
| --- | --- | --- |
| 19.1 | `Formal.Biophysics.DrugResist.bliss_loewe_hill_phase_diag` | Global Bliss vs. Loewe Hill phase diagram: strict Bliss dominance for `0 < h ≤ 1`, exact ray crossover `λ*(t, h)` for `h > 1`, exact hyperbola `a b = 2` at `h = 2` |
| 19.2 | `Formal.Biophysics.DrugResist.cross_resistance_collapse` | Orthogonal exponential suppression `N μ^k` vs. `k`-independent cross-resistance collapse `1 - exp(-N ρ μ)` and `ρ / μ^(k-1)` amplification |
| 19.3 | `Formal.Biophysics.DrugResist.eigen_error_threshold` | Eigen sharp-peak quasispecies steady-state fixed point and exact logarithmic error-catastrophe phase boundary |
| 19.4 | `Formal.Biophysics.DrugResist.broad_spectrum_lse_duality` | Log-Sum-Exp multi-serotype minimax sandwich and exact KL variational duality over adversarial variant reweightings |
| 19.5 | `Formal.Biophysics.DrugResist.therapeutic_window_hill_law` | Exact necessary-and-sufficient biochemical selectivity ratio `((1 - ε)/ε)^(1/h_eff) * ((1 - δ)/δ)^(1/h_tox)` for nonempty Hill therapeutic windows |

All declarations are registered in [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) and audited to depend only on `[propext, Classical.choice, Quot.sound]`.
