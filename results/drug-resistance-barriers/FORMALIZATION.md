# Formalization: `drug-resistance-barriers`

- **Modules:** `formal/Formal/Biophysics/DrugResist.lean` (namespace `Formal.Biophysics.DrugResist`), importing `formal/Formal/Stats/Divergence.lean`.
- **Toolchain:** Lean 4.34.1 with Mathlib (pinned in `formal/lake-manifest.json`).

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Formal.Biophysics.DrugResist.bliss_loewe_hill_phase_diag` | `a, b, h > 0`: identity for `E_Bliss - E_Loewe`, positivity for `h <= 1`, the ray crossover for `h > 1`, and the `h = 2` hyperbola. |
| 2 | `Formal.Biophysics.DrugResist.cross_resistance_collapse` | `k >= 1`, `mu in (0,1)`, `rho in (0,1]`: the three bounds. |
| 3 | `Formal.Biophysics.DrugResist.eigen_error_threshold` | `L >= 1`, `sigma > 1`, `q in (0,1)`: log threshold iff; for `sigma q^L > 1` the position of `x*`, the zeros and signs of `peakField` on `[0,1]` and its derivatives at `x*` and `0`; for `sigma q^L <= 1` uniqueness of the zero and negativity. |
| 4 | `Formal.Biophysics.DrugResist.broad_spectrum_lse_duality` | `w_j > 0`, `sum w = 1`, `beta > 0`, `j*` a minimizer of `s`: the sandwich, the KL inequality for all positive probability `q`, equality at `q*`. |
| 5 | `Formal.Biophysics.DrugResist.broad_spectrum_lse_minimizer_unique` | positive probability `q`: equality iff `q = q*`. Helpers: `lse_duality_gap`, `finKL_eq_zero_imp_eq`. |
| 6 | `Formal.Biophysics.DrugResist.therapeutic_window_hill_law` | all parameters positive, `eps, delta in (0,1)`: existence of `C` iff the ratio inequality. |

## Modelling assumptions taken as hypotheses

- The sharp-peak replicator equation (`peakField`, no back-mutation) is the definition of the dynamics; the theorem derives the fixed points and signs from it.
- Loewe additivity is taken as `1 - 1/(1+(a+b)^h)`, i.e. the isobole solution for equal slopes and unit IC50.
- The cross-resistance probability `p_cross` is the stated union model.

## Not formalized

- Global convergence of replicator trajectories (only the sign pattern of the field).
- The full quasispecies model with back-mutation and the Perron-Frobenius master fraction.
- The relation between `E_Loewe` and a general isobole equation (not for unequal slopes).

## Trust

Kernel-checked Lean. The axiom audit is generated in `formal/FormalTests/Axioms.lean` by the catalogue tooling.
