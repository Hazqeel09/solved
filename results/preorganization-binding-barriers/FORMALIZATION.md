# Formalization: `preorganization-binding-barriers`

- **Modules:** `formal/Formal/Biophysics/Preorganization.lean` (namespace `Solved.Biophysics.Preorg`), importing
  `formal/Formal/Stats/Divergence.lean` and `formal/Formal/Stats/GoodhartBounds.lean`.
- **Toolchain:** Lean 4.34.1 with Mathlib (pinned in `formal/lake-manifest.json`).

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Solved.Biophysics.Preorg.reorganization_kl_decomp` | finite nonempty `alpha`, `beta > 0`: free-energy difference `= E_{P_1}[V] + beta^{-1} finKL P_1 P_0`; strain-entropy identity; nonnegativity. |
| 2 | `Solved.Biophysics.Preorg.rigidification_gain_and_penalty` | nonempty `A : Finset alpha` (so `p_A, q_A > 0` automatically): shift `beta^{-1} ln(p_A/q_A)`, the iff for gain, the KL splitting when `P_1` is supported on `A`, and `binKL q_A p_A <= finKL P_1 P_0` when `p_A, q_A < 1`. |
| 3(a) | `Solved.Biophysics.Preorg.cs_generator_charpoly` | `det(lambda 1 + csGenerator ...) = lambda (lambda^2 - Sigma lambda + Delta)` for all real rates. |
| 3(b) | `Solved.Biophysics.Preorg.csSlowRate_isRoot` | `0 <= k_{-1}, k_on`, `0 <= c`: `csSlowRate` solves the quadratic and is `<=` the other root. |
| 3(c) | `Solved.Biophysics.Preorg.cs_relaxation_tricotomy` | `k_{-1}, k_on > 0`: the three cases for `csSlowRate` in `c`, with the stated bounds. |
| 4 | `Solved.Biophysics.Preorg.series_pathway_ratio_crossover` | positive rates, `k_on1 < k_on2`, `k_1 < k_2*`: `0 < c*`, ratio at `c*` equals 1, `> 1` on `(0, c*)`, `< 1` on `(c*, infinity)`. |
| 5 | `Solved.Biophysics.Preorg.reorganization_variance_ceiling` | `beta > 0`, variance hypothesis for all `lambda in [0,1]`: `(1/beta) finKL P_1 P_0 <= (1/2) beta sigma_V^2`. |

## Modelling assumptions taken as hypotheses

- `csSlowRate` is the closed-form smaller root; 3(a), 3(b) tie it to the explicit rate matrix.
- The series-pathway ratio `csIfFluxRatio` is a definition (simplified model), not a derived steady-state flux.
- The variance bound of result 5 is a hypothesis.

## Not formalized

- That `csSlowRate` is the slowest nonzero eigenvalue of `Q` as an eigenvalue statement beyond the characteristic polynomial (3(a), 3(b)).
- The Hammes-Chang-Oas steady-state flux expression; the Vogt-Di Cera results beyond 3(c).
- Continuous conformational spaces.

## Trust

Kernel-checked Lean. The axiom audit is generated in `formal/FormalTests/Axioms.lean` by the catalogue tooling.
