# Formalization: `allosteric-coupling-barriers`

- **Module:** `formal/Formal/Biophysics/Allostery.lean`, namespace `Formal.Biophysics.Allostery`.
- **Toolchain:** Lean 4.34.1 with Mathlib (pinned in `formal/lake-manifest.json`).

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Formal.Biophysics.Allostery.mwc_hill_ceiling_and_rigidity` | `n >= 1`, `L, c, x > 0`: variance decomposition, `1 <= n_H`, ceiling, strict `1 < n_H < n` for `n >= 2`, `c != 1`, and equality iff `x = c^{-1/2}`, `L = c^{-n/2}`. |
| 2 | `Formal.Biophysics.Allostery.knf_mwc_cooperativity_sep` | `omega, x > 0`: the KNF slope formula, its extremum and `n_H < 1` for `omega < 1`, with the contrast to MWC. |
| 3 | `Formal.Biophysics.Allostery.eam_coupling_shift_ceiling` | `K_A, K_B, gamma > 0`, `alpha >= 0`: factorization, `|Delta P_B| <= |linkShift|`, `|linkShift| <= tanh(|ln gamma|/4)`, equality iff `K_B = 1/sqrt gamma` for `gamma != 1`. |
| 4(a) | `Formal.Biophysics.Allostery.chainProb_diff`, `Formal.Biophysics.Allostery.cascade_shift_markov` | for any list of links `(a_0, a_1)`, end-state probability difference equals the product of `a_1 - a_0`; with `(K/(1+K), K gamma/(1+K gamma))` links it equals `cascadeShift K gamma`. |
| 4(b) | `Formal.Biophysics.Allostery.cascade_attenuation_bound` | `K_j > 0`: `|cascadeShift| <= prod tanh(|J_j|/4)`, and equality at `K_j = exp(-J_j/2)`. |
| 5 | `Formal.Biophysics.Allostery.cascade_uniform_budget_opt` | `m > 0`, `u_j > 0`: `prod tanh u_j <= tanh(mean)^m`. |
| 5 | `Formal.Biophysics.Allostery.cascade_uniform_budget_unique` | same hypotheses: equality iff all `u_j` equal. |

## Modelling assumptions taken as hypotheses

- Chain structure: the end-to-end shift of a serial binary chain is analyzed only for chains built from links with the stated conditional probabilities (the list of `(a_0, a_1)` pairs); that a real multi-domain system is such a chain is an assumption.
- EAM weights (the four-state Boltzmann weights) are definitions `eamPA`, `eamPB`.

## Not formalized

- That a physical multi-domain protein has the serial Markov structure.
- Maximization over `J_j` subject to a budget of the quantity `|J_j|` is stated in PROOF.md as a consequence of results 4(b) and 5; Lean states the equal-`u_j` characterization and the inequality in terms of `u_j`.
- Enciso-Ryerson type results for general multisite models.

## Trust

Kernel-checked Lean. The axiom audit is generated in `formal/FormalTests/Axioms.lean` by the catalogue tooling.
