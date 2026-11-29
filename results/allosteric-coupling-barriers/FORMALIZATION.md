# Formalization Notes: Allosteric Cooperativity and Multi-Domain Coupling Barriers

All five theorems in [`PROOF.md`](PROOF.md) are formalized completely in Lean 4.34.1 / Mathlib with zero `sorry`, `admit`, or custom axioms in [`formal/Formal/Biophysics/Allostery.lean`](../../formal/Formal/Biophysics/Allostery.lean):

| Theorem | Lean declaration | Key content |
| --- | --- | --- |
| 16.1 | `Formal.Biophysics.Allostery.mwc_hill_ceiling_and_rigidity` | Exact `HasDerivAt` MWC Hill-slope Law-of-Total-Variance split, `1 ≤ n_H < n`, two-defect remainder, universal ceiling `1 + (n-1)((1-√c)/(1+√c))^2`, unique rigidity `(x*, L*) = (c^(-1/2), c^(-n/2))` |
| 16.2 | `Formal.Biophysics.Allostery.knf_mwc_cooperativity_sep` | Exact `HasDerivAt` 2-site KNF Hill slope and extremum `2√ω/(1+√ω)`, separating KNF negative cooperativity from all MWC models |
| 16.3 | `Formal.Biophysics.Allostery.eam_coupling_shift_ceiling` | Exact 4-state EAM shift factorization, sharp `tanh(|ln γ|/4)` ceiling, unique attainment `K_B = γ^(-1/2)` |
| 16.4 | `Formal.Biophysics.Allostery.cascade_attenuation_bound` | Exact `m`-link serial allosteric cascade bound `∏ tanh(|J_j|/4)` and simultaneous optimal poising witness `K*_j = exp(-J_j/2)` |
| 16.5 | `Formal.Biophysics.Allostery.cascade_uniform_budget_opt` | Convexity of `-log ∘ tanh` on `(0, ∞)` and Jensen uniform coupling-budget optimality `∏ tanh(u_j) ≤ tanh(ū)^m` |

All declarations are registered in [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) and audited to depend only on `[propext, Classical.choice, Quot.sound]`.
