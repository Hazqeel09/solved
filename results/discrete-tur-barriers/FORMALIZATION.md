# Formalization Notes: Discrete-Time Thermodynamic Uncertainty Relations

All six theorems in [`PROOF.md`](PROOF.md) are formalized completely in Lean 4.34.1 / Mathlib with zero `sorry`, `admit`, or custom axioms in [`formal/Formal/Physics/DiscreteTUR.lean`](../../formal/Formal/Physics/DiscreteTUR.lean):

| Theorem | Lean declaration | Key content |
| --- | --- | --- |
| 17.1 | `Formal.Physics.DiscreteTUR.continuous_tur_counterexample` | Exact 2-state discrete jump product `(V_J / μ_J^2) Σ = 4u / sinh(2u) < 2` for every `p ∈ (1/2, 1)` and concrete witness `p = 9/10` (`< 1 < 2`) |
| 17.2 | `Formal.Physics.DiscreteTUR.triangular_discrimination_tur` | Exact Vincze–Le Cam triangular-discrimination TUR `μ_J^2 ≤ (1/2) Δ(P, P̃)(V_J + μ_J^2)` and exact SNR-maximizing current `J*(ω) = (P - P̃)/(P + P̃)` |
| 17.3 | `Formal.Physics.DiscreteTUR.linear_second_moment_tur` | Universal discrete linear second-moment TUR `(1/2) Δ(P, P̃) ≤ Σ/2` and `μ_J^2 ≤ (Σ/2)(V_J + μ_J^2)` |
| 17.4 | `Formal.Physics.DiscreteTUR.tight_fluctuation_tur` | Supporting-tangent concavity proof of the tightest fluctuation-theorem TUR `μ_J^2 ≤ sinh^2(u₀) V_J` (`Σ ≤ 2 u₀ tanh u₀`) with exact 2-state saturation |
| 17.5 | `Formal.Physics.DiscreteTUR.discrete_exponential_tur` | Hasegawa–Van Vu exponential TUR `μ_J^2 ≤ ((exp Σ - 1)/2) V_J` and minimum dissipation law `ln(1 + 2 μ_J^2 / V_J) ≤ Σ` |
| 17.6 | `Formal.Physics.DiscreteTUR.multi_current_snr_ceiling` | Multi-current Bessel precision-sum saturation `∑ μ_{J_a}^2 / M_{2,a} ≤ (1/2) Δ(P, P̃) < 1` and dissipation-independent `1/(k-1)` simultaneous-SNR impossibility |

All declarations are registered in [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) and audited to depend only on `[propext, Classical.choice, Quot.sound]`.
