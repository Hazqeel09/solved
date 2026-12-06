# Formalization notes: reliability attenuation, optional stopping, e-value inequalities

- Module: `formal/Formal/Stats/Reliability.lean` (imports `formal/Formal/Stats/Divergence.lean`). Namespace `Formal.Stats.Reliability`. Toolchain Lean 4.34.1 with Mathlib.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Stats.Reliability.spearman_brown_icc_inversion` | `varB, varW > 0`, `k ≥ 1`: `0<ρ<1`, `iccK = spearmanBrown ρ k`, the inversion iff for `ρ* ∈ (0,1)`, and the positive strictly decreasing increments |
| 2 | `Formal.Stats.Reliability.assay_noise_r2_ceiling` | `p ≥ 0`, `Σp = 1`, `wCov Ytrue eps = 0`, `wCov Yhat eps = 0`, `0<wVar Ytrue`, `0<wVar Yhat`: variance additivity, `rSquared Yhat Yobs = ρY · rSquared Yhat Ytrue ≤ ρY`, `rSquared Ytrue Yobs = ρY`, and under `wMean eps = 0` the MSE identity and floor |
| 3 | `Formal.Stats.Reliability.optional_stopping_bounded` | `Ω` finite, any `p`, observed process `Y`, supermartingale inequality on every `Y`-measurable event for each `t < T`, any `τ : Ω → Fin (T+1)` with `{τ > t}` `Y`-measurable for `t < T`: `Σ p M_τ ≤ Σ p M_0` |
| 4 | `Formal.Stats.Reliability.ville_maximal_inequality` | `p ≥ 0`, `M ≥ 0`, supermartingale for the natural filtration of `M`, `c > 0`: `Σ p M_{hittingTime M c} ≤ Σ p M_0` and `Σ_{∃t, c ≤ M_t} p ≤ (Σ p M_0)/c` |
| 5 | `Formal.Stats.Reliability.evalue_gro_and_mixture_regret` | `P, Q > 0` normalized; mixture and product closure; GRO ceiling `Σ Q ln E ≤ finKL Q P` for positive e-values with attainment at `Q/P`; mixture regret chain |
| 6 | `Formal.Stats.Reliability.peeking_pvalue_inflation` | `0<α<1`, product law on `Bool × Bool`: total mass `1`, each stage rejects with probability `α`, `{stage 1 or stage 2 rejects}` has probability `2α − α²`, and `α < 2α − α²` |

## Modelling assumptions taken as hypotheses

- Zero covariance of the noise with the signal and the predictor (Result 2).
- Independence of the two stages (Result 6; built into the product law).
- In Results 3 and 4 the supermartingale property is a hypothesis.

## Not formalized

- Infinite-horizon Ville inequality; continuous time.
- Peeking inflation for more than two stages or dependent stages (the general formula is tested in Python only).
- Optional stopping equality for martingales.

## Trust

Lean kernel checking; the generated axiom audit in `formal/FormalTests/Axioms.lean`. No `sorry`, `axiom` or `native_decide`.
