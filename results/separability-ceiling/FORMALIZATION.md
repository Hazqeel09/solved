# Formalization: separability-ceiling

Module: `formal/Formal/Stats/RankingEnvelopes.lean` (imports `Formal.Stats.Divergence`); namespace `Solved.Stats.Ranking`; Lean 4.34.1 with Mathlib. Distribution-level statements are on a `Fintype`; curve-level statements are about functions `ℝ → ℝ` and interval integrals.

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Solved.Stats.Ranking.finAUC_le_tv_ceiling` | Finite probability vectors `p, q`, any `s : α → ℝ`: `finAUC p q s ≤ 1/2 + finTV p q − (finTV p q)^2/2`. |
| 2 | `Solved.Stats.Ranking.finAUC_ceiling_attained` | `δ ∈ [0,1]`: the three-point `p, q, s` are probability vectors with `finTV p q = δ` and `finAUC p q s = 1/2 + δ − δ²/2`. |
| 3 | `Solved.Stats.Ranking.test_operating_point_feasible` | Probability vectors `p, q`, `φ : α → [0,1]`: `0 ≤ Σφq`, `Σφp ≤ 1`, `Σφp − Σφq ≤ finTV p q`. |
| 3 | `Solved.Stats.Ranking.recall_le_rMax_of_test` | Same hypotheses and `0<π<1`: `Σφp ≤ rMax π (finTV p q) (π Σφp + (1−π) Σφq)`. |
| 4 | `Solved.Stats.Ranking.rocAUC_le_ceiling` | `δ ∈ [0,1]`, interval-integrable `t`, `0 ≤ t r` and `r − δ ≤ t r` on `[0,1]` (hypotheses `ht0`, `ht_tv`) ⇒ `rocAUC t ≤ 1/2 + δ − δ²/2`. |
| 4 | `Solved.Stats.Ranking.rocAUC_tMin` | `rocAUC (tMin δ) = 1/2 + δ − δ²/2` for `δ ∈ [0,1]`. |
| 5 | `Solved.Stats.Ranking.rocAUC_ge_lower` | `δ>0`, `t` convex on `[0,1]`, integrable, `t 0 = 0`, `t 1 ≤ 1`, `δ ≤ r₀ ≤ 1`, `t r₀ = r₀ − δ` ⇒ `(1+δ)/2 ≤ rocAUC t`. |
| 5 | `Solved.Stats.Ranking.rocAUC_tLin` | `rocAUC (tLin δ) = (1+δ)/2`. |
| 6 | `Solved.Stats.Ranking.prAUC_le_max` | `0<π<1`, `0<δ≤1`, integrable precision, `0 ≤ t`, `r − δ ≤ t r` on `[0,1]` ⇒ `prAUC π t ≤ prAUCMax π δ`. |
| 6 | `Solved.Stats.Ranking.prAUC_tMin` | `prAUC π (tMin δ) = prAUCMax π δ` (`π>0`, `0<δ≤1`). |
| 7 | `Solved.Stats.Ranking.secant_integral_le` | `δ>0`, convex `t`, `t 0 = 0`, `t 1 ≤ 1`, `t ≥ 0`, `t r₀ = r₀ − δ`, `δ ≤ r₀ ≤ 1`: `t(r)/r` integrable and `∫ t/r ≤ 1 − δ`. |
| 7 | `Solved.Stats.Ranking.prAUC_ge_min` | Same curve hypotheses, `0<π<1`, `δ>0` ⇒ `prAUCMin π δ ≤ prAUC π t`. |
| 7 | `Solved.Stats.Ranking.prAUC_tLin` | `prAUC π (tLin δ) = prAUCMin π δ` (`0<π<1`, `δ ≤ 1`). |
| 8 | `Solved.Stats.Ranking.ef_le_max` | `0<π<1`, `χ>0`, `0 ≤ t`, `r ≤ 1`, `r − t ≤ δ`, `πr + (1−π)t = χ` ⇒ `r/χ ≤ efMax π δ χ`. |
| 8 | `Solved.Stats.Ranking.ef_max_attained` | The point `r = min 1 (min (χ/π) (χ+(1−π)δ))`, `t = (χ−πr)/(1−π)` is feasible and `r/χ = efMax π δ χ`. |
| 9 | `Solved.Stats.Ranking.boltzRecall_rMax_eq` | `boltzRecall α (rMax π δ) = boltzMax α π δ`. |
| 9 | `Solved.Stats.Ranking.popBEDROC_le_max` | `α>0`, `0<π<1`, `δ ∈ [0,1]`, integrable `e^{−αx}R x`, `R ≤ rMax π δ` on `[0,1]` ⇒ `popBEDROC α π R ≤ bedrocMax α π δ`. |
| 9 | `Solved.Stats.Ranking.popBEDROC_rMax_eq` | `popBEDROC α π (rMax π δ) = bedrocMax α π δ`. |
| 9 | `Solved.Stats.Ranking.boltzRecall_rPerf_eq` | `boltzRecall α (rPerf π) = boltzPerf α π`, `rPerf π x = min 1 (x/π)`. |
| 9 | `Solved.Stats.Ranking.boltzRecall_rWorst_eq` | `boltzRecall α (rWorst π) = boltzMin α π`, `rWorst π x = max 0 ((x−(1−π))/π)`. |
| 9 | `Solved.Stats.Ranking.bedrocMax_tendsto_rocAUC_ceiling` | `bedrocMax α π δ → 1/2 + δ − δ²/2` as `α → 0⁺`. |

## Modelling assumptions taken as hypotheses

- Every curve-level theorem (rows 4–9) takes the TV-feasibility constraint on the curve as a hypothesis (`ht0`, `ht_tv`, convexity with `t r₀ = r₀ − δ`, `R ≤ rMax`). Rows 3 shows these constraints hold at every operating point of a test on finite `(p, q)`, but not for the curve of a score as a whole.

## Not formalized

- That the ROC polyline of a score on finite `(p, q)` (with ties interpolated) satisfies `r − δ ≤ t(r)` and `t ≥ 0` as a function; that the likelihood-ratio curve is convex with `t(r₀) = r₀ − δ`.
- Realisation of `tMin`, `tLin`, `rMax` and the extremal enrichment operating point by finite distributions (for ROC-AUC alone this is `finAUC_ceiling_attained`).
- Measure-theoretic (non-finite) spaces; the Pietra–Gini identification; Boyd et al.'s unachievable region.

## Trust

Kernel-checked Lean; the axiom audit in `formal/FormalTests/Axioms.lean` is generated from the catalogue by the integrator. The checker rejects `sorry`, `admit`, `native_decide`, `axiom`.
