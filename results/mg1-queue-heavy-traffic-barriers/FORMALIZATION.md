# Statement Correspondence — `mg1-queue-heavy-traffic-barriers`

Module: [QueueTraffic.lean](../../formal/Formal/Stats/QueueTraffic.lean), namespace `Formal.Stats.QueueTraffic`.  Toolchain: Lean 4.34.1 with Mathlib (pinned by `formal/lake-manifest.json`).  Formalization status in the catalogue: `supporting-lemmas` (the stochastic M/G/1 and G/G/1 statements are not formalized).

Definitions: `occupancy a d t = Σ_i (Set.Ico (a i) (d i)).indicator 1 t`; `pkWait rho es cs2 = rho * es * (1 + cs2) / (2 * (1 - rho))`; `kingmanApprox rho ca2 cs2 es = rho/(1-rho) * ((ca2+cs2)/2) * es`.  The last two are **definitions** (closed forms), not derived objects.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 finite-trace Little | `Formal.Stats.QueueTraffic.littles_law_finite_trace` | `a d : Fin m → ℝ`, `0 ≤ T`, `∀ i, 0 ≤ a i`, `a i ≤ d i`, `d i ≤ T` ⊢ `∫ t in 0..T, occupancy a d t = Σ i, (d i − a i)`. |
| 1 time-average form | `Formal.Stats.QueueTraffic.little_time_average` | additionally `0 < m`, `0 < T` ⊢ `(1/T) ∫₀ᵀ occupancy = (m/T) · ((Σ(d i − a i))/m)`. |
| 2 mean-value ⇒ P-K | `Formal.Stats.QueueTraffic.pkWait_of_mean_value` | `lam * es < 1`, `Lq = lam * Wq`, `Wq = Lq * es + lam * (es^2 * (1 + cs2)) / 2` ⊢ `Wq = pkWait (lam * es) es cs2`. |
| 3(a) | `Formal.Stats.QueueTraffic.pk_md1_vs_mm1_half` | `0 < ρ < 1`, `0 < es`, `c1 < c2` ⊢ `pkWait ρ es 0 = pkWait ρ es 1 / 2 ∧ pkWait ρ es c1 < pkWait ρ es c2`. |
| 3(b) | `Formal.Stats.QueueTraffic.pkWait_mm1` | `ρ < 1`, `0 < μ` ⊢ `pkWait ρ (1/μ) 1 = ρ / (μ (1 − ρ))`. |
| 3(c) | `Formal.Stats.QueueTraffic.heavy_traffic_blow` | `0 < ρ < 1`, `0 < es`, `0 ≤ cs2`, `1 − ρ ≤ ε` ⊢ `ρ es (1+cs2)/(2ε) ≤ pkWait ρ es cs2`. |
| 3(d) | `Formal.Stats.QueueTraffic.pkWait_speedup` | `0 < ρ < 1`, `0 < es`, `0 ≤ cs2`, `1 < k` ⊢ `pkWait ρ (es/k) cs2 = pkWait ρ es cs2 / k ∧ pkWait ρ (es/k) cs2 < pkWait ρ es cs2`. |
| 3(e) | `Formal.Stats.QueueTraffic.kingmanApprox_mono` | `0 < ρ₁ < ρ₂ < 1`, `ca1 < ca2`, `0 < ca1 + cs`, `0 < es` ⊢ `kingmanApprox ρ₁ ca1 cs es < kingmanApprox ρ₁ ca2 cs es ∧ kingmanApprox ρ₁ ca1 cs es < kingmanApprox ρ₂ ca1 cs es`. |

(`Formal.Stats.QueueTraffic.integral_indicator_Ico` is the helper `∫₀ᵀ 𝟙_{[a,d)} = d − a`.)

## Modelling assumptions taken as hypotheses

* `pkWait_of_mean_value`: `Lq = lam * Wq` (Little's law for the waiting line) and `Wq = Lq * es + lam * E[S²]/2` (PASTA plus residual service) are hypotheses; they are not derived from an M/G/1 model.

## Not formalized

* Stochastic Little's law `L = λW` for stationary queues; stability of M/G/1 (`ρ < 1`).
* That the mean waiting time of an M/G/1 queue equals `pkWait` (embedded Markov chain, PASTA).
* Any theorem about the G/G/1 queue; Kingman's formula is an approximation and is only studied as an expression.
* Comparisons of M/M/k with `k` M/M/1 queues.

## Trust

Kernel-checked; `#print axioms` on `little_time_average` and `pkWait_of_mean_value` reports only `propext`, `Classical.choice`, `Quot.sound` (2026-12-06).  Registered theorems are audited in the generated [formal/FormalTests/Axioms.lean](../../formal/FormalTests/Axioms.lean).
