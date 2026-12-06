# Formalization: kinetic proofreading error floor and cascade inequalities

Module: [`formal/Formal/Biophysics/KineticProofreading.lean`](../../formal/Formal/Biophysics/KineticProofreading.lean). Namespace `Solved.Biophysics.KPR`. Toolchain: Lean 4.34.1 with Mathlib (see `formal/lean-toolchain`).

Definitions: `kpr1C0`, `kpr1C1` (closed-form intermediates), `kpr1Error` (`eta(gamma, a; x, y, w)`), `kpr1Floor` (`eta_min`), `cascadeError` (`prod_j (gamma - (gamma - 1) f_j)^{-1}`), `cascadeYield` (`prod_j f_j`), `stageCommit`, `stageCommitWrong` (commitment probabilities `kf/(kf + kd)` and `kf/(kf + gamma kd)`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| Theorem 1 | `Solved.Biophysics.KPR.kpr1_steady_state` | positive rates and `S`, `v >= 0`, `gamma > 0`: the closed forms satisfy both rate-balance equations, and `kpr1C1(gamma k_off, gamma d_+)/kpr1C1 = kpr1Error gamma (k_on m_+ d_+/(k_off m_- d_-)) (m_+/k_off) (d_+/m_-) (v/m_-)` |
| Theorem 2 | `Solved.Biophysics.KPR.kpr1_equilibrium_identity` | `gamma > 1`, `x, y > 0`: `kpr1Error gamma 1 x y 0 = 1/gamma`, and `w > 0` gives `> 1/gamma` |
| Theorem 3 | `Solved.Biophysics.KPR.kpr1_speed_monotone` | strict monotonicity of `kpr1Error` in `w` for `gamma > 1`, `a > 0`, `x, y > 0` |
| Theorem 4 | `Solved.Biophysics.KPR.kpr1_exact_error_floor` | `kpr1Error >= kpr1Floor` for `gamma > 1`, `a >= 1`, `x, y > 0`, `w >= 0`; strict if `a > 1` or `w > 0`; and `kpr1Floor > max(1/gamma^2, 1/(gamma a))` for `a > 1` |
| Theorem 5 | `Solved.Biophysics.KPR.kpr1_floor_sharp` | `Tendsto (x => kpr1Error gamma a x (sqrt(a/gamma)) 0) (nhds 0) (nhds (kpr1Floor gamma a))` for `gamma > 1`, `a >= 1` |
| Theorem 6 | `Solved.Biophysics.KPR.kpr1_min_affinity` | `gamma > 1`, `F >= 0`, `x, y > 0`, `w >= 0`, `0 < eta_req < 1/gamma`, `kpr1Error gamma (exp F) x y w <= eta_req`: `1/gamma^2 < eta_req` and `2 log((sqrt gamma - sqrt(gamma eta_req))/(gamma sqrt eta_req - 1)) < F` |
| Theorem 7 | `Solved.Biophysics.KPR.stage_error_ratio` | `gamma > 0`, `kf > 0`, `kd >= 0`: `stageCommitWrong gamma kf kd / stageCommit kf kd = (gamma - (gamma - 1) stageCommit kf kd)^{-1}` |
| Theorem 7 | `Solved.Biophysics.KPR.stageCommit_surjective` | every `f` in `(0, 1]` equals `stageCommit kf kd` for some `kf > 0`, `kd >= 0` |
| Theorem 7 | `Solved.Biophysics.KPR.cascade_error_derivation` | `gamma > 0`, `kf j > 0`, `kd j >= 0`: `(prod_j stageCommitWrong) / (prod_j stageCommit) = cascadeError gamma (j => stageCommit (kf j) (kd j))` |
| Theorem 8 | `Solved.Biophysics.KPR.kpr_cascade_pareto_frontier` | `M > 0`, `gamma > 1`, `0 < f_j <= 1`: `((gamma - (gamma - 1) Y^{1/M})^M)^{-1} <= cascadeError`, with equality iff all `f_j = Y^{1/M}` |
| Theorem 9 | `Solved.Biophysics.KPR.kpr_yield_waste_bounds` | `M > 0`, `gamma > 1`, `(gamma^M)^{-1} < eta`, `cascadeError <= eta`: `Y <= ((gamma - r)/(gamma - 1))^M` and `((gamma - 1)/(gamma - r))^M - 1 <= 1/Y - 1`, `r = eta^{-1/M}` |
| Theorem 10 | `Solved.Biophysics.KPR.kpr_universal_yield_error_law` | `M > 0`, `gamma > 1`, `0 < f_j <= 1`: `Y^{gamma-1} <= ((gamma - (gamma-1) Y^{1/M})^M)^{-1}`, `Y^{gamma-1} <= eta`, `Y <= eta^{1/(gamma-1)}`, `eta^{-1/(gamma-1)} <= 1/Y` |
| Theorem 11 | `Solved.Biophysics.KPR.kpr_pareto_tendsto_universal` | `gamma > 1`, `0 < Y <= 1`: `M -> ((gamma - (gamma-1) Y^{1/M})^M)^{-1}` tends to `Y^{gamma-1}` at `atTop` |

The name `kpr_universal_yield_error_law` is kept for stability; the statement is an inequality, not a conservation law.

## Modelling assumptions taken as hypotheses

- Part 1: the reaction scheme, the `gamma`-scaling of `k_off` and `d_+` for the wrong substrate, fixed substrate concentration. Theorem 1 verifies the rate balance of the stated closed forms; it does not derive a full Markov-chain stationary law.
- Part 2: `stage_error_ratio` and `cascade_error_derivation` take the splitting probabilities `kf/(kf+kd)` and `kf/(kf+gamma kd)` as the definitions `stageCommit`, `stageCommitWrong`; they show that the ratio is `(gamma - (gamma - 1) f)^{-1}` and that the cascade ratio is the product. That these are the exit probabilities of a forward/discard race in a Markov chain is not formalized. Assumptions: equal forward rate, `gamma`-fold discard rate for the wrong substrate, independent stages, equal entry flux.
- The reading of `1/Y - 1` as retry waste is interpretation only.

## Not formalized

- Anything about the dissipation rate or entropy production; `F` enters only through the affinity factor `a`.
- General proofreading networks, multi-cycle schemes, and the published bounds of Murugan et al., Sartori and Pigolotti, Banerjee et al. (compared informally in PROOF.md).
- Hopfield's `1/gamma^2` limit is used only as the consequence `eta_req > 1/gamma^2` of Theorem 6 in this scheme.
- Uniqueness of the stationary distribution of the underlying chains.

## Trust

Kernel-checked; no `sorry`, `admit` or `native_decide` (enforced by `python -m scripts.check_catalogue`). The axiom audit in `formal/FormalTests/Axioms.lean` (generated) lists the standard axioms for each theorem above.
