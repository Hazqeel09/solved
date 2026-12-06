# Formalization: online-convex-regret-barriers

- Lean module: [`formal/Formal/Stats/OnlineConvex.lean`](../../formal/Formal/Stats/OnlineConvex.lean),
  namespace `Formal.Stats.OnlineConvex`.
- Toolchain: Lean 4.34.1 with Mathlib (pinned in `formal/lake-manifest.json`).
- Status: `complete` for Results 1-6 of PROOF.md.

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.OnlineConvex.ogd_regret_telescope` | real inner product space `E`; `x (t+1) = x t - eta • g t`, `eta > 0`: `sum_{t<T} inner (g t) (x t - u) <= ‖x 0 - u‖^2/(2 eta) + (eta/2) sum ‖g t‖^2` |
| 2 | `Formal.Stats.OnlineConvex.proj_step_contracts` | `K` convex, `y in K`, `u in K`, `‖z - y‖ = ⨅ w : K, ‖z - w‖`: `‖y - u‖^2 <= ‖z - u‖^2` |
| 2 | `Formal.Stats.OnlineConvex.ogd_step_inequality` | `eta > 0`, `‖xNext - u‖^2 <= ‖(x - eta • g) - u‖^2`: `inner g (x - u) <= (‖x-u‖^2 - ‖xNext-u‖^2)/(2 eta) + (eta/2)‖g‖^2` |
| 3 | `Formal.Stats.OnlineConvex.ogd_convex_regret` | hypotheses (SG) `f t (x t) + inner (g t) (u - x t) <= f t u` and (ST) for all `t`, `eta > 0`: loss regret `<=` the Result 1 ceiling |
| 3 | `Formal.Stats.OnlineConvex.projected_ogd_regret` | `K` convex, `u in K`, `x t in K`, `x (t+1)` the metric projection of `x t - eta • g t` onto `K` (stated as `‖z - x (t+1)‖ = ⨅ w : K, ‖z - w‖`), (SG): same bound |
| 4 | `Formal.Stats.OnlineConvex.ogd_opt_stepsize` | `D, G, T, eta > 0`: `D G sqrt T <= D^2/(2 eta) + (eta/2) T G^2`; equality at `D/(G sqrt T)`; equality implies `eta = D/(G sqrt T)` |
| 4 | `Formal.Stats.OnlineConvex.ogd_regret_sqrtT` | (SG), (ST) with `eta = D/(G sqrt T)`, `‖x 0 - u‖ <= D`, `‖g t‖ <= G`, `0 < T`: regret `<= D G sqrt T` |
| 5 | `Formal.Stats.OnlineConvex.ogd_strongly_convex_regret` | `mu > 0`, (SC), (ST) with `eta_t = 1/(mu(t+1))`: regret `<= sum ‖g t‖^2/(2 mu (t+1))` |
| 5 | `Formal.Stats.OnlineConvex.ogd_strongly_convex_log_regret` | additionally `‖g t‖ <= G`: regret `<= G^2 (1 + log T)/(2 mu)` |
| 6 | `Formal.Stats.OnlineConvex.sum_div_sqrt_cumsum_le` | `a k >= 0`, `S 0 >= 0`, `S (k+1) = S k + a k`, `S (k+1) > 0` for `k < T`: `sum a k/sqrt (S (k+1)) <= 2 (sqrt (S T) - sqrt (S 0)) <= 2 sqrt (S T)` |

## Modelling assumptions taken as hypotheses

- (SG) / (SC): the subgradient (strong-convexity) inequality of `f t` at `x t`, evaluated only at the
  comparator `u`. Convexity of `f t` is not stated separately; it is what makes (SG) true.
- (ST): the step does not increase the squared distance to `u` relative to the plain gradient
  step (an equality, `ogd_step_inequality` input, for unprojected OGD).
- Gradient and initial-distance bounds `G`, `D` where used.

## Not formalized

- The AdaGrad algorithm and its regret bound (only the scalar lemma, Result 6, is proved).
- Stochastic gradients, bandit feedback, lower bounds on regret, general Banach spaces.
- Existence of the metric projection (it is assumed through `hproj`; Mathlib provides it for closed
  convex sets in complete spaces).

## Trust

Kernel-checked Lean. The axiom audit is the generated file
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean); a local `#print axioms`
on `ogd_strongly_convex_log_regret` and `proj_step_contracts` showed `propext`, `Classical.choice`,
`Quot.sound`.
