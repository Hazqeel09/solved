# Formalization: equilibrium Hopfield barrier

Module: [`formal/Formal/Biophysics/HopfieldBarrier.lean`](../../formal/Formal/Biophysics/HopfieldBarrier.lean). Namespace `Solved.Biophysics.Hopfield`. Toolchain: Lean 4.34.1 with Mathlib (see `formal/lean-toolchain`).

Definitions: `polyNum`, `polyDeriv`, `polyResp` (1D response `N/D` with `alpha`, `beta : Fin (n+1) -> R`), `respDeriv`, `multiPoly`, `multiResp` (response over the box `prod_k Fin (cap k + 1)`), `foldCapacity` (`C`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| derivative of `r` | `Solved.Biophysics.Hopfield.polyResp_hasDerivAt` | `polyResp` has derivative `respDeriv` at every `x` with `D(x) != 0` |
| Theorem 1.1 | `Solved.Biophysics.Hopfield.semilog_deriv_double_sum` | for all real `alpha, beta`, `x` with `D(x) != 0`: `D^2 * (x * respDeriv) = sum_{i,j} (i - j) alpha_i (beta_j - alpha_j) x^{i+j}` (no sign hypotheses needed) |
| Theorem 1.2 | `Solved.Biophysics.Hopfield.pointwise_sharpness_bound` | `0 <= alpha_i <= beta_i`, `x > 0`, `D(x) > 0`: `abs(x * r') <= n * r * (1 - r)` |
| Theorem 1.2 (global form) | `Solved.Biophysics.Hopfield.global_hopfield_barrier` | same hypotheses: `abs(x * r') <= n/4` |
| Theorem 1.3 | `Solved.Biophysics.Hopfield.pointwise_sharpness_rigidity` | `n > 0`, `0 <= alpha_i <= beta_i`, `x_0 > 0`, `0 < r(x_0) < 1`, `x_0 r'(x_0) = n r (1 - r)`: `beta_0 > 0`, `beta_n > 0` and `r(x) = beta_n x^n/(beta_0 + beta_n x^n)` for all `x > 0` |
| Theorem 2 | `Solved.Biophysics.Hopfield.superselectivity_tradeoff` | same hypotheses with `r(x) > 0`: `x r'/r + n r <= n` |
| Theorem 3.1 | `Solved.Biophysics.Hopfield.multi_odds_ratio_barrier` | any `m`, `cap`, `0 <= alpha <= beta` on the box, `x, x' > 0`, `D(x), D(x') > 0`: `r(x')(1 - r(x)) <= foldCapacity * r(x)(1 - r(x'))` |
| Theorem 3.2 | `Solved.Biophysics.Hopfield.finite_fold_hill_rigidity` | `n > 0`, `0 < x_1 < x_2`, `0 < r(x_1) < 1`, equality with factor `(x_2/x_1)^n`: `beta_0, beta_n > 0` and the Hill form |
| Theorem 4.1 | `Solved.Biophysics.Hopfield.multi_occupancy_separation` | `abs(r(x') - r(x)) <= (sqrt C - 1)/(sqrt C + 1)` under the hypotheses of Theorem 3.1 |
| Theorem 4.2 | `Solved.Biophysics.Hopfield.separation_ceiling_eq_tanh` | `(sqrt C - 1)/(sqrt C + 1) = tanh((1/4) sum_k cap_k abs(log(x'_k/x_k)))` for positive `x, x'` |
| Theorem 4.3 | `Solved.Biophysics.Hopfield.multi_hopfield_attained` | for all `m`, `cap`, positive `x, x'`: exists `0 <= alpha <= beta` with `D(x), D(x') > 0` such that equality holds in both Theorem 3.1 and Theorem 4.1 |
| Theorem 5 | `Solved.Biophysics.Hopfield.occupancy_threshold_valency` | `theta_on, theta_off` in `(0, 1)`, `r(x_on) >= theta_on`, `r(x_off) <= theta_off`: `log(theta_on (1 - theta_off)/(theta_off (1 - theta_on))) <= sum_k cap_k abs(log(x_on,k/x_off,k))` |

The theorem `occupancy_threshold_valency` was previously named `therapeutic_window_valency`; the statement is unchanged.

## Modelling assumptions taken as hypotheses

- The response is the rational function with `0 <= alpha_i <= beta_i`; that this class is exactly the response of a detailed-balanced Markov graph (Martinez-Corral et al. 2024) is an assumption, not a Lean statement.
- Concentrations are strictly positive and `D > 0`.

## Not formalized

- The derivation of the response class from equilibrium Markov graphs (linear framework).
- Stephan's Theorem 3.1 (`M - m` refinement) and any statement outside `0 <= alpha_i <= beta_i`.
- The integer corollary `n >= ceil(ln(odds ratio)/ln c)` (it follows from `occupancy_threshold_valency` with `m = 1` by rounding); the worked tables are computed in Python only.

## Trust

Kernel-checked; no `sorry`, `admit` or `native_decide` (enforced by `python -m scripts.check_catalogue`). The axiom audit in `formal/FormalTests/Axioms.lean` (generated) lists the standard axioms `propext`, `Classical.choice`, `Quot.sound` for each theorem above.
