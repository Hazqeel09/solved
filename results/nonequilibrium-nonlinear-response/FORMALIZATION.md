# Formalization: rank-1 response bounds and the Markov ring

Module: [`formal/Formal/Biophysics/NonequilibriumResponse.lean`](../../formal/Formal/Biophysics/NonequilibriumResponse.lean). Namespace `Solved.Biophysics.Noneq`. Toolchain: Lean 4.34.1 with Mathlib (see `formal/lean-toolchain`).

Definitions: `rank1Resp`, `rank1Deriv` (rank-1 form and its derivative); `ringPos`, `ringTreeWeight`, `ringSteadyWeight` (explicit Kirchhoff weights on the `N`-ring, `Fin (n+2)`).

Common hypotheses of the rank-1 theorems (called H_F in PROOF.md): `a_0, b_0, a_1, b_1 > 0`, `s > 0`, `F >= 0`, `exp(-F) * (a_0 b_1) <= a_1 b_0 <= exp(F) * (a_0 b_1)`.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| derivative | `Solved.Biophysics.Noneq.rank1Resp_hasDerivAt` | `rank1Resp` has derivative `rank1Deriv` at `s` when the denominator is nonzero |
| Theorem 1 | `Solved.Biophysics.Noneq.nonlinear_odds_ratio_bound` | H_F, `c > 0`: `r(cs)(1 - r(s)) <= ((1 + ut)/(u + t))^2 r(s)(1 - r(cs))`, `u = max(sqrt c, 1/sqrt c)`, `t = exp(F/2)` |
| Theorem 2.1 | `Solved.Biophysics.Noneq.nonlinear_tighter_than_linear` | `Delta, F > 0`: `2 log((1 + exp((Delta+F)/2))/(exp(Delta/2) + exp(F/2)))` is `< Delta tanh(F/4)` and `< min Delta F` |
| Theorem 2.2 | `Solved.Biophysics.Noneq.nonlinear_occupancy_shift` | H_F, `c > 0`: `abs(r(cs) - r(s)) <= tanh(abs(log c)/4) tanh(F/4)` |
| Theorem 2.3 | `Solved.Biophysics.Noneq.nonlinear_bounds_attained` | for `c >= 1`, `F >= 0`: there are positive `(a_0, b_0, a_1, b_1)` with `a_1 b_0 = exp(F) a_0 b_1` and equality in Theorems 1 and 2.2 at `s = 1` |
| Theorem 3 | `Solved.Biophysics.Noneq.infinitesimal_rank1_bound` | H_F: `abs(s * rank1Deriv) <= r(1 - r) tanh(F/4)` and `<= (1/4) tanh(F/4)`; renamed from `infinitesimal_ogh_bound` |
| Theorem 4 | `Solved.Biophysics.Noneq.multi_edge_composition` | reals `r_k` in `(0,1)`, `K_k >= 1` with the two step inequalities: end-to-end odds-ratio bound with `(prod K)^2` and `abs(r_m - r_0) <= tanh((1/2) sum log K)` |
| Theorem 5 | `Solved.Biophysics.Noneq.min_affinity_for_switch` | H_F, `c > 0`, `0 < theta_off < theta_on < 1`, `r(s) <= theta_off`, `r(cs) >= theta_on`: `sqrt R < u` and `2 log((u sqrt R - 1)/(u - sqrt R)) <= F` with `R = theta_on(1-theta_off)/(theta_off(1-theta_on))` |
| Theorem 6.1 | `Solved.Biophysics.Noneq.ring_steady_state` | any real `kf, kb : Fin (n+2) -> R`: constant edge flux `prod kf - prod kb` and the master-equation balance at every state for `ringSteadyWeight` |
| Theorem 6.2 | `Solved.Biophysics.Noneq.ring_cycle_affinity_ratio` | positive rates, every `A`: H_F-type two-sided bound with `abs(F)`, `F = log(prod kf/prod kb)`, for the edge-0 partition of the tree weights |
| Theorem 6.3 | `Solved.Biophysics.Noneq.ring_nonlinear_response` | positive rates, `c > 0`, `A` and `A^c` nonempty: the normalised occupancies before/after scaling `kf 0, kb 0` by `c` satisfy the odds-ratio ceiling and the two-tanh ceiling with `abs(F)` |

## Modelling assumptions taken as hypotheses

- For Theorems 1-5 the rank-1 form and the cross-ratio bound H_F are hypotheses. Nothing in Lean says that a given Markov chain produces them, except for the ring (Theorem 6).
- Theorem 4 takes the per-step inequalities as hypotheses.

## Not formalized

- The Markov-chain tree theorem for general finite irreducible chains and the resulting rank-1 reduction of the stationary occupancy under symmetric scaling of one edge.
- The bound of the cross ratio by the maximal cycle affinity for general (multicyclic) networks. No theorem of this repository asserts it; the Python tests only check it numerically on random complete 4-state graphs.
- Uniqueness of the stationary distribution of the ring (Perron-Frobenius), so `ring_steady_state` shows that `rho` is stationary, and `ring_nonlinear_response` is stated for the normalised `rho`.
- The linear-response theorem of Owen, Gingrich and Horowitz (2020) and the nonlinear identities of Bao and Liang (arXiv:2412.19602) for general networks.

## Trust

Kernel-checked; no `sorry`, `admit` or `native_decide` (enforced by `python -m scripts.check_catalogue`). The axiom audit in `formal/FormalTests/Axioms.lean` (generated) lists the standard axioms for each theorem above.
