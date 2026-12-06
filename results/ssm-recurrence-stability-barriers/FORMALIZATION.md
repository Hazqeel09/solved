# Formalization: `ssm-recurrence-stability-barriers`

Module `formal/Formal/Physics/SSMStability.lean`, namespace `Formal.Physics.SSMStability`, Lean 4.34.1 / Mathlib.

| PROOF.md result | Lean theorem | Exact content |
|---|---|---|
| 1a | `Formal.Physics.SSMStability.zoh_vs_euler_stab` | `0 < lam`, `0 < Delta`: `0 < exp(-(lam*Delta)) < 1` and `2 <= lam*Delta -> 1 <= |1 - lam*Delta|`. |
| 1b | `Formal.Physics.SSMStability.euler_stable_iff` | `0 < lam`, `0 < Delta`: `|1 - lam*Delta| < 1 <-> lam*Delta < 2`. |
| 2a | `Formal.Physics.SSMStability.bilinear_tustin_stab` | `0 < lam`, `0 < Delta`: `|(1 - lam*Delta/2)/(1 + lam*Delta/2)| < 1`. |
| 2b | `Formal.Physics.SSMStability.zoh_complex_stab` | `lam : C`, `lam.re < 0`, `0 < Delta`: `||exp(Delta*lam)|| < 1`. |
| 2c | `Formal.Physics.SSMStability.tustin_complex_stab` | `lam.re < 0`, `0 < Delta`: `||(1 + Delta*lam/2)/(1 - Delta*lam/2)|| < 1`. |
| 3 | `Formal.Physics.SSMStability.ssm_bibo_l1_gain` | `|a| < 1`, `0 <= U`, `h (t+1) = a h t + b u t`, `|u t| <= U`: `|h T| <= |a|^T|h 0| + |b| U (1-|a|^T)/(1-|a|) <= |a|^T|h 0| + |b| U/(1-|a|)`. |
| 4 | `Formal.Physics.SSMStability.ssm_bibo_attained` | `0 <= a < 1`, `0 <= b`, `0 <= U`, `0 <= h 0`, `u t = U`: `|h T| = |a|^T |h 0| + |b| U (1-|a|^T)/(1-|a|)`. |
| 5 | `Formal.Physics.SSMStability.ssm_memory_horizon` | `0 < a < 1`, `0 < eps < 1`, `eps <= a^L`: `L <= log(1/eps)/log(1/a) <= log(1/eps)/(1-a)`. |
| 6 | `Formal.Physics.SSMStability.ssm_hankel_rank_le_state_dim` | `A : Matrix (Fin N) (Fin N) R`, `b c : Fin N -> R`, any `m n`: `(hankel A b c m n).rank <= N`. Support: `hankel_eq_obs_mul_ctrl`. |
| 7 | `Formal.Physics.SSMStability.ssm_delay_kernel_state_dim` | If `markov A b c k = if k = k0 then 1 else 0` for all `k <= 2*k0` then `k0 + 1 <= N`. |
| 8 | `Formal.Physics.SSMStability.ssm_recall_not_injective` | `N < L`: `exists u : Fin L -> R, u != 0 and (ctrlMat A b L) *v u = 0`. |

Convention: `x_t = A x_{t-1} + b u_t`, `y_t = c . x_t`; `markov A b c k = c ⬝ᵥ ((A^k) *ᵥ b)` is the response `k` steps after an impulse; `hankel A b c m n` has entry `markov A b c (i+j)`; `obsMat`, `ctrlMat` as in PROOF.md.

## Modelling assumptions taken as hypotheses

- Scalar-channel decay `A = -lam` with `lam > 0` (or complex `Re lam < 0`) for Results 1 and 2.
- Bounded input `|u t| <= U` for Result 3; the sign conditions of Result 4.
- Linear time-invariant single-input single-output dynamics over `R` for Results 6 to 8.

## Not formalized

Converse of Result 6 (minimal realization dimension equals Hankel rank); attainment `N = k0 + 1` by a shift register (tested in Python only); selective or time-varying SSMs; spectral-radius statements for general matrices; multi-input versions.

## Removed

`ssm_state_rank_floor` (a counting identity `sum_{i<L} [i >= N] = L - N` with no SSM operator) was removed; Results 6 to 8 replace it.

## Trust

Checked by the Lean kernel; no `sorry`, no added axioms. The axiom audit is generated into `formal/FormalTests/Axioms.lean` by the integrator.
