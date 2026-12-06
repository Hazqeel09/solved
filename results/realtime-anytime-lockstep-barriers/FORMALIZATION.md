# Formalization: `realtime-anytime-lockstep-barriers`

Module: `formal/Formal/Physics/AnytimeLockstep.lean`; namespace `Formal.Physics.AnytimeLockstep`; Lean 4.34.1 with Mathlib.

| PROOF.md result | Lean theorem | Exact content |
| --- | --- | --- |
| 1 | `Formal.Physics.AnytimeLockstep.anytime_opt_stop` | `0<Qmax, lam, L`: if `L < lam*Qmax`, `tStar>0`, `U t ≤ U tStar` for all real `t`, and `U t = U tStar → t = tStar`; if `lam*Qmax ≤ L`, for `0 ≤ t`: `U t ≤ U 0` and `U t = U 0 → t = 0` |
| 2 | `Formal.Physics.AnytimeLockstep.anytime_waterfilling` | finite `ι`, `Q i, lam i > 0`, `μ > 0`, `∑ i, max 0 ((1/lam i) log(lam i Q i/μ)) = T`, `0 ≤ t i`, `∑ t i = T`: total quality `≤` its value at `ts i = max 0 (...)`, and equality `↔ ∀ i, t i = ts i` |
| 3 | `Formal.Physics.AnytimeLockstep.episode_time_alloc` | positive `w`, `t`, `T`, `∑ t = T`: `∑ w log t ≤ ∑ w log(T w/W)` and equality `→ ∀ i, t i = T*w i/W` |
| 4(a) | `Formal.Physics.AnytimeLockstep.lockstep_grid_lag` | `0≤t`, `0<delta`: `t ≤ ⌈t/delta⌉ delta < t+delta` |
| 4(b) | `Formal.Physics.AnytimeLockstep.clamped_score_lip` | `f<r`: score in `[0,1]` and `|S x - S y| ≤ |x-y|/(r-f)` |
| 4(c) | `Formal.Physics.AnytimeLockstep.portfolio_avg_gap` | `w ≤ 1`, `0 ≤ sHid ≤ 1`: the two bounds of the combination |

## Modelling assumptions taken as hypotheses

Exponential performance profile and linear delay cost are encoded in the definition of `U` and of the quality sum; the budget condition `∑ ts_i = T` (existence of `μ`) in Result 2 is a hypothesis.

## Not formalized

Existence of the multiplier `μ` for a given `T`; optimality of the Lipschitz constant; general (non-exponential) concave performance profiles; any link between lockstep ticks and the optimization results.

## Trust

Kernel-checked; no `sorry`/axioms/`native_decide`. Axiom audit generated in `formal/FormalTests/Axioms.lean` by the integrator.
