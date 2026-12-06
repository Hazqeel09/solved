# Anytime stopping and time allocation: Lagrangian (equal-marginal-return) optimality with uniqueness

## Setting

Performance-profile model (Zilberstein 1996): the quality of an anytime computation after running time `t` is `Q(1 - e^{-λt})` with `Q, λ > 0` (a common illustrative profile, a **modelling assumption**; real profiles are measured). Delay costs `L t` with `L > 0` are linear (also a modelling assumption). All Lean statements are over real numbers.

## Results

1. **Optimal stopping with uniqueness.** `U(t) = Q(1-e^{-λt}) - L t`. (a) If `L < λQ`, `t* = (1/λ) ln(λQ/L) > 0` is the unique global maximizer of `U` over ℝ. (b) If `λQ ≤ L`, `0` is the unique maximizer of `U` over `t ≥ 0`. Lean: `Formal.Physics.AnytimeLockstep.anytime_opt_stop`.
2. **Constrained water-filling time allocation.** Tasks `i` in a finite set with `Q_i, λ_i > 0`; fix `μ > 0` and put `ts_i = max(0, (1/λ_i) ln(λ_i Q_i/μ))`. **Hypothesis:** `Σ ts_i = T` (the existence of such `μ` for a given `T` is not proved). Then every `t` with `t_i ≥ 0` and `Σ t_i = T` satisfies `Σ Q_i(1-e^{-λ_i t_i}) ≤ Σ Q_i(1-e^{-λ_i ts_i})`, with equality iff `t = ts`. Tasks with `λ_i Q_i < μ` get time 0. Lean: `Formal.Physics.AnytimeLockstep.anytime_waterfilling`.
3. **Logarithmic allocation (Gibbs).** Positive weights `w_i`, `W = Σw_i`, `T > 0`; for all positive `t` with `Σ t_i = T`: `Σ w_i ln t_i ≤ Σ w_i ln(T w_i/W)`, and equality implies `t_i = T w_i/W` for all `i`. Lean: `Formal.Physics.AnytimeLockstep.episode_time_alloc`.
4. **Elementary leftovers (relabelled).** (a) `t ≤ ⌈t/Δ⌉Δ < t+Δ`: `Formal.Physics.AnytimeLockstep.lockstep_grid_lag`. (b) the clamped score `min 1 (max 0 ((x-f)/(r-f)))` lies in `[0,1]` and is `1/(r-f)`-Lipschitz (sharpness not claimed): `Formal.Physics.AnytimeLockstep.clamped_score_lip`. (c) a convex combination `w s_vis + (1-w) s_hid` with `s_hid ∈ [0,1]` lies in `[w s_vis, w s_vis + 1-w]`: `Formal.Physics.AnytimeLockstep.portfolio_avg_gap`.

## Proofs

**1.** With `z = -λ(t-t*)`, `U(t*) - U(t) = (L/λ)(e^z - 1 - z)`, since `e^{-λt*} = L/(λQ)`. By `e^z ≥ 1+z` this is `≥ 0`, and `> 0` when `z ≠ 0` (`Real.add_one_lt_exp`), giving uniqueness. For (b): `e^{-λt} > 1 - λt` for `t ≠ 0`, so for `t > 0`, `U(t) < Qλt - Lt ≤ 0 = U(0)`.

**2.** Case `ln(λ_iQ_i/μ) ≥ 0`: `ts_i = ln(λ_iQ_i/μ)/λ_i`, `e_i = e^{-λ_i ts_i} = μ/(λ_iQ_i)`. For any real `x`, `e^{-λ_i x} = e_i e^{-λ_i(x-ts_i)} ≥ e_i(1 - λ_i(x-ts_i))`, so `Q_i(1-e^{-λ_i x}) ≤ Q_i(1-e_i) + μ(x-ts_i)` using `Q_iλ_ie_i = μ`; strict if `x ≠ ts_i`. Case `λ_iQ_i < μ`: `ts_i = 0` and for `x ≥ 0`, `Q_i(1-e^{-λ_i x}) ≤ Q_iλ_i x ≤ μ x`, strict for `x > 0`. Sum over `i`; the linear terms sum to `μ(T - T) = 0`. If some `t_j ≠ ts_j` the sum inequality is strict.

**3.** Termwise `ln(t_i/t*_i) ≤ t_i/t*_i - 1` with equality iff `t_i = t*_i`; multiply by `w_i`, sum, and use `Σ t_i = T`, `Σ w_i t_i/t*_i = (W/T)Σ t_i = W`. If equality holds, the nonnegative gaps sum to 0, so each vanishes, so `t_i = t*_i`.

**4.** Ceiling bounds; `min`/`max` are 1-Lipschitz; convex combination bounds.

## Novelty and prior work

`novelty` = **known**. Result 1 is single-variable calculus. Result 2 is the standard Lagrangian/KKT water-filling argument for separable concave resource allocation (Boyd & Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Example 5.2 and Sec. 5.5.3); allocating time among anytime algorithms with performance profiles is the setting of Zilberstein (1996) and later work on anytime-algorithm composition. Result 3 is Gibbs' inequality (`ln x ≤ x - 1`, i.e. non-negativity of relative entropy; see e.g. Cover & Thomas, *Elements of Information Theory*, Wiley, Thm 2.6.3). No priority claim is made. Search (2026-12-06, may be incomplete): web search for Zilberstein anytime allocation and water-filling; Crossref verification of the cited paper; Mathlib grep for water-filling/anytime (none).

## Verification

Lean: `formal/Formal/Physics/AnytimeLockstep.lean`. Python `solved/anytime_lockstep.py`, `tests/test_anytime_lockstep.py`: float sanity checks (labelled non-certificate): a case where the unclipped `t*_i` is negative (clipped allocation beats every nonnegative simplex grid point); water-filling beats every point of a brute-force simplex grid for three tasks; equal-marginal-return identity; perturbation strictly worse (seeded); brute-force maximizer of `Σ w ln t` on a grid equals the proportional allocation; strict-maximum checks around `t*`; boundary `λQ = L`; validation.

## Scope and limitations

The water-filling theorem assumes `μ` and `T` satisfy `Σ ts_i = T`; existence of such `μ` (monotone-continuity argument) is not formalized. Exponential profile and linear delay cost are assumptions. The constant `1/(r-f)` in 4(b) is an upper bound, not shown optimal.
