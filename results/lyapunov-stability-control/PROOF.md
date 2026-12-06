# Discrete-time Lyapunov decay, ISS tubes, one-step scalar LQR, actuator-saturation escape, and deadzone steps

## Setting

All objects are real scalars or real sequences indexed by `k ∈ ℕ`. Every statement is an elementary consequence of the stated recursion; no continuous-time or vector-state theory is used.

- **Lyapunov decay.** `V : ℕ → ℝ`, `V(k) ≥ 0`, `V(k+1) ≤ (1-α)V(k)`, `0 < α < 1`. `V` is any nonnegative sequence satisfying the inequality (for instance `V(k) = V(x_k)` along a trajectory of a system with a Lyapunov function with that decrease; the existence of such a `V` is a hypothesis, not derived).
- **ISS recursion.** `V(k+1) ≤ ρ V(k) + γ d`, `0 ≤ ρ < 1`, `γ, d ≥ 0` (`d` a bound on the disturbance size). This is the dissipation inequality of a discrete-time ISS-Lyapunov function with linear gains (Jiang and Wang 2001); assuming that the inequality holds is a modelling assumption.
- **Scalar one-step LQR.** `x⁺ = a x + b u`, stage cost `q x² + r u²` (`q ≥ 0`, `r > 0`) and terminal cost `p (x⁺)²` (`p ≥ 0`). `D = r + b²p`, `K* = abp/D`, `p⁺ = q + a²pr/D`.
- **Saturation.** `x_{k+1} = a x_k + u_k`, `a > 1`, `|u_k| ≤ u_max`, `u_max > 0`, `u_k` arbitrary otherwise (including state-dependent).
- **Deadzone step.** Radius `ε > 0`, step `η > 0`; from `x` the step moves inward by `η` (`x - η` if `x ≥ 0`, `x + η` otherwise).

## Results

1. (Kalman and Bertram 1960, discrete-time part; elementary.) `V(k) ≤ (1-α)^k V(0) ≤ exp(-αk) V(0)` for all `k`. Lean: `Formal.Physics.LyapunovCtrl.lyapunov_exp_contract`.
2. (Jiang and Wang 2001 for ISS-Lyapunov functions; elementary for the recursion.) With `R = γd/(1-ρ)`: `V(k+1) - R ≤ ρ(V(k) - R)`, `V(k) ≤ R + ρ^k(V(0) - R)`, and `V(0) ≤ R → V(k) ≤ R` for all `k`. Lean: `Formal.Physics.LyapunovCtrl.iss_disturbance_tube`.
3. (Completion of squares in the one-step dynamic-programming recursion for LQ control; elementary, proof below.) With the definitions above, `D > 0`, `p⁺ ≥ 0`, and for all `x, u`: `q x² + r u² + p(ax + bu)² = p⁺ x² + D(u + K*x)²`; hence `p⁺x² ≤` the one-step cost, with equality iff `u = -K* x`. Lean: `Formal.Physics.LyapunovCtrl.lqr_bellman_riccati_opt` (identity and inequality), `Formal.Physics.LyapunovCtrl.lqr_minimiser_unique` (equality iff `u = -K*x`).
   - This is the single backward Riccati step with terminal weight `p`. The infinite-horizon Riccati equation, existence and stabilisation of its solution are not claimed.
4. (Elementary; proof below; for the broader setting of control under actuator saturation see Hu and Lin 2001.) Let `R = u_max/(a-1)`. If `|x_0| > R` and `δ = |x_0| - R`, then for every admissible control sequence and every `k`: `|x_k| ≥ R + a^k δ` and `|x_k| < |x_{k+1}|`. So the unstable mode escapes to infinity under every saturated input from outside the interval `[-R, R]`. Lean: `Formal.Physics.LyapunovCtrl.actuator_sat_roa_wall`.
5. (Elementary.) For `ε, η > 0`: `|ε - η| ≤ ε ↔ η ≤ 2ε`; if `η ≤ ε` the inward step from every `x ∈ [-ε, ε]` stays in `[-ε, ε]`; if `2ε < η` then `ε - η < -ε`. Lean: `Formal.Physics.LyapunovCtrl.deadzone_chatter_bound`.

## Proofs

1. Induction gives `V(k) ≤ (1-α)^k V(0)`; `1 - α ≤ e^{-α}` (`1 + t ≤ e^t`) and `V(0) ≥ 0` give the exponential form.
2. Subtract `R` and use `(1-ρ)R = γd` to get `V(k+1) - R ≤ ρ(V(k) - R)`; induction (`ρ ≥ 0`) gives the closed form; if `V(0) ≤ R` the right side is `≤ R` because `ρ^k ≥ 0`.
3. Expand: `q x² + r u² + p(ax+bu)² = (q + pa²)x² + 2pab xu + D u²`. Completing the square in `u`: `D(u + (pab/D)x)² + (q + pa² - p²a²b²/D)x²`, and `pa² - p²a²b²/D = pa²(D - pb²)/D = a²pr/D`. Equality case: `D > 0`, so the square vanishes iff `u = -K*x`.
4. `|x_{k+1}| ≥ a|x_k| - |u_k| ≥ a|x_k| - u_max`. Induct on `|x_k| ≥ R + a^kδ`: `a(R + a^kδ) - u_max = R + a^{k+1}δ` since `(a-1)R = u_max`. Monotonicity: `|x_k| > R` gives `a|x_k| - u_max > |x_k|`.
5. Case analysis on the sign of `x`.

## Novelty and prior work

Known; all five results are elementary and standard. The earlier version of this entry cited only Sontag 1989 ("Smooth stabilization implies coprime factorization"), which concerns continuous-time smooth stabilisation and coprime factorisation and is unrelated to these discrete-time statements; it has been removed. Related references (titles verified through Crossref on 2026-12-06): Kalman and Bertram 1960 (discrete-time Lyapunov method), Jiang and Wang 2001 (discrete-time ISS), Hu and Lin 2001 (book on control with actuator saturation; no specific chapter or theorem is cited). No novelty is claimed.

## Verification

- Lean: `formal/Formal/Physics/LyapunovCtrl.lean`. See [FORMALIZATION.md](FORMALIZATION.md).
- Python: `tests/test_lyapunov_ctrl.py` against `solved/lyapunov_ctrl.py`. Independent oracles:
  - random admissible sequences (exact `Fraction`s, fixed seeds) checked against the envelopes, plus worst-case sequences that attain them with equality;
  - `(1-α)^k ≤ e^{-αk}` by interval arithmetic;
  - LQR minimiser and minimum recovered by an exact three-point parabola fit of the cost, independent of the `K*` and `p⁺` formulas, with strict uniqueness on a grid; degenerate `b = 0` and `p = 0` cases;
  - saturation trajectories under random admissible controls and under the worst-case control (equality), and the threshold case `|x_0| = R`;
  - deadzone threshold by exhaustive grid in `η`, including interior starting points.

## Python-checked remarks (not Lean statements, not Results)

- Attainment: `u_k = -u_max·sign(x_k)` gives `|x_k| = R + a^k δ` exactly, and `x_0 = R` with that control stays at `R`. The Lean theorem proves only the escape lower bound; the converse (staying bounded from `|x_0| ≤ R`) is not claimed.
- Worst-case sequences attain the geometric bound `(1-α)^k V(0)` of result 1 and the bound of result 2 with equality (not the `exp(-αk)` envelope); for result 5 and `ε < η ≤ 2ε`, interior starting points can leave `[-ε, ε]`.

## Scope and limitations

- Scalar systems and one-step LQR only; no vector-state, continuous-time, or infinite-horizon claims.
- Results 1 and 2 assume the stated difference inequalities; constructing a Lyapunov or ISS-Lyapunov function for a given system is not addressed.
- "Escape wall" means escape of the scalar open-loop-unstable mode; it is not a region-of-attraction estimate for a nonlinear system.
