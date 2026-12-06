# Blind-window pursuit: reachable balls and the minimax miss value

Motivation only: a pursuer that observes another agent with a delay `tau` must fix part of its
motion before the last `tau` time units of the other agent's motion are known. No operational or
engineering claim is made; the statements below are about bounded-acceleration double integrators
in a real normed space.

## Setting

- `E` is a real Banach space (norm `|.|`; completeness is needed for the Bochner integral). Attainment statements
  additionally assume `E` non-trivial (`Nontrivial E`). The tests use `E = R` and `E = R^2`.
- A control on `[0, tau]` is a function `a : R -> E` that is interval-integrable on `[0, tau]` with
  `|a(s)| <= A` for `s in [0, tau]` ("admissible"). Controls are open-loop (no feedback inside the
  window).
- Dynamics `x'' = a` with `x(0) = x0`, `x'(0) = v0` are represented in integral form
  (**modelling assumption**, not an ODE-uniqueness theorem): `vel(t) = v0 + int_0^t a`,
  `pos(tau) = x0 + int_0^tau vel(t) dt` (Lean `vel`, `pos`).
- Blind window: the state `(x0, v0)` is the last observation; the window `[0, tau]` is the delay.
  Pursuer P and evader E have bounds `A_P, A_E >= 0`. Write `c_P = x_P + tau v_P`,
  `c_E = x_E + tau v_E`, `r_P = A_P tau^2 / 2`, `r_E = A_E tau^2 / 2`, `D = |c_P - c_E|`.
  Miss = `|pos_P(tau) - pos_E(tau)|`. "Pursuer-first" = P commits a control (blind) and E answers
  adversarially; "evader-first" = E commits and P answers.
- `tau > 0` and `A >= 0` unless stated.

## Results

1. **Reachable set** (standard; see Novelty). For `tau > 0`, `{pos(tau) : a admissible}` equals the
   closed ball of radius `A tau^2 / 2` about `x0 + tau v0`.
   Lean: `Formal.Physics.DelayIntercept.reach_eq_closedBall` (inclusion: `pos_sub_le`).
2. **Worst case against a committed point** (`E` non-trivial). For any `y in E`:
   every admissible control gives `|y - pos(tau)| <= |y - c| + r`, and a constant control attains
   equality. Lean: `Formal.Physics.DelayIntercept.evader_worst_miss`.
3. **Blind pursuit value** (`E` non-trivial). With `V = max(0, D - r_P) + r_E`:
   (a) some pursuer control (constant) satisfies miss `<= V` against every admissible evader
   control; (b) against every admissible pursuer control some evader control (constant) gives
   miss `>= V`. So `V` is the exact pursuer-first value, attained on both sides.
   Lean: `Formal.Physics.DelayIntercept.blind_pursuit_value` (witnesses stated as constant controls `fun _ => u`).
4. **Guaranteed capture** (`E` non-trivial). Some pursuer control guarantees miss `<= R` against
   all evader controls iff `r_E <= R` and `D <= r_P + (R - r_E)`.
   Lean: `Formal.Physics.DelayIntercept.blind_capture_iff`.
5. **Evader-first value and the commitment gap** (`E` non-trivial). With `W = max(0, D + r_E - r_P)`:
   every admissible evader control admits a pursuer reply with miss `<= W`, and some evader control
   forces miss `>= W` against every pursuer control (Lean `evader_first_value`; the witnesses are
   constant controls). If `D < r_P` and `r_E > 0` then `W < V` (Lean `commit_order_gap`), and
   consequently no pair of admissible open-loop controls is a saddle point (Lean `no_pure_saddle`).
   Lean: `Formal.Physics.DelayIntercept.evader_first_value`,
   `Formal.Physics.DelayIntercept.commit_order_gap`, `Formal.Physics.DelayIntercept.no_pure_saddle`.

Elementary lemmas (kept; none is a named theorem):

6. Two-point floor: for unit `e`, `y`, `delta = a_e tau^2 / 2`:
   `delta <= max |y - (p + delta e)| |y - (p - delta e)|`, equality at `y = p`.
   `Formal.Physics.DelayIntercept.latency_sq_miss_floor`. (Special case of Result 2 up to the
   worst point.)
7. First-order lag deficit `a_p t^2/2 - x(t) = a_p tau_a (t - tau_a (1 - e^{-t/tau_a})) in (0, a_p tau_a t)`
   for the given formula `x(t)` (the formula for `x` is assumed, not derived from an ODE in Lean).
   `Formal.Physics.DelayIntercept.actuator_lag_penalty`.
8. `a_e tau^2/2 + m <= R <-> tau <= sqrt(2 (R - m)/a_e)` for `a_e > 0`, `m < R`, `tau >= 0`.
   `Formal.Physics.DelayIntercept.zem_capture_feasible`. (The condition of Result 4 with `D = r_P = 0` and `R` replaced by `R - m`, `tau_eff = tau`.)
9. Constant accelerations from rest: for `a_p <= a_e` the gap `d0 + (a_e - a_p)T^2/2` stays positive;
   for `a_e < a_p` it vanishes at `T* = sqrt(2 d0/(a_p - a_e))`. This is elementary kinematics, not
   an Isaacs theorem. `Formal.Physics.DelayIntercept.constant_accel_gap_closure`
   (formerly `maneuver_ratio_wall`).
10. `a_e (d0/V)^2/2 < w <-> d0 < V sqrt(2w/a_e)` for positive data.
    `Formal.Physics.DelayIntercept.ballistic_coast_cutoff`.

## Proofs

*Result 1.* Write `w(t) = int_0^t a`. Admissibility gives `|w(t)| <= A t` on `[0, tau]`
(`norm_integral_le_of_norm_le_const`). `w` is continuous on `[0, tau]` (primitive of an integrable
function), hence integrable, so `pos - (x0 + tau v0) = int_0^tau w`, and
`|int_0^tau w| <= int_0^tau A t dt = A tau^2/2`. Conversely, for `y` with `|y - c| <= A tau^2/2` take the
constant control `u = (2/tau^2)(y - c)`, `|u| <= A`; then `vel(t) = v0 + t u`, `pos(tau) = x0 + tau v0 + (tau^2/2) u = y`.

*Result 2.* Upper bound: `y - pos = (y - c) - (pos - c)` and Result 1. Attainment: decompose
`y - c = |y - c| w` with `|w| = 1` (any unit `w` if `y = c`; needs `E` non-trivial) and use the
constant control with endpoint `c - r w`; then `y - (c - r w) = (|y - c| + r) w`.

*Result 3.* The set of pursuer endpoints is the ball `B(c_P, r_P)` (Result 1). The distance from `c_E`
to `B(c_P, r_P)` is `max(0, D - r_P)`, attained (`ball_dist`: if `D <= r_P` the point `c_E`; otherwise
`c_P + (r_P/D)(c_E - c_P)`; lower bound by the triangle inequality). (a) Take the pursuer control with
that endpoint `y*`; by Result 2 the worst miss is `|y* - c_E| + r_E = V`. (b) For any pursuer control with
endpoint `y in B(c_P, r_P)`, Result 2 gives an evader control with miss `|y - c_E| + r_E >= V`.

*Result 4.* (->) apply (b) of Result 3 to the guaranteeing control: `V <= R`, i.e. `r_E <= R` and
`D - r_P <= R - r_E`. (<-) `V <= R` by `max(0, D - r_P) <= R - r_E`, then (a).

*Result 5.* Reply: for a fixed evader endpoint `z` with `|z - c_E| <= r_E`, `|z - c_P| <= D + r_E`; pick the
pursuer endpoint of `ball_dist(c_P, z, r_P)`, giving miss `max(0, |c_P - z| - r_P) <= W`. Forcing: take the
evader constant control with endpoint `c_E + r_E w`, `w` the unit direction of `c_E - c_P` (any unit if
equal); then `|z - c_P| = D + r_E`, and any pursuer endpoint `y` has `|y - c_P| <= r_P`, so
`|y - z| >= D + r_E - r_P`. Gap: if `D < r_P`, `V = r_E` while `W = max(0, D + r_E - r_P) < r_E`.

*Results 6-10.* Algebra: Result 6 is the triangle inequality on `p+ - p-`; Result 7 uses `1 - x < e^{-x} < 1`
for `x = t/tau_a > 0`; Results 8-10 are monotonicity of `x -> x^2` on `[0, inf)`.

## Novelty and prior work

Status: **known**. Results 1-5 are a re-derivation, in a finite-horizon open-loop setting, of classical facts:

- The reachable set of a bounded-control linear system `x'' = a`, `|a| <= A`, is the integral of the control
  set, here a ball of radius `A tau^2/2` about free flight. This is the attainable-set argument of linear
  pursuit-evasion theory (Pontryagin, "A linear differential pursuit game"; Hajek, *Pursuit Games*, Academic
  Press 1975, which treats linear games). I have not verified section numbers in either work.
- The ball-versus-ball capture condition `D <= r_P + (R - r_E)` is a geometric-difference (Minkowski) argument
  of the Pontryagin type. Isaacs, *Differential Games* (Wiley 1965), supplies the
  game-of-degree framework (value of a pursuit game), not this formula.
- Distance from a point to a ball is `max(0, centre distance - radius)`, and the farthest point of a ball is at
  centre distance plus radius (elementary normed-space geometry).
- Delayed-information games with feedback strategies and bounded speeds are treated by Shinar and Glizer
  ("New Approach to Improve the Accuracy in Delayed Information Pursuit-Evasion Games"), Shinar 1981
  ("Solution Techniques for Realistic Pursuit-Evasion Games"), and recently arXiv 2606.24542. These differ from
  the open-loop window setting here.

I do not claim novelty or priority for any result. The Isaacs reference in the sources is a 1967 review (Vajda,
*Mathematical Gazette*) of the book; the book is the intended source.

Search record (2026-12-06; the search may be incomplete): arXiv API queries combining pursuit/evasion/delay
(12 hits, none computing this value), WebSearch for "pursuit-evasion differential game observation delay
reachable set double integrator bounded acceleration minimax miss distance", for Lean/Mathlib
formalizations of pursuit-evasion games (none found), and for Shima/Shinar delayed-guidance miss distance.
Closest items (related, not the same statement): arXiv 2606.24542 (reach-avoid with defender information delay, simple motion), arXiv 2603.05363
(estimation delays in stochastic guidance), arXiv 2508.01570 (velocity-constrained double-integrator
pursuer). No Lean or Mathlib formalization of these statements was found; as
they are classical, none is claimed new.

## Verification

- Lean: `formal/Formal/Physics/DelayIntercept.lean` (kernel-checked on the verification pod, no
  `sorry`).
- Python (`solved/delayed_intercept.py`, `tests/test_delayed_intercept.py`): exact Fraction arithmetic.
  Independent oracle: exact step-by-step simulation of the discrete game with piecewise-constant accelerations
  (1D, 3 cells, 5 x 3 control levels), brute-force min-max and max-min enumeration compared with `V` and
  `W` on aligned data; 2D Pythagorean constant-control enumeration; random 1D property tests with fixed
  seeds; edge cases `tau = 0`, zero authority, `D < r_P` (gap) and `D` large (no gap).

## Scope and limitations

- Open-loop windows only: no feedback inside the window; no claim about feedback strategies, state
  constraints or speed bounds, and no claim about any real system.
- The integral form of `x'' = a` is the model; Lean does not derive it from an ODE.
- The pure-strategy gap in Result 5 does not claim a mixed-strategy value.
- Elementary lemmas 6-10 are textbook algebra/calculus and carry no novelty.
