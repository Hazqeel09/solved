# Rate-limited tilt: extremal endpoints and blind-window miss floor

Motivation only: a thrust-vectored body accelerates laterally by tilting, and tilting is rate-limited.
This restricts where it can be after a window `[0, tau]` in which it is not observed. No operational or
engineering claim is made; the statements concern a scalar double integrator whose acceleration is a
monotone function of a rate-limited angle.

## Setting

- Lateral coordinate `x'' = phi(theta(t))` in integral form (Lean `pos` of
  [delayed-intercept-miss-barriers](../delayed-intercept-miss-barriers/PROOF.md); **modelling assumption**,
  no ODE theorem).
- Parameters: `omega >= 0` (tilt-rate limit), `c >= 0` (tilt range), `|theta0| <= c`, `tau >= 0`; `phi` monotone
  on `[-c, c]`.
- Admissible tilt history (Lean `TiltAdmissible`): `theta(0) = theta0`, `|theta(s)| <= c` on `[0, tau]`,
  `|theta(t) - theta(s)| <= omega |t - s|` on `[0, tau]`, and `phi o theta` interval-integrable.
- Extremal histories: `tiltHi(s) = min(theta0 + omega s, c)`, `tiltLo(s) = max(theta0 - omega s, -c)`.
  `Xhi`, `Xlo` denote the endpoints `pos x0 v0 (phi o tiltHi) tau`, `pos x0 v0 (phi o tiltLo) tau`.
- Altitude-hold instance (modelling): thrust `T` with `T cos theta = g` gives lateral acceleration
  `T sin theta = g tan theta`; feasible while `g / cos theta <= a_max`.

## Results

1. **Extremal endpoints.** `tiltHi` and `tiltLo` are admissible, and every admissible history has
   `Xlo <= pos(phi o theta) <= Xhi`; both bounds are attained (by `tiltLo`, `tiltHi`).
   Lean: `Formal.Physics.ThrustIntercept.tilt_reach_extremes` (with `tilt_between`, `tiltHi_admissible`,
   `tiltLo_admissible`).
2. **Blind-window miss floor.** For every committed lateral position `y`, the worst admissible history gives
   miss exactly `max(|y - Xhi|, |y - Xlo|)` (upper bound for all histories; attained); `Xlo <= Xhi`; this is
   `>= (Xhi - Xlo)/2` for all `y`, with equality at `y = (Xhi + Xlo)/2`.
   Lean: `Formal.Physics.ThrustIntercept.tilt_blind_miss_floor`.
3. **Rate limits never enlarge the reach.** `Xhi - Xlo <= (phi(c) - phi(-c)) tau^2 / 2`.
   Lean: `Formal.Physics.ThrustIntercept.tilt_reach_width_le`. (Strict inequality for finite `omega` is observed
   in the Python tests but is **not** proved.)
4. **Altitude-hold instance.** `T cos theta = g`, `cos theta > 0` gives `T sin theta = g tan theta`; for
   `0 < g <= a_max` and `|theta| <= arccos(g/a_max)` the required thrust is `<= a_max`; `g tan` is monotone
   on `[-c, c]` for `g >= 0`, `c < pi/2`. Hence Results 1-3 apply with `phi = g tan`.
   Lean: `Formal.Physics.ThrustIntercept.altitude_hold_lateral`,
   `Formal.Physics.ThrustIntercept.altitude_hold_thrust_le`,
   `Formal.Physics.ThrustIntercept.gtan_monotoneOn`.

Elementary lemmas (kept; relabelled):

5. Thrust-circle and tilt-cone ceilings on `a_xy` and the strict trade-off with climb acceleration.
   `Formal.Physics.ThrustIntercept.thrust_tilt_pareto`.
6. Algebraic identity `(1/2) a_e ((tau + s)^2 - tau^2) = a_e tau s + (1/2) a_e s^2 > 0` for `s = 2 theta/omega`
   taken as given. `Formal.Physics.ThrustIntercept.slew_miss_penalty`. (The minimum slew time is *not*
   proved there; Result 1 is the substantive statement about rate limits.)
7. Level-flight thrust-to-weight bounds `sqrt(1 + (a_xy/g)^2)` and `sec theta`.
   `Formal.Physics.ThrustIntercept.hover_sprint_twr`.
8. Algebra of an *assumed* suction model `s(z) = c_s/(1 + (z/R)^2)`: positivity of `g (1 - (1 + s) r_idle)` iff
   `c_s/((1 - r_idle)/r_idle) - 1 < (z/R)^2`. The model is a hypothesis with no literature source (the former
   attribution to "Cheeseman-Bennett" was removed). `Formal.Physics.ThrustIntercept.ceiling_suction_wall`.
9. `V_z cos theta + V_x sin theta > 0 <-> V_z + V_x tan theta > 0` for `0 <= theta < pi/2`.
   `Formal.Physics.ThrustIntercept.tilted_inflow_cone`.

## Proofs

*Result 1.* From `|theta(s) - theta(0)| <= omega s` and `|theta| <= c`: `max(theta0 - omega s, -c) <= theta(s) <=
min(theta0 + omega s, c)`. `min`/`max` of an `omega`-Lipschitz function and a constant are `omega`-Lipschitz
(`|min a b - min c d| <= max |a - c| |b - d|`); `tiltHi` is nondecreasing and `tiltLo` nonincreasing, so with `phi`
monotone on `[-c, c]` the compositions are monotone, hence interval-integrable. Monotonicity of `phi` gives
`phi(tiltLo) <= phi(theta) <= phi(tiltHi)` pointwise on `[0, tau]`, and `pos` is monotone in the control
(`pos_mono`: integrate the pointwise inequality twice).

*Result 2.* If `Xlo <= X <= Xhi` then `|y - X| <= max(|y - Xhi|, |y - Xlo|)`; attained at an end. Also
`Xhi - Xlo <= |y - Xhi| + |y - Xlo| <= 2 max(...)`; at the midpoint both terms equal `(Xhi - Xlo)/2`.

*Result 3.* `phi(tiltHi) <= phi(c)`, `phi(tiltLo) >= phi(-c)`; compare with constant controls via `pos_mono`
and `pos_const` (`pos` of a constant `u` is `x0 + tau v0 + (tau^2/2) u`).

*Result 4.* `tan = sin/cos`. `cos` is antitone on `[0, pi]` and `cos(arccos q) = q`, so `cos theta >= g/a_max`.
`tan` is strictly monotone on `(-pi/2, pi/2)`.

## Novelty and prior work

Status: **known / elementary**.

- The planar thrust-vectored model (thrust along the body axis tilted by `theta`, lateral acceleration
  `T sin theta`, altitude hold `T cos theta = g`) is the standard underactuated quadrotor model; see
  Mahony, Kumar and Corke, "Multirotor Aerial Vehicles: Modeling, Estimation, and Control of Quadrotor"
  (IEEE Robotics & Automation Magazine, 2012). I have not verified a section number.
- Results 1-3 combine the pointwise extremality of the fastest-rise/fall history for a monotone map
  (an elementary order argument) with the reach-ball logic of the companion entry
  [delayed-intercept-miss-barriers](../delayed-intercept-miss-barriers/PROOF.md), which in turn rests on the
  classical attainable-set arguments of linear pursuit games (Hajek, *Pursuit Games*, 1975; Isaacs,
  *Differential Games*, 1965). I make no novelty or priority claim.
- Elementary lemmas 5-9 are textbook trigonometry/algebra; the suction law of Lemma 8 is an unsourced hypothesis.

Search record (2026-12-06; the search may be incomplete): arXiv API and web queries for rate-limited tilt
reachable sets of quadrotors, attitude-rate-limited reach in pursuit-evasion miss distance, and Lean/Mathlib
pursuit-evasion formalizations returned nothing on this exact statement. No claim about any specific vehicle
is made.

## Verification

- Lean: `formal/Formal/Physics/ThrustIntercept.lean` (imports `Formal.Physics.DelayIntercept`).
- Python (`solved/thrust_intercept.py`, `tests/test_thrust_intercept.py`): for `phi = id` the closed forms
  `Xhi`, `Xlo` (exact Fractions, derived by direct integration of `min(theta0 + omega s, c)`) are compared with
  brute-force enumeration of all piecewise-linear tilt histories with slopes in `{-omega, 0, +omega}` on a 6-cell
  grid (exact Simpson on each linear piece), plus seeded random admissible histories; a float `g tan` check is a
  non-certificate sanity test. Edge cases: `omega = 0`, `tau = 0`, large `omega`, invalid parameters.

## Scope and limitations

- Only the lateral coordinate; vertical dynamics enter only through the altitude-hold relation.
- The closed form of `Xhi` for `phi = id` is checked numerically (oracle above), not formalized.
- Strictness of Result 3 for finite `omega` is not proved.
- No interception or engineering performance claim.
