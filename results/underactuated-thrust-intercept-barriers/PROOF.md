# Underactuated Thrust-Vectoring Pareto Envelopes, Attitude Lag, and Ceiling-Suction Walls

## Problem Statement

Establish five exact nonlinear flight-mechanics and underactuated control theorems for a thrust-vectoring body with thrust limit $a_{\max} > g$, tilt limit $\theta_{\max} < \pi/2$, angular rate limit $\omega_{\max} > 0$, and Cheeseman–Bennett image-sink ceiling suction:

1. **Coupled Thrust–Tilt Acceleration Pareto Envelope.** For $a_z = a_T \cos\theta - g \ge 0$ and $a_{xy} = a_T \sin\theta$ ($0 \le a_T \le a_{\max}, 0 \le \theta \le \theta_{\max} < \pi/2$), $a_z \le a_{\max} - g$, $a_{xy} \le \min\bigl(\sqrt{a_{\max}^2 - (g + a_z)^2},\, (g + a_z)\tan\theta_{\max}\bigr)$, and the thrust-circle envelope is strictly decreasing in $a_z$.
2. **Minimum-Time Attitude Reorientation & Blind-Lag Miss Penalty.** Reversing tilt from $+\theta$ to $-\theta$ at rate limit $\omega_{\max}$ takes $\tau_{\mathrm{slew}} = 2\theta/\omega_{\max}$, inflating evasive miss distance by $\Delta d_{\mathrm{slew}} = \frac{1}{2} a_e((\tau + \tau_{\mathrm{slew}})^2 - \tau^2) = a_e \tau \tau_{\mathrm{slew}} + \frac{1}{2} a_e \tau_{\mathrm{slew}}^2 > 0$.
3. **Hover-to-Sprint Thrust-to-Weight Margin Wall.** Sustaining level flight ($a_T \cos\theta \ge g$) with lateral acceleration $a_{xy} = a_T \sin\theta$ mandates $a_{\max}/g \ge \sqrt{1 + (a_{xy}/g)^2}$ and $a_{\max}/g \ge 1/\cos\theta$.
4. **Ceiling-Suction Stick-Escape Boundary.** With suction ratio $s(z_c) = c_s / (1 + (z_c/R)^2)$ and idle thrust-to-weight ratio $r_{\mathrm{idle}} \in (0, 1)$, downward escape acceleration $g(1 - (1 + s(z_c))r_{\mathrm{idle}})$ stays strictly positive if and only if $(z_c/R)^2 > c_s / ((1 - r_{\mathrm{idle}})/r_{\mathrm{idle}}) - 1$, whereas active climb $r_T > 1/(1 + s(z_c))$ causes runaway upward attraction.
5. **Maximum Tilted-Inflow Lateral-Sweep Suction Cone.** For $\theta \in [0, \pi/2)$, normal axial inflow $V_\perp = V_z \cos\theta + V_x \sin\theta > 0$ holds if and only if $V_z + V_x \tan\theta > 0$.

## Literature Context

- R. Mahony, V. Kumar, and P. Corke (2012), *Multirotor Aerial Vehicles: Modeling, Estimation, and Control of Quadrotor*, IEEE Robotics & Automation Magazine 19(3):20–32, <https://doi.org/10.1109/MRA.2012.2206474>.
- J. G. Leishman (2006), *Principles of Helicopter Aerodynamics* (2nd ed.), Cambridge University Press, <https://doi.org/10.1017/CBO9780511813535>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [ThrustIntercept.lean](../../formal/Formal/Physics/ThrustIntercept.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Exact rational and floating-point oracle: [thrust_intercept.py](../../solved/thrust_intercept.py); tests: [test_thrust_intercept.py](../../tests/test_thrust_intercept.py).
