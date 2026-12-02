# Actuator-Disc Rotor Inflow, Stokes Relaxation, Suction Funneling, and Bluff-Body Deflection

## 1. Statement of the Problem

A low-inertia Stokes particle with relaxation time $\tau_s > 0$ moving in the axisymmetric velocity field of an actuator disc of radius $R > 0$ and hover induced velocity $v_h > 0$ experiences starkly asymmetric capture geometry between the contracting jet slipstream ($z < 0$) and the potential suction hemisphere ($z > 0$). We establish five exact fluid-mechanics theorems:

1. **Rankine–Froude Actuator-Disc Momentum & Climb Inflow Laws:** For disc area $A > 0$, air density $\rho > 0$, thrust $T > 0$, and hover induced velocity $v_h = \sqrt{T / (2 \rho A)}$, momentum balance obeys $2\rho A v_h^2 = T$, far-wake jet speed is $v_\infty = 2 v_h$ with area contraction $A_\infty = A / 2$, and axial-climb induced velocity $v_i(V_c) = \frac{1}{2}(\sqrt{V_c^2 + 4 v_h^2} - V_c)$ satisfies $v_i(v_i + V_c) = v_h^2$, $0 < v_i < v_h < v_i + V_c$ for all $V_c > 0$.
2. **Stokes Particle Exponential Relaxation & Inertial Lag Ceiling:** Solving $\dot{v} = \tau_s^{-1}(u - v)$ yields $v(t) = u + e^{-t/\tau_s}(v_0 - u)$ with exact contraction $\|v(t) - u\| = e^{-t/\tau_s}\|v_0 - u\| \le \|v_0 - u\|$ and integrated inertial slip $\|\Delta x(t)\| = \tau_s(1 - e^{-t/\tau_s})\|v_0 - u\| \le \tau_s\|v_0 - u\|$.
3. **Downwash Jet-Side Deflection Obstruction ($z < 0$):** On the jet side with slipstream speed $v_{\mathrm{jet}} > 0$, any approach speed $V_a \le v_{\mathrm{jet}}$ yields nonpositive relative closing velocity $V_a - v_{\mathrm{jet}} \le 0$. Under outward radial velocity $u_r > 0$ over interaction time $T > 0$, a Stokes particle starting radially from rest suffers strictly positive deflection $\Delta r = u_r(T - \tau_s(1 - e^{-T/\tau_s})) \in (0, u_r T)$.
4. **Upper-Hemisphere Suction Funnel Capture Magnification ($z > 0$):** By incompressible streamtube conservation $\pi R^2(V_c + v_i(V_c)) = \pi r_{\mathrm{cap}}^2 V_c$, the capture radius
   $$r_{\mathrm{cap}}(V_c, v_h) = R\sqrt{1 + \frac{v_i(V_c)}{V_c}} = R\sqrt{\frac{1 + \sqrt{1 + 4(v_h / V_c)^2}}{2}}$$
   strictly exceeds $R$ for every $V_c > 0, v_h > 0$, and decreases strictly with climb speed ($0 < V_1 < V_2 \implies r_{\mathrm{cap}}(V_2) < r_{\mathrm{cap}}(V_1)$).
5. **Bluff-Body Dipole Stagnation & Off-Center Disc Aim Dominance:** In 3D potential flow past a central spherical bluff body of radius $a > 0$, stream-function conservation $\rho_0^2 = \rho^2(1 - a^3/r^3)$ strictly deflects streamlines outward ($\rho_0 < \rho$) for every $r > a$, while axial stagnation velocity $U(1 - a^3/r^3) < U$ is strictly dominated by off-center rotor inflow $U + v_i$.

## 2. Proofs

Theorem 1 squares $\sqrt{V_c^2 + 4 v_h^2}$ to verify $v_i(v_i + V_c) = v_h^2$ and derives $v_i < v_h < v_i + V_c$ by monotonicity. Theorem 2 uses $e^{-t/\tau_s} \in (0, 1]$ for $t \ge 0$. Theorem 3 uses $1 - x < e^{-x}$ for $x = T/\tau_s > 0$ to prove $\tau_s(1 - e^{-T/\tau_s}) < T$. Theorem 4 simplifies $1 + v_i(V_c)/V_c$ algebraically and applies strict monotonicity of $V \mapsto v_h / V$. Theorem 5 uses $0 < a^3/r^3 < 1$ for $0 < a < r$.

## 3. Literature Context

Actuator-disc Rankine–Froude momentum theory and axial climb inflow are treated in Leishman (2006, *Principles of Helicopter Aerodynamics*, 2nd ed., Cambridge University Press, [https://doi.org/10.1017/CBO9780511813535](https://doi.org/10.1017/CBO9780511813535)).
