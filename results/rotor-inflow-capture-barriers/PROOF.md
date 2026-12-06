# Actuator-disc inflow, streamtube capture, Stokes particle response and vortex-cylinder axis flow

## Setting

All flows are steady, incompressible, one-dimensional (disc) or axisymmetric (vortex cylinder). The application (small particles near a rotor) is motivation only; nothing below is a performance claim.

Modelling assumptions, taken as hypotheses in Lean:

- **(M1) Actuator disc** (Rankine 1865, Froude 1889; Glauert, *The Elements of Aerofoil and Airscrew Theory*, chapter on the momentum theory of the airscrew; Johnson, *Rotorcraft Aeromechanics*, chapter on rotor momentum theory in hover and climb; Leishman, *Principles of Helicopter Aerodynamics*, Ch. 2): uniformly loaded disc of area $A$, density $\rho$, climb speed $V_c \ge 0$, induced velocity $v_i>0$ at the disc, far-wake velocity increment $w>0$ through area $A_w$, with mass, momentum and energy conservation:
  - mass $\rho A (V_c+v_i)=\rho A_w (V_c+w)$;
  - momentum $T=\dot m\, w$, $\dot m=\rho A (V_c+v_i)$;
  - energy $T (V_c+v_i)=\tfrac12 \dot m\,((V_c+w)^2-V_c^2)$.
- **(M2) Streamtube:** the tube feeding the disc has radius $r_c$ far upstream (speed $V_c>0$ relative to the disc) and $R$ at the disc, $A=\pi R^2$: $r_c^2 V_c=R^2 (V_c+v_i)$.
- **(M3) Stokes drag:** particle velocity $v$ obeys $v'=(g(t)-v)/\tau$, $\tau>0$ (ambient velocity $g$), $x'=v$.
- **(M4) Vortex cylinder:** the wake is a semi-infinite cylinder of radius $R$, strength $\gamma$ per unit length, $\zeta\in(0,\infty)$ downstream; a ring of circulation $\gamma\,d\zeta$ induces on the axis the Biot–Savart velocity $\frac{\gamma\,d\zeta}{2}\,R^2/(R^2+s^2)^{3/2}$ ($s$ = axial distance). The ring formula itself is not derived here.
- **(M5) Sphere potential flow (Batchelor, *An Introduction to Fluid Dynamics*, chapter on irrotational flow):** Stokes stream function $\psi=\tfrac12 U\rho^2(1-a^3/r^3)$, constant on streamlines.

$\mathrm{vh}=\sqrt{T/(2\rho A)}$, $\mathrm{climbInducedVel}(V_c,v_h)=(\sqrt{V_c^2+4v_h^2}-V_c)/2$.

## Results

1. **Actuator-disc derivation** (Rankine–Froude; Glauert; Johnson; Leishman Ch. 2). Under (M1) with $\rho,A>0$, $V_c\ge0$: $w=2v_i$; $v_i(v_i+V_c)=T/(2\rho A)$; $v_i=\mathrm{climbInducedVel}(V_c,v_h)$; $A_w(V_c+2v_i)=A(V_c+v_i)$; if $V_c=0$ then $A_w=A/2$ and $w=2v_h$. `Formal.Physics.RotorInflow.actuator_disc_derivation`
2. **Solvability.** For $\rho,A,T>0$, $V_c\ge 0$ the values $v_i=\mathrm{climbInducedVel}$, $w=2v_i$, $A_w=A(V_c+v_i)/(V_c+2v_i)$ satisfy $v_i>0$, $A_w>0$ and all three equations of (M1). With 1 this says the system has exactly this solution. `Formal.Physics.RotorInflow.actuator_disc_exists`
3. **Root characterization.** A positive root of $v_i(v_i+V_c)=v_h^2$ ($V_c\ge0$) equals climbInducedVel. `Formal.Physics.RotorInflow.climb_root_eq`
4. **Capture radius** (textbook streamtube argument). Under (M2) and $v_i(v_i+V_c)=v_h^2$, $V_c>0$: $r_c>R$ and $r_c^2/R^2=(1+\sqrt{1+4(v_h/V_c)^2})/2$. `Formal.Physics.RotorInflow.capture_radius_from_streamtube`. Composed with 1 (hypotheses (M1), (M2), $A=\pi R^2$): `Formal.Physics.RotorInflow.capture_radius_from_actuator_disc`.
5. **Closed-form properties** (elementary): for $V_c>0$, $0<v_i<v_h<v_i+V_c$ and $v_i(v_i+V_c)=v_h^2$ (`Formal.Physics.RotorInflow.actuator_disc_momentum`); the expression $R\sqrt{1+v_i(V)/V}$ exceeds $R$, has squared ratio $(1+\sqrt{1+4(v_h/V)^2})/2$, and is strictly decreasing in $V$ (`Formal.Physics.RotorInflow.upward_suction_magnify`).
6. **Stokes ODE** (standard linear ODE theory). Under (M3): (all statements assume the ODE holds at every real $t$, i.e. solutions defined on all of $\mathbb R$; solutions on $[0,\infty)$ only are not covered)
   - uniqueness: two differentiable solutions with equal initial value coincide (`Formal.Physics.RotorInflow.stokes_ode_unique`);
   - constant flow $u$: $v(t)=u+e^{-t/\tau}(v_0-u)$ is a solution (`Formal.Physics.RotorInflow.stokes_const_flow_solution`);
   - hence any solution has $\|v(t)-u\|=e^{-t/\tau}\|v(0)-u\|\le\|v(0)-u\|$ for $t\ge0$ (`Formal.Physics.RotorInflow.stokes_relaxation_envelope`);
   - and $x(t)=x(0)+tu+\tau(1-e^{-t/\tau})(v(0)-u)$, so $\|x(t)-x(0)-tu\|=\tau(1-e^{-t/\tau})\|v(0)-u\|\le\tau\|v(0)-u\|$ (`Formal.Physics.RotorInflow.stokes_displacement`). These hold in any real normed space.
7. **Ramp flow** (scalar). If $g(t)=u_0+at$: slip $v-g=-a\tau+e^{-t/\tau}(v(0)-u_0+a\tau)$. If $v(0)=u_0$, $a\ge0$: slip $=-a\tau(1-e^{-t/\tau})$, $|{\rm slip}|\le a\tau$ for $t\ge0$ and slip $\to-a\tau$ ($t\to\infty$). The bound $a\tau$ is the limit; it is not attained at finite $t$ when $a>0$. `Formal.Physics.RotorInflow.stokes_ramp_lag`
8. **Radial deflection.** $g\equiv u_r>0$, $v(0)=0=x(0)$, $T>0$: $x(T)=u_r(T-\tau(1-e^{-T/\tau}))$ and $0<x(T)<u_rT$. `Formal.Physics.RotorInflow.stokes_radial_deflection`
9. **Vortex cylinder axis integral.** For $R>0$, $z\in\mathbb R$ ($z$ downstream of the disc plane): $\int_0^\infty R^2/\sqrt{R^2+(\zeta-z)^2}^{\,3}\,d\zeta=1+z/\sqrt{R^2+z^2}$. `Formal.Physics.RotorInflow.vortex_cylinder_axis_integral`
10. **Half rule.** With $\gamma=2v_i$ (result 1) the axis velocity $W(z)=\tfrac\gamma2(1+z/\sqrt{R^2+z^2})$ equals $\tfrac\gamma2\times$ the integral of 9, $W(0)=v_i$, $W\to2v_i$ as $z\to\infty$, and $W(-h)=v_i\,\mathrm{diskDecay}(R,h)$ for every $h$ (upstream decay $1-h/\sqrt{R^2+h^2}$). `Formal.Physics.RotorInflow.vortex_cylinder_half_rule`
11. **Streamline displacement past a sphere** (elementary). Under (M5), for $0<a<r$, $\rho,U>0$ and $\tfrac12U\rho_0^2=\tfrac12U\rho^2(1-a^3/r^3)$: $\rho_0<\rho$ and $U(1-a^3/r^3)<U$ (the on-axis speed is below free stream). `Formal.Physics.RotorInflow.sphere_streamline_displacement`

## Proofs

1. Let $M=\rho A (V_c+v_i)>0$. Momentum gives $T=Mw$. Substituting into energy: $Mw(V_c+v_i)=\tfrac12 M w (w+2V_c)$. Cancel $Mw>0$: $V_c+v_i=\tfrac12(w+2V_c)$, so $w=2v_i$. Then $T=2\rho A v_i(v_i+V_c)$. Positivity of $v_i$ and $(2v_i+V_c)^2=V_c^2+4v_h^2$ give $2v_i+V_c=\sqrt{V_c^2+4v_h^2}$. Mass with $\rho\ne0$ and $w=2v_i$ gives the area relation; for $V_c=0$: $A_w\cdot 2v_i=A v_i$, and $v_i^2=v_h^2$ with $v_i>0$.
2. Compute $v_i$ from the quadratic and verify each equation by algebra using $T=2\rho A v_h^2$.
3. As in 1.
4. $r_c^2/R^2=(V_c+v_i)/V_c=1+v_i/V_c$; substitute result 3 and $\sqrt{V_c^2+4v_h^2}/V_c=\sqrt{1+4(v_h/V_c)^2}$. $r_c>R$ because $v_i>0$.
5. Direct algebra with $(\sqrt{\cdot})^2$; monotonicity because $v_h/V$ decreases in $V$.
6. For two solutions $v,w$, $d(t)=e^{t/\tau}(v-w)$ has derivative $e^{t/\tau}\tau^{-1}(v-w)+e^{t/\tau}\tau^{-1}\big((g-v)-(g-w)\big)=0$; $d$ is constant ($=0$ at $t=0$), and $e^{t/\tau}\ne0$. The explicit function solves the ODE by the chain rule. For $x$: $y=x-tu-\tau(1-e^{-t/\tau})(v(0)-u)$ has $y'=v-u-e^{-t/\tau}(v(0)-u)=0$. Norm identities by `norm_smul`; $1-e^{-t/\tau}\in[0,1)$ for $t\ge 0$.
7. $p(t)=u_0+at-a\tau+e^{-t/\tau}(v(0)-u_0+a\tau)$ solves the ODE with $p(0)=v(0)$; apply uniqueness. The limit follows from $e^{-t/\tau}\to0$.
8. Result 6 with $E=\mathbb R$, then $0<\tau(1-e^{-T/\tau})<T$ from $e^s>1+s$ ($s=-T/\tau\ne0$).
9. $F(\zeta)=(\zeta-z)/\sqrt{R^2+(\zeta-z)^2}$ has $F'=R^2/\sqrt{R^2+(\zeta-z)^2}^{\,3}\ge0$ (quotient rule), and $F\to1$ at $+\infty$ (squeezed by $1-R^2/(2x^2)\le x/\sqrt{R^2+x^2}\le 1$). Mathlib's improper FTC for nonnegative derivatives gives $1-F(0)=1+z/\sqrt{R^2+z^2}$.
10. Insert $\gamma=2v_i$; $z=0$ gives $\gamma/2$; the limit is result 9's $F\to 1$; $z=-h$ gives $\tfrac\gamma2(1-h/\sqrt{R^2+h^2})$.
11. $\rho_0^2=\rho^2(1-a^3/r^3)<\rho^2$ since $0<a^3/r^3<1$.

## Novelty and prior work

Classification: **known**. Results 1, 4, 5 are textbook momentum theory (Rankine–Froude; Glauert; Johnson, *Rotorcraft Aeromechanics*; Leishman Ch. 2). Result 9 and the on-axis form $\tfrac\gamma2(1\pm z/\sqrt{R^2+z^2})$ are classical vortex-cylinder results (Castles & de Leeuw, NACA, 1953, see sources). Results 6–8 are standard first-order ODE facts for Stokes drag (Maxey & Riley 1983 for the particle equation of motion; Batchelor, chapter on flow at small Reynolds number for Stokes drag). The contribution of this entry is a machine-checked derivation chain from the conservation laws and ODEs to these closed forms, replacing assumed formulas of the earlier draft. No novelty claim is made, so no literature search record is required or provided; the textbook (Leishman) citation is not a verified link.

## Verification

Lean module `formal/Formal/Physics/RotorInflow.lean` (imports `Formal.Physics.BluffDisk`). `tests/test_rotor_inflow.py` checks, independently of the closed forms:
- the induced velocity against bisection on the energy equation, with exact conservation residuals;
- Stokes constant-flow, ramp and radial-deflection formulas against mpmath Taylor ODE integration;
- the vortex-cylinder axis integral against mpmath quadrature on $[0,\infty)$;
- exact Fraction streamline conservation;
- edge cases ($V_c=0$, $V_c\to\infty$, $V_c\to0$, $\tau\to0$) and input validation.

The ODE and quadrature comparisons are numerical sanity checks, not certificates.

## Scope and limitations

- Only the one-dimensional momentum model is treated; no viscous, swirl, ground-effect or finite-blade effects, and no descent states ($V_c<0$, vortex-ring and windmill regimes).
- Particle capture is not modelled: only streamtube radii and Stokes kinematics in prescribed flows are proved. Nonlinear drag and Maxey–Riley history/added-mass terms are out of scope.
- The ring Biot–Savart kernel (M4) and the sphere stream function (M5) are inputs.
- Results 1 and 4 use the capture radius $r_c$ of the streamtube, not a particle-capture criterion.
- The disc profile in 10 holds on the axis only.
