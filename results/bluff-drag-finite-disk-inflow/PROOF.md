# Quadratic-drag fall, source-disc axial inflow, and the Stokes–Newton drag crossover

## Setting

Application context (small bodies falling or drawn toward a disc inlet) is motivation only.

Modelling assumptions, taken as hypotheses or definitions in Lean:

- **(M1) Newton drag:** a body of mass $m$ falls under gravity $g$ with drag force $\tfrac12\rho C_d A v^2$, i.e. $v'=g-kv^2$, $k=\rho C_dA/(2m)$, $v(0)=0$; $v_t=\sqrt{2mg/(\rho C_dA)}$.
- **(M2) Source disc:** a point source with unit strength $4\pi$ at radial distance $r$ in the disc plane induces on the axis, at height $z$, the axial velocity $z/(r^2+z^2)^{3/2}$; the annulus $[r,r+dr]$ carries strength density $1/(2\pi)$ and area $2\pi r\,dr$. The profile is normalised to $1$ at the disc centre.
- **(M3) Drag laws on a sphere** of diameter $d$ at speed $v>0$: Stokes $F_S=3\pi\mu dv$, Newton $F_N=\tfrac12\rho C_d(\pi d^2/4)v^2$; $\mathrm{Re}=\rho vd/\mu$.
- $f(R,z)=1-z/\sqrt{R^2+z^2}$ (`diskDecay`), a definition whose role is justified by Result 2.

## Results

1. **Quadratic-drag fall** (Newton; standard Riccati solution). For $m,g,\rho,C_d,A>0$ let $q(t)=e^{-2gt/v_t}$, $v(t)=v_t(1-q)/(1+q)$. Then $v'=g-kv^2$ for all $t$, $v(0)=0$, $|v(t)|<v_t$, $v$ is strictly increasing, $v(t)\to v_t$ ($t\to\infty$), and $v_t$ is the unique positive $w$ with $g-kw^2=0$. `Formal.Physics.BluffDisk.quadratic_drag_fall`. (Standard Riccati solution; see Batchelor, chapter on high-Reynolds-number flow for the quadratic drag law. Uniqueness of the initial-value solution is not formalized, only that this function is a solution.) The closed-form balance and monotonicity in $C_d$: $\tfrac12\rho C_dAv_t^2=mg$ and $v_t$ strictly decreases when $C_d$ increases, `Formal.Physics.BluffDisk.newton_term_velocity`.
2. **Source-disc axial integral** (classical; the on-axis velocity of a uniform source disc). For $z>0$ and any real $R$: $\int_0^R rz/\sqrt{r^2+z^2}^{\,3}\,dr=1-z/\sqrt{R^2+z^2}=f(R,z)$. `Formal.Physics.BluffDisk.source_disc_axis_integral`
3. **Properties of the profile.** For $R>0$, $0\le z_1<z_2$: $0<f(R,z_1)\le1$, $f(R,0)=1$, $f(R,z_2)<f(R,z_1)$ (`Formal.Physics.BluffDisk.finite_disk_decay`). For $R,z>0$: $\dfrac{R^2}{2(R^2+z^2)}<f(R,z)<\dfrac{R^2}{2z^2}$ (`Formal.Physics.BluffDisk.finite_disk_envelope`).
4. **Drag crossover.** Under (M3), for $\mu,d,v,C_d>0$: $F_S<F_N\iff 24/C_d<\mathrm{Re}$, $F_N=F_S\iff\mathrm{Re}=24/C_d$, $F_N<F_S\iff\mathrm{Re}<24/C_d$. `Formal.Physics.BluffDisk.stokes_newton_force_crossover`
5. **Tilted aperture** (elementary). $A_0>0$, $0<\theta_1<\theta_2\le\pi/2$: $0<A_0\cos\theta_1<A_0$ and $A_0\cos\theta_2<A_0\cos\theta_1$. `Formal.Physics.BluffDisk.duct_tilt_aperture`

## Proofs

1. With $q'=-(2g/v_t)q$: $v'=v_t\cdot\frac{-q'(1+q)-(1-q)q'}{(1+q)^2}=\frac{4gq}{(1+q)^2}$, and $g-kv^2=g\big(1-\frac{(1-q)^2}{(1+q)^2}\big)=\frac{4gq}{(1+q)^2}$ using $kv_t^2=g$. $|1-q|<1+q$ gives $|v|<v_t$; then $v'=k(v_t^2-v^2)>0$ gives strict monotonicity; $q\to0$ gives the limit. If $g=kw^2$ then $w^2=v_t^2$ and $w>0$ gives $w=v_t$.
2. $F(r)=-z/\sqrt{r^2+z^2}$ has $F'(r)=rz/\sqrt{r^2+z^2}^{\,3}$; the integrand is continuous; apply the fundamental theorem of calculus: $F(R)-F(0)=-z/\sqrt{R^2+z^2}+1$.
3. Monotonicity: $z\mapsto z^2/(R^2+z^2)$ is strictly increasing. Envelope: $f=R^2/(s(s+z))$ with $s=\sqrt{R^2+z^2}$, and $2z^2<s(s+z)<2(R^2+z^2)$.
4. $F_N-F_S=\frac{\pi dv\mu C_d}{8}\big(\mathrm{Re}-24/C_d\big)$ with positive prefactor.
5. Cosine is strictly decreasing on $[0,\pi]$ and positive on $[0,\pi/2)$.

## Novelty and prior work

Classification: **known**. Result 1 is the classical quadratic-drag (tanh) fall; Result 2 is the standard axial velocity of a source/sink disc (Batchelor, *An Introduction to Fluid Dynamics*, chapter on irrotational flow, source flows; Castles & de Leeuw for the corresponding rotor-disc forms); Result 4 and the value $24$ follow from the Stokes drag law (Batchelor, chapter on flow at small Reynolds number). The contribution is a machine-checked derivation (integral and ODE solution replace the earlier defined profile). No novelty claim is made.

## Verification

Lean module `formal/Formal/Physics/BluffDisk.lean`. `tests/test_bluff_disk.py` checks, independently of the closed forms:
- the profile against mpmath quadrature of the source kernel;
- the fall solution against mpmath Taylor ODE integration;
- Stokes/Newton forces as exact Fractions (with a rational stand-in for $\pi$, which does not affect the sign);
- envelope slack near the disc and tightness far away;
- boundary and invalid inputs.

Numerical comparisons are sanity checks, not certificates.

## Scope and limitations

- No claim about real drag coefficients, Reynolds-dependent $C_d$, added mass, or the validity of the source-disc model for an actual inlet (including suction through ducts).
- The fall result covers the solution, not general ODE uniqueness. Boundary-layer, compressibility and unsteady drag are excluded.
- The source-disc normalisation is a model input (M2).
- Result 3 is a strict two-sided bound; no optimality of the constants is claimed. Remark (checked in Python only, not formalized, elementary): since $f=R^2/(s(s+z))$ with $s=\sqrt{R^2+z^2}$, both $f/(R^2/(2z^2))$ and $f/(R^2/(2(R^2+z^2)))$ tend to $1$ as $z\to\infty$, so neither bound can be improved by a constant factor asymptotically.
