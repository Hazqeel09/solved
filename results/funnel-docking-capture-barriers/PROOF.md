# Conical Funnel Docking Capture, Self-Jamming Friction, Restitution, and Magnetic Basin Barriers

## Problem Statement

Establish five exact contact-mechanics and rigid-body capture-geometry theorems for passive conical funnel docking:

1. **Static Friction Self-Jamming Obstruction.** On a funnel wall of half-angle $\beta \in (0, \pi/2)$ from vertical with Coulomb friction $\mu > 0$, downward tangential acceleration $g(\cos\beta - \mu\sin\beta)$ is strictly positive if and only if $\tan\beta < 1/\mu$; whenever $\tan\beta \ge 1/\mu$, static friction permanently jams the body on the wall.
2. **Drop-Height & Lateral-Velocity Aperture Capture.** Dropping from height $h_d \ge 0$ with downward speed $v_z \ge 0$ and outward radial speed $v_r \ge 0$ gives exact free-fall time $t_{\mathrm{fall}} = (-v_z + \sqrt{v_z^2 + 2 g h_d})/g \ge 0$ solving $\frac{1}{2} g t_{\mathrm{fall}}^2 + v_z t_{\mathrm{fall}} = h_d$, with monotone radial landing offset $e_r + v_r t_{\mathrm{fall}}$.
3. **Inelastic Bounce-Out Energy Ceiling.** Under normal restitution $e \in [0, 1)$, rebound height $e^2(h_d + v_0^2/(2 g))$ remains strictly below funnel depth $H_f$ if and only if $e^2(2 g h_d + v_0^2) < 2 g H_f$, with strict energy dissipation whenever $h_d + v_0^2/(2 g) > 0$.
4. **Magnetic Pull-In vs. Friction Centering Basin.** Under inverse-square magnetic centering force $F_m(r) = C_m / (r^2 + d_0^2)$ against Coulomb friction $F_{\mathrm{fric}} = \mu m g > 0$, net centering pull-in $F_m(r) > F_{\mathrm{fric}}$ holds if and only if $r^2 < C_m / F_{\mathrm{fric}} - d_0^2$.
5. **Minimum Funnel Depth vs. Hover Error Trade-Off.** Combining anti-jamming $\tan\beta < 1/\mu$ with conical depth $H_f = R_{\mathrm{eff}}/\tan\beta$ ($R_{\mathrm{eff}} = R_f - r_b > 0$) forces strict minimum funnel height $H_f > \mu R_{\mathrm{eff}}$.

## Literature Context

- D. E. Whitney (1982), *Quasi-Static Assembly of Compliantly Supported Rigid Parts*, ASME J. Dynamic Systems, Measurement, and Control 104(1):65–77, <https://doi.org/10.1115/1.3149634>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [FunnelDocking.lean](../../formal/Formal/Geometry/FunnelDocking.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Exact rational and floating-point oracle: [funnel_docking.py](../../solved/funnel_docking.py); tests: [test_funnel_docking.py](../../tests/test_funnel_docking.py).
