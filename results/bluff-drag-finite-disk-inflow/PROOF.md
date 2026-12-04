# Bluff-Body Quadratic Drag, Finite-Disk Inflow Decay, and Aperture Barriers

## Problem and Prior Work

Classical fluid mechanics distinguishes viscous Stokes drag from quadratic Newtonian bluff-body drag at moderate-to-high Reynolds numbers and yields an exact closed-form potential axial inflow profile above a circular sink disk of finite radius $R$ (Batchelor 2000, [doi:10.1017/CBO9780511800955](https://doi.org/10.1017/CBO9780511800955)).

## Main Theorems

1. **Newtonian Quadratic-Drag Terminal Velocity**: For $m, g, \rho, C_d, A > 0$, $v_t = \sqrt{2mg / (\rho C_d A)} > 0$ satisfies $\frac{1}{2}\rho C_d A v_t^2 = mg$ and strictly decreases as $C_d$ increases.
2. **Exact Finite-Disk Axial Inflow Decay**: For disk radius $R > 0$ and heights $0 \le z_1 < z_2$, $f(R, z) = 1 - z / \sqrt{R^2 + z^2}$ satisfies $0 < f(R, z_1) \le 1$, $f(R, 0) = 1$, and strict monotonic decay $f(R, z_2) < f(R, z_1)$.
3. **Two-Sided Algebraic Envelope**: For every $R, z > 0$, rationalizing $f(R, z) = R^2 / (s(s + z))$ ($s = \sqrt{R^2 + z^2}$) yields the strict algebraic sandwich
   $$\frac{R^2}{2(R^2 + z^2)} < 1 - \frac{z}{\sqrt{R^2 + z^2}} < \frac{R^2}{2 z^2}.$$
4. **Stokes-vs-Newtonian Reynolds Crossover**: For $\mathrm{Re}, C_d > 0$, $C_d > 24 / \mathrm{Re} \iff \mathrm{Re} > 24 / C_d$, with exact crossover $\mathrm{Re}_c = 24 / C_d$.
5. **Tilted Duct Projected Aperture**: For $A_0 > 0$ and $0 < \theta_1 < \theta_2 \le \pi/2$, $0 < A_0 \cos \theta_2 < A_0 \cos \theta_1 < A_0$.

## Verification

Formalized in [BluffDisk.lean](../../formal/Formal/Physics/BluffDisk.lean) and tested in [bluff_disk.py](../../solved/bluff_disk.py) and [test_bluff_disk.py](../../tests/test_bluff_disk.py).
