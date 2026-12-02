# Dynamic Geofence Standoff Radius, Discrete-Time CBF Forward Invariance, and Safety QP Filter

## 1. Statement of the Problem

Safety-critical autonomous agents operating near moving exclusion zones with sensing delay, localization uncertainty, degraded braking, and discrete-time control periods obey five exact geometric and control-barrier laws:

1. **Sharp Minimum Inflated Standoff Radius & Degradation Monotonicity:** For agent speed $v_p \ge 0$, obstacle speed $v_h \ge 0$, nominal braking $a_b > 0$, braking degradation $\gamma \in (0, 1]$, sensing delay $\tau_h \ge 0$, and localization error $\varepsilon_h \ge 0$, the sharp minimum standoff radius is
   $$R_{\mathrm{safe}} = \frac{v_p^2}{2 \gamma a_b} + v_p \tau_h + v_h\Bigl(\tau_h + \frac{v_p}{\gamma a_b}\Bigr) + \varepsilon_h.$$
   Any initial separation $d \ge R_{\mathrm{safe}}$ guarantees nonnegative post-braking clearance against every adversarial obstacle motion $\le v_h(\tau_h + v_p/(\gamma a_b)) + \varepsilon_h$, while any $d < R_{\mathrm{safe}}$ admits a collision witness; moreover, $R_{\mathrm{safe}}$ increases strictly as $\gamma$ drops whenever $v_p > 0$.
2. **Discrete-Time Zeroing CBF Forward Invariance & Sharp $\alpha \le 1$ Ceiling:** If $\alpha \in [0, 1]$, $h(0) \ge 0$, and $h(k + 1) - h(k) \ge -\alpha h(k)$ for all $k$, then $h(k) \ge (1 - \alpha)^k h(0) \ge 0$ for every $k \in \mathbb{N}$. Conversely, for any $\alpha > 1$ and $h(0) > 0$, attaining equality violates safety in a single step ($h(1) < 0$).
3. **Inter-Sample Continuous Safety Margin:** If $h : \mathbb{R} \to \mathbb{R}$ is $M$-Lipschitz on $[t_0, t_0 + \Delta t]$ and both sample endpoints obey $h(t_0), h(t_0 + \Delta t) \ge M \Delta t / 2$, then $h(t) \ge 0$ at every inter-sample instant $t \in [t_0, t_0 + \Delta t]$.
4. **Closed-Form CBF-QP Minimum-Norm Safety Filter:** In any real inner product space, minimizing $\|u - u_{\mathrm{nom}}\|^2$ subject to $\langle a, u\rangle + b \ge 0$ ($a \ne 0$) has unique global minimizer $u^* = u_{\mathrm{nom}}$ if $g = \langle a, u_{\mathrm{nom}}\rangle + b \ge 0$ and $u^* = u_{\mathrm{nom}} - \frac{g}{\|a\|^2} a$ if $g < 0$, satisfying the exact Pythagorean optimality inequality $\|u^* - u_{\mathrm{nom}}\|^2 + \|u - u^*\|^2 \le \|u - u_{\mathrm{nom}}\|^2$ for every feasible $u$.
5. **Minkowski Localization-Error Hull Inflation:** Whenever $\|\hat{c} - c\| \le \varepsilon_h$, enforcing $\|p - \hat{c}\| \ge r_{\mathrm{obs}} + r_{\mathrm{agent}} + \varepsilon_h$ guarantees true physical clearance $\|p - c\| \ge r_{\mathrm{obs}} + r_{\mathrm{agent}}$.

## 2. Proofs

Theorem 1 sums agent reaction+braking distance and adversarial obstacle advance and applies monotonicity in $\gamma$. Theorem 2 inducts on $(1 - \alpha)^k \ge 0$ for $\alpha \le 1$ and evaluates $k = 1$ for $\alpha > 1$. Theorem 3 splits $[t_0, t_0 + \Delta t]$ at its midpoint where the distance to the nearer endpoint is at most $\Delta t / 2$. Theorem 4 checks boundary feasibility $\langle a, u^*\rangle + b = 0$ and expands $\|u - u_{\mathrm{nom}}\|^2 = \|u - u^*\|^2 + 2\langle u - u^*, u^* - u_{\mathrm{nom}}\rangle + \|u^* - u_{\mathrm{nom}}\|^2$ with nonnegative cross term. Theorem 5 applies the reverse triangle inequality.

## 3. Literature Context

Control Barrier Function quadratic programs (CBF-QP) for safety-critical systems were established by Ames, Xu, Grizzle, and Tabuada (2017, *IEEE Trans. Autom. Control* 62(8):3861–3876, [doi:10.1109/TAC.2016.2638961](https://doi.org/10.1109/TAC.2016.2638961)).
