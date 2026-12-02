# Delayed-Intercept Miss-Distance Floors, Actuator Lag, ZEM Feasibility, and Ballistic-Coast Trade-Offs

## 1. Statement of the Problem

Pursuit-evasion interception with sense-compute-actuate latency $\tau > 0$ and first-order actuator lag $\tau_a > 0$ is constrained by five sharp differential-game and control-theoretic barriers:

1. **Irreducible Latency-Squared Evasive Miss Floor:** In any real inner product space, a pursuer whose terminal position $p_P$ is committed prior to a blind window $\tau$ faces opposite evasive jinks $p_{\mathrm{nom}} \pm \frac{1}{2} a_e \tau^2 e$ ($\|e\| = 1$), forcing
   $$\max_{s \in \{+1, -1\}} \Bigl\|p_P - \bigl(p_{\mathrm{nom}} + s\tfrac{1}{2} a_e \tau^2 e\bigr)\Bigr\| \ge \frac{1}{2} a_e \tau^2,$$
   with exact minimax attainment at $p_P = p_{\mathrm{nom}}$.
2. **First-Order Actuator-Lag Displacement Deficit:** Under first-order actuator lag $\tau_a > 0$, a step acceleration command $a_p > 0$ produces displacement $x(t) = a_p\bigl(\frac{t^2}{2} - \tau_a t + \tau_a^2(1 - e^{-t/\tau_a})\bigr)$, incurring exact lag deficit
   $$\frac{1}{2} a_p t^2 - x(t) = a_p \tau_a \bigl(t - \tau_a(1 - e^{-t/\tau_a})\bigr) \in (0, a_p \tau_a t) \qquad (\forall t > 0).$$
3. **Guaranteed ZEM Capture Feasibility & Hard Latency Ceiling:** Given capture radius $R_{\mathrm{cap}}$, noise margin $m_{\mathrm{noise}} < R_{\mathrm{cap}}$, evader acceleration $a_e > 0$, and effective blind latency $\tau_{\mathrm{eff}} \ge 0$, guaranteed worst-case capture $\frac{1}{2} a_e \tau_{\mathrm{eff}}^2 + m_{\mathrm{noise}} \le R_{\mathrm{cap}}$ holds if and only if
   $$\tau_{\mathrm{eff}} \le \sqrt{\frac{2(R_{\mathrm{cap}} - m_{\mathrm{noise}})}{a_e}}.$$
4. **Isaacs Acceleration-Ratio Wall:** From initial separation $d_0 > 0$ and zero relative velocity, $a_p \le a_e$ permits indefinite evasion ($d_0 + \frac{1}{2}(a_e - a_p) T^2 \ge d_0 > 0$ for all $T$), whereas $a_p > a_e$ closes the separation in exact time $T^* = \sqrt{2 d_0 / (a_p - a_e)}$.
5. **Terminal Ballistic-Coast Range Threshold:** Zeroing pursuer thrust at range $d_0 > 0$ (closing speed $V_c > 0$, coast time $t_c = d_0 / V_c$) eliminates active wake deflection $w_{\mathrm{act}} > 0$ at the cost of evasive jink $\frac{1}{2} a_e (d_0 / V_c)^2$, strictly reducing worst-case miss if and only if $d_0 < V_c \sqrt{2 w_{\mathrm{act}} / a_e}$.

## 2. Proofs

Theorem 1 applies the triangle inequality to $p_+ - p_- = (a_e \tau^2) e$. Theorem 2 uses $1 - x < e^{-x} < 1$ at $x = t/\tau_a > 0$. Theorems 3, 4, and 5 isolate $\tau_{\mathrm{eff}}$, $T^*$, and $d_0$ by monotonic positivity of squaring on $[0, \infty)$.

## 3. Literature Context

Pursuit-evasion differential games and realistic guidance-delay miss-distance analysis follow Isaacs (1965, *Differential Games*, Wiley; review [doi:10.2307/3613661](https://doi.org/10.2307/3613661)) and Shinar (1981, *Advances in Control and Dynamic Systems* 17:63–124, [doi:10.1016/B978-0-12-012717-7.50009-7](https://doi.org/10.1016/B978-0-12-012717-7.50009-7)).
