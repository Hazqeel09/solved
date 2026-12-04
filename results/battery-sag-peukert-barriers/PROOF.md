# Battery Voltage Sag, Maximum Power Transfer, and Peukert Capacity Barriers

## Problem and Prior Work

High-rate electrochemical discharge combines internal-resistance voltage sag with rate-dependent effective capacity loss characterized by Peukert's empirical power law (Doerffel & Sharkh 2006, [doi:10.1016/j.jpowsour.2005.04.030](https://doi.org/10.1016/j.jpowsour.2005.04.030)).

## Main Theorems

1. **Maximum Power Transfer**: For open-circuit voltage $V_{\mathrm{oc}} > 0$ and internal resistance $R_{\mathrm{int}} > 0$, load power satisfies the exact identity $P(I) = I(V_{\mathrm{oc}} - I R_{\mathrm{int}}) = \frac{V_{\mathrm{oc}}^2}{4 R_{\mathrm{int}}} - R_{\mathrm{int}}(I - \frac{V_{\mathrm{oc}}}{2 R_{\mathrm{int}}})^2 \le P_{\max}$, uniquely attained at $I^* = V_{\mathrm{oc}}/(2 R_{\mathrm{int}})$.
2. **Electrical Efficiency Law**: Efficiency $\eta(I) = 1 - I R_{\mathrm{int}} / V_{\mathrm{oc}}$ strictly decreases in $I$, equals exactly $1/2$ at maximum power $I^*$, and lies in $(0, 1)$ on $(0, V_{\mathrm{oc}}/R_{\mathrm{int}})$.
3. **Quadratic Thrust Collapse**: Under fractional voltage sag $s \in (0, 1)$, quadratic thrust $T_0 (1 - s)^2$ suffers fractional loss $1 - (1 - s)^2 = s(2 - s) > s$.
4. **Peukert Capacity Decay**: For $k > 1$ and $I_0 < I_1 < I_2$, effective capacity $C_0 (I_0/I)^{k-1}$ equals $C_0$ at $I_0$ and strictly decays with higher discharge current.
5. **Hover-vs-Sprint Mission Energy**: Over total time $T$ with $P_h < P_s$, energy $P_h(T - t_s) + P_s t_s = P_h T + (P_s - P_h) t_s$ lies in $[P_h T, P_s T]$ and strictly increases in sprint time $t_s$.

## Verification

Formalized in [BatterySag.lean](../../formal/Formal/Physics/BatterySag.lean) and tested in [battery_sag.py](../../solved/battery_sag.py) and [test_battery_sag.py](../../tests/test_battery_sag.py).
