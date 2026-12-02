# Perch-and-Ambush Energy Reduction, Erlang-B Blocking, Alternating Recharge, and Peclet Flux Concentration

## 1. Statement of the Problem

Comparing continuous mobile patrol against perched, energy-limited intermittent interceptors operating near a localized attractor obeys five exact queueing and drift-diffusion laws:

1. **Perch-and-Ambush Duty-Cycle & Power Reduction Ratio:** With active duty fraction $\rho$, flight power $P_{\mathrm{fly}} > 0$, and standby power $P_{\mathrm{idle}} < P_{\mathrm{fly}}$, average power $P_{\mathrm{perch}} = \rho P_{\mathrm{fly}} + (1 - \rho) P_{\mathrm{idle}}$ obeys $P_{\mathrm{perch}} / P_{\mathrm{fly}} = \rho + (1 - \rho)(P_{\mathrm{idle}} / P_{\mathrm{fly}}) < 1$ whenever $\rho < 1$, collapsing to exact ratio $\rho$ when $P_{\mathrm{idle}} = 0$.
2. **Erlang-B 1-Server vs. 2-Server Blocking Dominance:** For offered traffic $a > 0$, the exact Erlang-B blocking probabilities $B_1(a) = a / (1 + a)$ and $B_2(a) = (a^2 / 2) / (1 + a + a^2 / 2)$ satisfy $0 < B_2(a) < B_1(a) < 1$ and the quadratic low-traffic collapse $B_2(a) \le \frac{a}{2} B_1(a)$.
3. **Zero-Downtime Alternating-Agent Recharge Threshold:** An agent with battery capacity $E > 0$, $N > 0$ sorties per pack, target arrival rate $\lambda > 0$, and recharge power $P_{\mathrm{chg}} > 0$ achieves zero recharge blocking ($T_{\mathrm{chg}} = E / P_{\mathrm{chg}} \le N / \lambda$) if and only if $\lambda \le N P_{\mathrm{chg}} / E$, reducing to $\lambda \le P_{\mathrm{chg}} / E_s$ (independent of $E$) when $E = N E_s$.
4. **Steady-State Drift-Diffusion Peclet Flux Concentration Sandwich:** For any Peclet number $\mathrm{Pe} > 0$, the exact steady-state radial drift-to-diffusion flux enhancement $G(\mathrm{Pe}) = \frac{\mathrm{Pe}}{1 - e^{-\mathrm{Pe}}}$ obeys the sharp universal two-sided sandwich
   $$\max(1, \mathrm{Pe}) < \frac{\mathrm{Pe}}{1 - e^{-\mathrm{Pe}}} < 1 + \mathrm{Pe}.$$
5. **Battery Reserve Sortie Capacity Law:** Usable energy $(1 - \eta_{\mathrm{res}}) E$ supports $N$ sorties of power $P_{\mathrm{fly}}$ and duration $T_s$ if and only if $N \le (1 - \eta_{\mathrm{res}}) E / (P_{\mathrm{fly}} T_s)$.

## 2. Proofs

Theorems 1, 2, 3, and 5 follow from exact positive-denominator rational algebra. Theorem 4 derives $1 < G(\mathrm{Pe})$ from $1 - \mathrm{Pe} < e^{-\mathrm{Pe}}$, $\mathrm{Pe} < G(\mathrm{Pe})$ from $0 < 1 - e^{-\mathrm{Pe}} < 1$, and $G(\mathrm{Pe}) < 1 + \mathrm{Pe}$ from $1 + \mathrm{Pe} < e^{\mathrm{Pe}}$ multiplied by $e^{-\mathrm{Pe}} > 0$.

## 3. Literature Context

Erlang-B loss systems and multi-server blocking theory are presented in Kleinrock (1975, *Queueing Systems, Vol. 1: Theory*, Wiley). Steady-state drift-diffusion Peclet flux enhancement follows Berg (1993, *Random Walks in Biology*, Princeton University Press).
