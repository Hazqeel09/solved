# Tight-Binding Morrison Kinetics, Residence-Time Conservation, and Dosing-Horizon Barriers

## Problem Statement and Prior Literature

Quantitative enzyme inhibition, non-equilibrium drug–target residence time, acute pathogen growth arrest, and periodic pharmacokinetic (PK) exposure obey sharp algebraic and convex-analytic conservation laws that bound what potency or dosing schedules can physically achieve.

Primary foundations in the literature include:
- **Tight-binding reversible inhibition:** Morrison (1969), *Kinetics of the reversible inhibition of enzyme-catalysed reactions by tight-binding inhibitors*, Biochim. Biophys. Acta 185(2):269–286 ([DOI:10.1016/0005-2744(69)90420-3](https://doi.org/10.1016/0005-2744(69)90420-3)).
- **Non-equilibrium drug–target residence time:** Copeland, Pompliano, and Meek (2006), *Drug-target residence time and its implications for lead optimization*, Nat. Rev. Drug Discov. 5(9):730–739 ([DOI:10.1038/nrd2082](https://doi.org/10.1038/nrd2082)).

### What Is Proved Here (Exact Conservation Laws and Impossibility Walls)

Every claim below is machine-checked from first principles in Lean 4.34.1 / Mathlib with zero `sorry`s and standard axioms only (`[propext, Classical.choice, Quot.sound]`):

1. **Morrison Tight-Binding Root & Potency-Resolution Wall (`morrison_resolution`):**
   For total enzyme $E > 0$, total inhibitor $I \ge 0$, and true dissociation constant $K_i > 0$, the physical root $x = \frac{E + I + K_i - \sqrt{(E + I + K_i)^2 - 4EI}}{2} \in [0, \min(E, I)]$ uniquely solves $(E - x)(I - x) = K_i x$, attains $x = E/2$ **if and only if** $I = \mathrm{IC}_{50} = K_i + E/2$, suffers exact relative bias $E/(2K_i)$, and compresses any true potency separation $K_1 < K_2$ strictly below the resolution wall:
   $$\frac{K_2 + E/2}{K_1 + E/2} < \min\!\left(\frac{K_2}{K_1},\; 1 + \frac{2(K_2 - K_1)}{E}\right).$$

2. **Exact Residence-Time Onset-vs-Washout Conservation Law (`residence_auo_law`):**
   At fixed equilibrium affinity $K_d = k_{\mathrm{off}}/k_{\mathrm{on}}$ ($\theta_{\mathrm{eq}} = L/(L+K_d)$) under a concentration pulse $L > 0$ on $[0, T]$ followed by washout, total integrated receptor occupancy obeys the **exact conservation identity**:
   $$\mathrm{AUO}_{\mathrm{total}} = \theta_{\mathrm{eq}} T + \theta_{\mathrm{eq}}^2 \cdot \frac{1 - e^{-k_{\mathrm{off}}(1 + L/K_d)T}}{k_{\mathrm{off}}},$$
   which is trapped inside the **universal sharp two-sided sandwich**:
   $$\theta_{\mathrm{eq}} T < \mathrm{AUO}_{\mathrm{total}} < \frac{L}{K_d} T.$$
   Furthermore, decreasing $k_{\mathrm{off}}$ at fixed $K_d$ creates a strict opposite-direction trade-off: peak in-pulse occupancy $\theta(T)$ strictly **decreases**, whereas total pulse-plus-washout occupancy $\mathrm{AUO}_{\mathrm{total}}$ strictly **increases** (proved via strict convexity of $e^{-u}$).

3. **Acute Pathogen Treatment Timing Impossibility Horizon (`acute_timing_horizon`):**
   For exponential growth $V(t) = V_0 e^{rt}$ on $[0, T_p]$ suppressed to rate $r(1 - \varepsilon)$ ($\varepsilon \in (0, 1]$) starting at presentation delay $t_0 \in [0, T_p]$, the exact peak-load log-reduction is $\ln(V_{\mathrm{untreat}}/V_{\mathrm{treat}}) = \varepsilon r (T_p - t_0)$. Achieving target log-reduction $\Delta > 0$ is feasible **if and only if** $t_0 \le T_p - \Delta/(\varepsilon r)$. In particular, once $t_0 > T_p - \Delta/r$, **no** static growth inhibitor ($\varepsilon \le 1$) of any potency can reach $\Delta$, and the sunk integral burden $\frac{V_0}{r}(e^{r t_0} - 1)$ is strictly irreversible.

4. **Periodic-Dosing Oscillation Ceiling & Logarithmic-Mean Sandwich (`dosing_window_ceiling`):**
   Under first-order elimination rate $k_e > 0$ and dosing interval $\tau > 0$, steady-state peak $C_{\max} = C_0/(1 - e^{-k_e\tau})$, trough $C_{\min} = C_{\max} e^{-k_e\tau}$, and average $C_{\mathrm{avg}} = C_0/(k_e\tau)$ satisfy $C_{\max}/C_{\min} = e^{k_e\tau}$, $C_{\max} - C_{\min} = C_0$, and the strict sandwich $C_{\min} < C_{\mathrm{avg}} < C_{\max}$. There exists a bolus dose keeping steady-state concentrations inside $[C_{\mathrm{eff}}, C_{\mathrm{tox}}]$ **if and only if** $\tau \le \frac{\ln(C_{\mathrm{tox}}/C_{\mathrm{eff}})}{k_e}$.

5. **Exact Concave Occupancy Dominance of Constant-Rate Infusion (`infusion_dominance`):**
   For Langmuir occupancy $\theta(c) = c/(c + K_d)$ over any discrete concentration schedule $(w_i, c_i)$ with mean $\bar{c} = \sum w_i c_i \ge 0$ and upper bound $c_i \le c_{\max}$, the occupancy loss relative to constant-rate infusion obeys the **exact algebraic identity**:
   $$\theta(\bar{c}) - \sum_i w_i \theta(c_i) = \frac{K_d}{(\bar{c} + K_d)^2} \sum_i w_i \frac{(c_i - \bar{c})^2}{c_i + K_d} \ge \frac{K_d}{(\bar{c} + K_d)^2 (c_{\max} + K_d)} \mathrm{Var}_w(c) \ge 0,$$
   with equality **if and only if** concentration is constant on the support ($w_i > 0 \implies c_i = \bar{c}$).

## Verification

- **Lean 4.34.1 / Mathlib:** All five theorems are formally verified in [`Formal/Biophysics/KineticsResidence.lean`](../../formal/Formal/Biophysics/KineticsResidence.lean) and audited in [`FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
- **Exact rational certificates & unit tests:** Implemented in [`solved/kinetics_residence.py`](../../solved/kinetics_residence.py) and tested in [`tests/test_kinetics_residence.py`](../../tests/test_kinetics_residence.py).
