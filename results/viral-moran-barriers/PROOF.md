# Within-Host Antiviral Clearance, SIR Peak Invariant, Michaelis–Menten AUC, and Moran Fixation

## 1. Statement of the Problem

Within-host viral kinetics, saturable pharmacokinetics, and finite-population evolutionary fixation obey five exact closed-form laws:

1. **Within-Host Antiviral $R_0$ Clearance Threshold & Dual-Inhibitor Synergy:** For basic reproduction number $R_0 > 0$, effective reproduction satisfies $(1 - \varepsilon) R_0 < 1$ if and only if $\varepsilon > 1 - 1 / R_0$. Moreover, two independent-mechanism inhibitors with efficacies $\varepsilon_1, \varepsilon_2 \in (0, 1)$ achieve combined efficacy $\varepsilon_{\mathrm{comb}} = 1 - (1 - \varepsilon_1)(1 - \varepsilon_2) \in (\max(\varepsilon_1, \varepsilon_2), 1)$ with $(1 - \varepsilon_{\mathrm{comb}}) R_0 = (1 - \varepsilon_1)(1 - \varepsilon_2) R_0$.
2. **Exact Kermack–McKendrick SIR Peak-Infected Ceiling:** Along any positive trajectory conserving the SIR first integral $T + I - (T_0 / R_0)\ln T = T_0 + I_0 - (T_0 / R_0)\ln T_0$ ($T_0, R_0, T > 0$), the infected pool obeys
   $$I \le T_0 + I_0 - \frac{T_0}{R_0}(1 + \ln R_0),$$
   with equality if and only if $T = T_0 / R_0$.
3. **Nonlinear Michaelis–Menten AUC Exact Super-Proportionality:** Under saturable elimination $dC/dt = -V_{\max} C / (K_m + C)$ ($V_{\max}, K_m, C_0 > 0$), the exact exposure $\mathrm{AUC}(C_0) = \frac{C_0}{V_{\max}}(K_m + C_0 / 2)$ obeys for every dose multiplier $\alpha > 1$ the exact strictly positive excess
   $$\mathrm{AUC}(\alpha C_0) - \alpha\,\mathrm{AUC}(C_0) = \frac{\alpha(\alpha - 1) C_0^2}{2 V_{\max}} > 0.$$
4. **Moran (1958) Exact Birth-Death Fixation Probability:** For population size $N \ge 1$ and relative fitness $r > 0$, the closed-form function $\rho_i(r, N) = i/N$ ($r = 1$) and $(1 - r^{-i})/(1 - r^{-N})$ ($r \ne 1$) satisfies absorbing boundaries $\rho_0 = 0, \rho_N = 1$ and the exact interior harmonic recurrence
   $$\rho_i = \frac{r}{r + 1}\rho_{i+1} + \frac{1}{r + 1}\rho_{i-1} \qquad (0 < i < N).$$
5. **Beneficial-Mutant Finite-Size Advantage & Monotonicity:** For any beneficial mutant ($r > 1$) and population size $N \ge 1$, the single-mutant fixation probability $\rho_1(r, N)$ strictly exceeds the branching-process limit $1 - 1/r$ and is strictly decreasing in $N$.

## 2. Proofs

Theorem 1 divides by $R_0 > 0$ and checks $(1 - \varepsilon_1)(1 - \varepsilon_2) < \min(1 - \varepsilon_1, 1 - \varepsilon_2)$. Theorem 2 sets $T^* = T_0 / R_0$ and rewrites the shortfall as $T^*\bigl((T/T^* - 1) - \ln(T/T^*)\bigr) \ge 0$, vanishing iff $T = T^*$. Theorem 3 is exact rational algebra. Theorem 4 verifies boundaries directly and simplifies $r(1 - r^{-(i+1)}) + (1 - r^{-(i-1)}) = (r + 1)(1 - r^{-i})$. Theorem 5 uses $0 < 1 - r^{-N} < 1 - r^{-(N+1)} < 1$ for $r > 1$.

## 3. Literature Context

Within-host viral dynamics and antiviral clearance thresholds are reviewed in Perelson (2002, *Nat. Rev. Immunol.* 2:28–36, [doi:10.1038/nri700](https://doi.org/10.1038/nri700)). The finite-population birth-death fixation model was introduced by Moran (1958, *Math. Proc. Camb. Phil. Soc.* 54(1):60–71, [doi:10.1017/S0305004100033193](https://doi.org/10.1017/S0305004100033193)).
