# Enthalpy–Entropy Compensation, Heat-Capacity Stability Windows, and Gibbs–Bogoliubov Reorganization

## Problem Statement and Prior Literature

Separating genuine physical thermodynamic compensation (solvent reorganization, conformational heat-capacity changes $\Delta C_p$) from statistical artifacts in narrow-window van 't Hoff regressions is a classical problem in physical chemistry and statistical mechanics.

Primary foundations in the literature include:
- **Statistical van 't Hoff enthalpy–entropy compensation artifact:** Krug, Hunter, and Grieger (1976), *Enthalpy–entropy compensation. 1. Some fundamental statistical problems associated with the analysis of van 't Hoff and Arrhenius data*, J. Phys. Chem. 80(21):2335–2341 ([DOI:10.1021/j100562a006](https://doi.org/10.1021/j100562a006)) and Part 2 ([DOI:10.1021/j100562a007](https://doi.org/10.1021/j100562a007)).
- **Gibbs–Bogoliubov–Peierls variational principle and solvent reorganization cancellation:** Yu and Karplus (1988), *A thermodynamic analysis of solvation*, J. Chem. Phys. 89(4):2366–2379 ([DOI:10.1063/1.455080](https://doi.org/10.1063/1.455080)).

### What Is Proved Here (Exact Finite-Sample Bounds and Thermodynamic Identities)

Every claim below is machine-checked from first principles in Lean 4.34.1 / Mathlib with zero `sorry`s and standard axioms only (`[propext, Classical.choice, Quot.sound]`):

1. **Exact Finite-Sample Van 't Hoff Statistical EEC Floor (`vant_hoff_statistical_eec`):**
   For any $n \ge 2$ temperatures $T_i \in [T_{\min}, T_{\max}]$ ($T_{\min} > 0$, not all equal) with inverse temperatures $x_i = T_i^{-1}$, mean $\bar{x} = T_{\mathrm{hm}}^{-1}$, and dispersion $s_x^2 = \frac{1}{n}\sum (x_i - \bar{x})^2 > 0$:
   - Exact OLS error slope $\mathrm{Var}(\widehat{\Delta H}) / \mathrm{Cov}(\widehat{\Delta H}, \widehat{\Delta S}) = T_{\mathrm{hm}}$.
   - Exact squared correlation $\rho^2 = \frac{\bar{x}^2}{\bar{x}^2 + s_x^2}$.
   - **Exact Popoviciu narrow-window spurious-EEC floor:** $s_x^2 \le \bigl(\frac{T_{\max} - T_{\min}}{2 T_{\min} T_{\max}}\bigr)^2$, forcing
     $$\rho^2 \ge \frac{1}{1 + \left(\frac{T_{\max} - T_{\min}}{2 T_{\min}}\right)^2}$$
     purely from isotropic measurement noise (e.g., $\rho^2 > 0.998$ on $[288\,\mathrm{K}, 313\,\mathrm{K}]$).

2. **Exact Constant-$\Delta C_p$ Stability Peak & Two-Sided Quadratic Envelope (`heat_capacity_window`):**
   For $\Delta G(T) = \Delta H_s + \Delta C_p[(T - T_s) - T\ln(T/T_s)]$ ($\Delta C_p > 0, T_s > 0$):
   - $\Delta G(T)$ attains its unique global maximum $\Delta H_s$ at $T = T_s$ (proving simultaneous cold denaturation $T < T_s$ and hot denaturation $T > T_s$).
   - **Sharp universal two-sided quadratic envelope** for all $T, T_s > 0$:
     $$\frac{\Delta C_p}{2\max(T, T_s)}(T - T_s)^2 \;\le\; \Delta G(T_s) - \Delta G(T) \;\le\; \frac{\Delta C_p}{2\min(T, T_s)}(T - T_s)^2.$$

3. **Exact Gibbs–Bogoliubov–Peierls Identities & Reorganization KL Penalty (`gibbs_bogoliubov_reorg`):**
   On any finite nonempty state space with $H = H_0 + \Delta H$ and $\beta > 0$:
   $$F - F_0 = \langle \Delta H \rangle_{p_0} - \beta^{-1} D_{\mathrm{KL}}(p_0 \| p) = \langle \Delta H \rangle_p + \beta^{-1} D_{\mathrm{KL}}(p \| p_0),$$
   yielding the two-sided sandwich $\langle \Delta H \rangle_p \le F - F_0 \le \langle \Delta H \rangle_{p_0}$ and proving that the thermodynamic reorganization free energy equals
   $$\Delta F_{\mathrm{reorg}} := (\langle H_0 \rangle_p - \langle H_0 \rangle_{p_0}) - \beta^{-1}(S(p) - S(p_0)) = \beta^{-1} D_{\mathrm{KL}}(p \| p_0) \ge 0.$$

4. **Exact Symmetrized Jeffreys Work-Dissipation Identity (`jeffreys_work_dissipation`):**
   $$\langle \Delta H \rangle_{p_0} - \langle \Delta H \rangle_p = \beta^{-1}\bigl(D_{\mathrm{KL}}(p_0 \| p) + D_{\mathrm{KL}}(p \| p_0)\bigr) \ge 0.$$

5. **Isoequilibrium Detuning Law (`isoequilibrium_detuning`):**
   Under $\Delta H = \Delta G_0 + T_c \Delta S$ ($T_c > 0$), $|\Delta G(T) - \Delta G_0| = |1 - T/T_c|\cdot |T_c \Delta S|$, vanishing identically at $T = T_c$.

## Verification

- **Lean 4.34.1 / Mathlib:** All five theorems are formally verified in [`Formal/Physics/ThermoComp.lean`](../../formal/Formal/Physics/ThermoComp.lean) and audited in [`FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
- **Exact rational & floating-point certificates:** Implemented in [`solved/thermo_compensation.py`](../../solved/thermo_compensation.py) and tested in [`tests/test_thermo_compensation.py`](../../tests/test_thermo_compensation.py).
