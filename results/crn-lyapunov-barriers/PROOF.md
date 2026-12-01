# Chemical Reaction Network Horn–Jackson Lyapunov Dissipation and Birch Equilibrium Uniqueness

## 1. Statement of the Problem

Mass-action chemical reaction networks (CRNs) are governed by nonlinear polynomial ODEs that can exhibit multistability or oscillations in general, yet complex-balanced networks obey universal global Lyapunov dissipation and unique equilibria inside every positive stoichiometric compatibility class. We prove five foundational theorems:

1. **Pseudo-Helmholtz Free Energy Nonnegativity & Rigidity:** For positive concentration vectors $c, c^* \in \mathbb{R}_{>0}^n$, the pseudo-Helmholtz (shear) free energy
   $$G(c, c^*) = \sum_{i=1}^n \Bigl(c_i \ln\frac{c_i}{c_i^*} - c_i + c_i^*\Bigr)$$
   satisfies $G(c, c^*) \ge 0$ globally, with $G(c, c^*) = 0 \iff c = c^*$.
2. **Detailed-Balance Elementary Entropy Production:** For any positive forward and reverse reaction fluxes $J^+, J^- > 0$, $(J^+ - J^-)\ln(J^+ / J^-) \ge 0$, with equality if and only if $J^+ = J^-$.
3. **Horn–Jackson (1972) Global Complex-Balanced Lyapunov Dissipation:** Let $J_{ab} \ge 0$ be equilibrium complex-to-complex fluxes satisfying complex balance $\sum_b J_{ab} = \sum_b J_{ba}$ for every complex $a$. Then for every complex log-potential vector $\psi \in \mathbb{R}^m$ (in particular $\psi_a = \langle y_a, \ln(c / c^*)\rangle$ under mass-action kinetics), the exact Lyapunov time derivative obeys
   $$\frac{dG}{dt} = \sum_{a, b} J_{ab}\,e^{\psi_a}(\psi_b - \psi_a) \le 0.$$
4. **Stoichiometric Compatibility Class Conservation Law:** For any conservation vector $\ell \in \ker(S^\top)$ ($\sum_i \ell_i S_{ij} = 0$ for every reaction $j$) and any reaction velocity vector $v$, $\sum_i \ell_i (\sum_j S_{ij} v_j) = 0$.
5. **Birch's Equilibrium Uniqueness Theorem:** For any two positive concentration vectors $c_1, c_2 \in \mathbb{R}_{>0}^n$, $\sum_{i=1}^n (\ln c_{1,i} - \ln c_{2,i})(c_{1,i} - c_{2,i}) \ge 0$ with equality if and only if $c_1 = c_2$. Consequently, no stoichiometric compatibility class can contain two distinct positive complex-balanced equilibria.

## 2. Proofs

Theorem 1 rewrites each summand as $c_i\bigl(-\ln(c_i^*/c_i) + c_i^*/c_i - 1\bigr) \ge 0$ using $\ln t \le t - 1$ (strict for $t \ne 1$). Theorem 2 uses strict monotonicity of $\ln$ across the trichotomy $J^+ \lesseqgtr J^-$. Theorem 3 applies $x \le e^x - 1$ at $x = \psi_b - \psi_a$, multiplies by $J_{ab} e^{\psi_a} \ge 0$ to obtain $J_{ab} e^{\psi_a}(\psi_b - \psi_a) \le J_{ab}(e^{\psi_b} - e^{\psi_a})$, and observes that the right-hand sum vanishes identically by complex balance $\sum_a J_{ab} = \sum_a J_{ba}$. Theorem 4 exchanges finite summation order. Theorem 5 reduces each term to Theorem 2 via $\ln c_{1,i} - \ln c_{2,i} = \ln(c_{1,i}/c_{2,i})$.

## 3. Literature Context

Complex-balanced mass-action kinetics, the global pseudo-Helmholtz Lyapunov function, and uniqueness of equilibria within positive stoichiometric compatibility classes were established by Horn and Jackson (1972, *Arch. Ration. Mech. Anal.* 47:81–116, [doi:10.1007/BF00251225](https://doi.org/10.1007/BF00251225)) and Feinberg (2019, *Foundations of Chemical Reaction Network Theory*, Springer, [doi:10.1007/978-3-030-03858-8](https://doi.org/10.1007/978-3-030-03858-8)).
