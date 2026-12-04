# Debye-Huckel Electrostatic Screening, Cutoff Tails, and Manning Condensation

## Problem and Prior Work

Classical continuum electrostatics in ionic solution replaces long-range Coulomb forces with exponentially screened Yukawa interactions whose decay scale is controlled by the Debye length $\lambda_D$ and counterion condensation parameter $\xi$ (Honig & Nicholls 1995, [doi:10.1126/science.7761829](https://doi.org/10.1126/science.7761829)).

## Main Theorems

1. **Strict Yukawa Screening Attenuation**: For $\kappa > 0, r > 0$, $0 < e^{-\kappa r} < 1$, strictly attenuating $|q| e^{-\kappa r}/r < |q|/r$ for $q \neq 0$ and decreasing strictly in both $\kappa$ and $r$.
2. **Inverse-Square-Root Debye Length Scaling**: For $C, I > 0$, $\lambda_D(C, I) = C / \sqrt{I}$ satisfies $\lambda_D(C, 4I) = \lambda_D(C, I)/2$, strict decrease in $I$, and exact invariant $\lambda_D^2 I = C^2$.
3. **Electrostatic Cutoff Truncation Bound**: For $\kappa > 0$ and $0 < r_c \le r$, $|q| e^{-\kappa r}/r \le |q| e^{-\kappa r_c}/r_c$.
4. **Ionic-Strength Attenuation of Binding**: For attractive magnitude $A > 0$, increasing screening $\kappa_1 < \kappa_2$ raises binding energy $-A e^{-\kappa_1 r}/r < -A e^{-\kappa_2 r}/r < 0$ by exact loss $(A/r)(e^{-\kappa_1 r} - e^{-\kappa_2 r})$.
5. **Manning Counterion Condensation Threshold**: With $\xi = \ell_B / b$, condensation occurs iff $b < \ell_B$ ($\xi > 1$), yielding condensed fraction $\theta_c = 1 - 1/\xi \in (0, 1)$ and reduced effective charge fraction $1/\xi < 1$.

## Verification

Formalized in [DebyeHuckel.lean](../../formal/Formal/Physics/DebyeHuckel.lean) and tested in [debye_huckel.py](../../solved/debye_huckel.py) and [test_debye_huckel.py](../../tests/test_debye_huckel.py).
