# Acoustic Bubble Minnaert Resonance, Off-Resonance Safety, and Stage-Structured Leslie Leverage

## 1. Statement of the Problem

Selective acoustic excitation of gas micro-cavities in liquid and stage-structured population suppression obey five exact physical and demographic laws:

1. **Minnaert (1933) Acoustic Bubble Resonance & Swept Frequency Band:** With polytropic index $\gamma > 0$, ambient pressure $P_0 > 0$, liquid density $\rho > 0$, and $C_M = \frac{1}{2\pi}\sqrt{\frac{3\gamma P_0}{\rho}}$, the Minnaert frequency $f_M(R) = C_M / R$ satisfies $f_M(R) R = C_M$ and maps any target cavity radius interval $[R_{\min}, R_{\max}]$ bijectively onto the swept frequency band $[C_M / R_{\max}, C_M / R_{\min}]$.
2. **Selective Resonance Amplification vs. Large-Cavity Off-Resonance Safety:** The linearized Rayleigh–Plesset harmonic strain magnification $H(r, \zeta) = 1/\sqrt{(1 - r^2)^2 + (2\zeta r)^2}$ ($r = f / f_0$, $\zeta > 0$) attains $H(1, \zeta) = 1/(2\zeta)$ at resonance and obeys the quadratic safety ceiling $H(r, \zeta) \le 1/(k^2 - 1)$ for every larger cavity $R \ge k R_{\mathrm{res}}$ ($k > 1$).
3. **Stage-Structured Leslie Net Reproduction Number $R_0$:** With $m$ juvenile stages of survivals $s_1, \dots, s_m$, adult survival $s_A < 1$, and fecundity $F$, $R_0 = F (\prod_{j=1}^m s_j) / (1 - s_A)$ satisfies $R_0 < 1 \iff F \prod s_j < 1 - s_A$, and imposing fractional mortality $\mu$ on any single juvenile stage scales $R_0$ linearly by $1 - \mu$.
4. **Exact Juvenile vs. Adult Survival Elasticity Phase Transition:** Comparing juvenile survival elasticity $E_J = 1$ with adult survival elasticity $E_A = s_A / (1 - s_A)$ ($s_A \in (0, 1)$) gives exact ratio $E_J / E_A = (1 - s_A) / s_A$, with a sharp phase transition at $s_A = 1/2$: juvenile intervention strictly dominates for $s_A < 1/2$ and adult intervention dominates for $s_A > 1/2$.
5. **Euler–Lotka Characteristic Equation Monotonicity:** For nonnegative net fertilities $c_a$ (at least one strictly positive), $\Phi(\lambda) = \sum_{a=1}^n c_a \lambda^{-a}$ is strictly decreasing on $(0, \infty)$; hence the dominant growth rate $\lambda_1$ ($\Phi(\lambda_1) = 1$) obeys $\lambda_1 < 1 \iff R_0 = \Phi(1) < 1$ and $\lambda_1 > 1 \iff R_0 > 1$.

## 2. Proofs

Theorem 1 uses order-reversing division on $(0, \infty)$. Theorem 2 evaluates $r = 1$ directly and drops the nonnegative damping term $(2\zeta r)^2$ to bound $\sqrt{(r^2 - 1)^2 + (2\zeta r)^2} \ge k^2 - 1$. Theorem 3 factors the modified stage out of the product. Theorem 4 compares $s_A / (1 - s_A)$ against $1$. Theorem 5 applies termwise monotonicity of $\lambda \mapsto \lambda^{-a}$ on $(0, \infty)$ with strictness at a positive fertility term $a_0$.

## 3. Literature Context

Linearized gas-bubble acoustic resonance was derived by Minnaert (1933, *Phil. Mag.* 16(104):235–248, [doi:10.1080/14786443309462277](https://doi.org/10.1080/14786443309462277)). Age- and stage-structured matrix population dynamics were established by Leslie (1945, *Biometrika* 33(3):183–212, [doi:10.1093/biomet/33.3.183](https://doi.org/10.1093/biomet/33.3.183)).
