# Turing Diffusion-Driven Instability and Fisher-KPP Wave-Speed Barriers

## Problem and Prior Work

Reaction-diffusion systems exhibit two foundational spatial instabilities: differential-diffusion morphogenesis from a homogeneously stable steady state (Turing 1952, [doi:10.1098/rstb.1952.0012](https://doi.org/10.1098/rstb.1952.0012)) and minimum-speed front propagation in logistic reaction-diffusion equations (Fisher 1937, [doi:10.1111/j.1469-1809.1937.tb02153.x](https://doi.org/10.1111/j.1469-1809.1937.tb02153.x)).

## Main Theorems

1. **Homogeneous Real-Eigenvalue Exclusion**: When $\operatorname{tr}(J) = a + d < 0$ and $\det(J) = ad - bc > 0$, $\lambda^2 - (a + d)\lambda + (ad - bc) > 0$ for all $\lambda \ge 0$.
2. **Equal-Diffusivity Turing Impossibility**: For $D_u = D_v = D \ge 0$, homogeneous stability enforces $\operatorname{tr}(J_k) < 0$ and $\det(J_k) > 0$ for every squared wavenumber $q = k^2 \ge 0$.
3. **Exact Turing Bifurcation Threshold**: For $D_u, D_v > 0$ and $\det(J) > 0$, there exists $q > 0$ with $\det(J_q) < 0$ if and only if $D_v a + D_u d > 2\sqrt{D_u D_v \det(J)}$.
4. **Critical Wavenumber Global Minimizer**: Whenever $D_v a + D_u d > 0$, $q_c = (D_v a + D_u d)/(2 D_u D_v) > 0$ satisfies exact completing-the-square identity $h(q) = h(q_c) + D_u D_v (q - q_c)^2 \ge h(q_c)$.
5. **Fisher-KPP Minimum Wave Speed**: For $D, r, c > 0$, $c^2 - 4Dr \ge 0 \iff c \ge 2\sqrt{Dr}$, with double root $\lambda^* = -\sqrt{r/D} < 0$ at $c^* = 2\sqrt{Dr}$ strictly increasing in $D$ and $r$.

## Verification

Formalized in [TuringFisher.lean](../../formal/Formal/Biophysics/TuringFisher.lean) and tested in [turing_fisher.py](../../solved/turing_fisher.py) and [test_turing_fisher.py](../../tests/test_turing_fisher.py).
