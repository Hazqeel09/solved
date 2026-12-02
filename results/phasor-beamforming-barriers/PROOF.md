# Coherent Phasor Array Gain, ULA Dirichlet Beampattern, Spatial Nyquist, and Phase-Error Loss

## 1. Statement of the Problem

Phased-array acoustic and electromagnetic sensing obeys five sharp algebraic and trigonometric resolution, aliasing, and beamforming bounds:

1. **Coherent $M^2$ Signal Gain vs. $M$ Uncorrelated Noise Sum:** Coherently combining $M \ge 1$ channels of signal amplitude $A$ and uncorrelated noise variance $\sigma^2 > 0$ yields exact array SNR $(M A)^2 / (M \sigma^2) = M (A^2 / \sigma^2)$.
2. **ULA Exact Dirichlet Beampattern & First Null:** For $M$ uniform linear array elements with phase shift $\psi$, $C(\psi) = \sum_{m=0}^{M-1}\cos(m\psi)$ and $S(\psi) = \sum_{m=0}^{M-1}\sin(m\psi)$ satisfy peak power $C(0)^2 + S(0)^2 = M^2$, exact Dirichlet identity
   $$\sin^2(\psi / 2)\bigl(C(\psi)^2 + S(\psi)^2\bigr) = \sin^2(M \psi / 2),$$
   and exact first null at $\psi = 2\pi / M$ for all $M \ge 2$.
3. **Spatial Nyquist Grating-Lobe Wall ($d \le \lambda / 2$):** With phase shift $\psi(s) = (2\pi d / \lambda) s$ for $s = \sin\theta \in (-1, 1)$, spacing $d \le \lambda / 2$ guarantees $|\psi(s_1) - \psi(s_2)| < 2\pi$ for all $s_1, s_2 \in (-1, 1)$ (zero grating lobes), whereas any $d > \lambda / 2$ admits an exact alias pair $s_1 = \lambda/(2 d), s_2 = -\lambda/(2 d)$ with $\psi(s_1) - \psi(s_2) = 2\pi$.
4. **Bounded Phase-Error Coherent Gain Floor:** Element phase errors $|\phi_m| \le \Delta \in [0, \pi / 2]$ preserve coherent sum $\sum_{m=1}^M \cos\phi_m \ge M \cos\Delta \ge M (1 - \Delta^2 / 2)$.
5. **Matched-Filter Beamformer SNR Optimality:** For any steering vector $a$ and nonzero weights $w$, $(\sum_m w_m a_m)^2 / (\sum_m w_m^2) \le \sum_m a_m^2$, attained sharply by $w = a$.

## 2. Proofs

Theorem 1 is exact field cancellation. Theorem 2 telescopes $2\sin(\psi/2)\cos(m\psi)$ and $2\sin(\psi/2)\sin(m\psi)$ inductively and applies the half-angle identity. Theorem 3 bounds $|s_1 - s_2| < 2$ for $d \le \lambda/2$ and checks $\pm \lambda/(2 d)$ for $d > \lambda/2$. Theorem 4 combines monotonicity of $\cos$ on $[0, \pi]$ with $\cos\Delta = 1 - 2\sin^2(\Delta/2) \ge 1 - \Delta^2/2$. Theorem 5 applies Cauchy–Schwarz.

## 3. Literature Context

Uniform linear array beampatterns, spatial Nyquist grating lobes, and optimum beamforming are treated in Van Trees (2002, *Optimum Array Processing*, Wiley, [doi:10.1002/0471221104](https://doi.org/10.1002/0471221104)).
