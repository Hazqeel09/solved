# Multi-Beam Converging Gaussian Optics, Voxel Fluence Contrast, and Pointing-Jitter Bounds

## 1. Statement of the Problem

Delivering high focal fluence at a target voxel while keeping every off-focus beam strictly below a maximum permissible exposure ($\Phi_{\mathrm{MPE}}$) via $M$ converging Gaussian beams distributed across an aperture diameter $D$ obeys five exact optical bounds:

1. **Gaussian Beam Axial Irradiance Decay & Far-Field Divergence:** With power $P_0 > 0$, waist $w_0 > 0$, wavelength $\lambda > 0$, Rayleigh range $z_R = \pi w_0^2 / \lambda$, spot radius $w(z) = w_0 \sqrt{1 + (z/z_R)^2}$, and peak irradiance $I_0(z) = 2 P_0 / (\pi w(z)^2)$, we have $I_0(z) = I_0(0)/(1 + (z/z_R)^2) \le I_0(0)$, half-peak intensity uniquely at $|z| = z_R$, and strict far-field lower bound $w(z) > \lambda |z| / (\pi w_0)$ for all $z \ne 0$.
2. **$M$-Beam Converging Voxel Peak-to-Off-Focus Contrast & Eye-Safe Threshold:** Outside the beam-overlap zone where at most one beam illuminates a point at axial offset $z$, the focal-to-off-focus fluence contrast equals $M(1 + (z/z_R)^2) \ge M$. Achieving $\Phi_{\mathrm{peak}} = M\Phi_0 \ge \Phi_{\mathrm{target}}$ subject to $\Phi_0 \le \Phi_{\mathrm{MPE}}$ is feasible if and only if $M \ge \Phi_{\mathrm{target}} / \Phi_{\mathrm{MPE}}$.
3. **Aperture-Diameter Beam-Separation Clearance Distance:** Opposite beams across aperture $D > 0$ converging at range $L > 0$ separate laterally by $D |z| / L$, clearing $2 w_0$ if and only if $|z| \ge 2 w_0 L / D$.
4. **Angular Pointing-Jitter Focal Fluence Attenuation:** For $M$ beams with lateral pointing errors $|\Delta_m| \le L \sigma_\alpha$ in spot radius $w > 0$, total focal fluence satisfies $M \Phi_0 e^{-2 L^2 \sigma_\alpha^2 / w^2} \le \sum_{m=1}^M \Phi_0 e^{-2\Delta_m^2 / w^2} \le M\Phi_0$, retaining fraction $\ge \eta \in (0, 1)$ iff $L \sigma_\alpha \le w \sqrt{-\frac{1}{2}\ln\eta}$.
5. **Total vs. Per-Beam Power Conservation:** Total optical power $P_{\mathrm{tot}} = M P_0$ achieves focal fluence $\ge \Phi_{\mathrm{target}}$ iff $P_{\mathrm{tot}} \ge \frac{\pi w_0^2}{2}\Phi_{\mathrm{target}}$ (independent of $M$), while individual beam power scales down as $P_0 = P_{\mathrm{tot}} / M$.

## 2. Proofs

Theorems 1–3 and 5 follow from exact Gaussian-beam algebra and monotonicity of squaring on $[0, \infty)$. Theorem 4 bounds each exponential term using $\Delta_m^2 \le (L \sigma_\alpha)^2$ and takes logarithms to isolate $L \sigma_\alpha$.

## 3. Literature Context

Gaussian beam propagation, Rayleigh range, and converging multi-beam optics are presented in Saleh and Teich (2007, *Fundamentals of Photonics*, Chapter 3, Wiley, [doi:10.1002/0471213748.ch3](https://doi.org/10.1002/0471213748.ch3)).
