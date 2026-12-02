# Shared-Frame Stereo Triangulation, Common-Mode Cancellation, and Sub-Pixel Log-Contrast Floors

## 1. Statement of the Problem

Rectified stereo triangulation and logarithmic-contrast event sensing obey five exact geometric and photometric perturbation barriers:

1. **Rectified Stereo Anisotropic Triangulation Envelope:** For focal length $f > 0$, baseline $b > 0$, disparity $d > 0$ (depth $z = f b / d$), and disparity error $|\delta d| \le \sigma_d < d$, the worst-case depth error obeys
   $$\Bigl|\frac{f b}{d + \delta d} - z\Bigr| \le \frac{z^2 \sigma_d}{f b - z \sigma_d},$$
   while the first-order depth-to-lateral sensitivity ratio equals $(z^2 / (f b)) / (z / f) = z / b$.
2. **Shared-Frame Common-Mode Cancellation Theorem:** If two 3D points $p_1, p_2$ are observed through a shared calibrated frame with scale error $\varepsilon_s$, rotational perturbation $\|L u - u\| \le c_R \|u\|$, shared translation bias $\delta t$, and per-point noises $\eta_1, \eta_2$ via $\hat{p}_k = (1 + \varepsilon_s) L p_k + \delta t + \eta_k$, then $\delta t$ cancels identically in $\hat{p}_1 - \hat{p}_2$ and
   $$\|(\hat{p}_1 - \hat{p}_2) - (p_1 - p_2)\| \le \bigl(|\varepsilon_s| + (1 + |\varepsilon_s|) c_R\bigr)\|p_1 - p_2\| + \|\eta_1 - \eta_2\|.$$
   Calibration bias therefore vanishes as $p_2 \to p_1$, strictly outperforming independent-frame tracking.
3. **Sub-Pixel Log-Contrast Detection Floor & Dark-Target Impossibility Wall:** For pixel area fraction $\eta \in (0, 1]$, target-to-background radiance ratio $\rho > 0$, and log-contrast threshold $\Theta$, the mixed pixel ratio $M = 1 - \eta + \eta \rho > 0$ satisfies:
   - Bright target: $\ln M \ge \Theta \iff \rho \ge 1 + (e^\Theta - 1) / \eta$;
   - Dark target: $-\ln M \ge \Theta \iff 1 - \rho \ge (1 - e^{-\Theta}) / \eta$;
   - Impossibility wall: whenever $\eta < 1 - e^{-\Theta}$, $-\ln M < \Theta$ for every $\rho > 0$ (even perfectly black sub-pixel targets cannot trigger an event, whereas sufficiently bright illumination always does).
4. **Minimum Stereo Baseline for Depth-Box Accuracy:** Uniform first-order depth accuracy $z^2 \sigma_d / (f b) \le \varepsilon_z$ over $[z_{\min}, z_{\max}]$ holds if and only if $b \ge z_{\max}^2 \sigma_d / (f \varepsilon_z)$.
5. **Certified Stereo Sweet-Spot Box Existence Criterion:** The near disparity limit $z_{\min} = f b / d_{\max}$ and far accuracy limit $z_{\max} = \sqrt{f b \varepsilon_z / \sigma_d}$ yield a nonempty certified depth box $z_{\min} \le z_{\max}$ if and only if $b \le d_{\max}^2 \varepsilon_z / (f \sigma_d)$.

## 2. Proofs

Theorem 1 simplifies $\frac{fb}{d+\delta d} - \frac{fb}{d} = \frac{-fb\delta d}{d(d+\delta d)}$ and bounds $d + \delta d \ge d - \sigma_d > 0$. Theorem 2 subtracts $\hat{p}_1 - \hat{p}_2$ to cancel $\delta t$ and splits $(1 + \varepsilon_s) L\Delta - \Delta = (1 + \varepsilon_s)(L\Delta - \Delta) + \varepsilon_s \Delta$. Theorem 3 exponentiates the log-contrast inequalities and notes $M > 1 - \eta > e^{-\Theta}$ whenever $\eta < 1 - e^{-\Theta}$. Theorems 4 and 5 isolate $b$ by monotonic positivity.

## 3. Literature Context

Rectified stereo triangulation and projective perturbation geometry are treated in Hartley and Zisserman (2004, *Multiple View Geometry in Computer Vision*, 2nd ed., Cambridge University Press, [doi:10.1017/CBO9780511811685](https://doi.org/10.1017/CBO9780511811685)).
