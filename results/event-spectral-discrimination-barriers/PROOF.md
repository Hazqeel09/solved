# Event-Stream Spectral Discrimination, Nyquist Aliasing, Frequency CRLB, and Wald Stopping Barriers

## 1. Statement of the Problem

Classifying high-frequency harmonic signatures from uniform discrete-time frames versus asynchronous inhomogeneous Poisson event streams obeys five sharp signal-processing and sequential-testing laws:

1. **Discrete Frame-Rate Nyquist Aliasing Obstruction:** At uniform sampling rate $f_s > 0$, every frequency shift $f + k f_s$ and Nyquist fold $k f_s - f$ ($k \in \mathbb{Z}$) produces identically equal cosine samples $\cos(2\pi f' n / f_s) = \cos(2\pi f n / f_s)$ for all $n \in \mathbb{Z}$. Whenever $f_s / 2 < f_{\max} < f_s$, the strictly lower alias $f_{\mathrm{alias}} = f_s - f_{\max} \in (0, f_s / 2)$ is completely indistinguishable from $f_{\max}$.
2. **Timestamp-Jitter Spectral Attenuation:** Gaussian timestamp jitter $\sigma_t > 0$ attenuates the expected Fourier phasor at frequency $f_0 > 0$ by $A(f_0, \sigma_t) = e^{-2\pi^2 f_0^2 \sigma_t^2} \in (0, 1)$, retaining amplitude $\ge 1 - \delta$ if and only if $\sigma_t \le \frac{\sqrt{-\ln(1 - \delta)}}{\sqrt{2}\,\pi f_0}$.
3. **Poisson Event-Stream Frequency CRLB Scaling:** The inhomogeneous Poisson frequency Cramér–Rao lower bound
   $$\mathrm{CRLB}(T, \lambda_{\mathrm{sig}}, \lambda_{\mathrm{bg}}, f_0, \sigma_t) = \frac{6(\lambda_{\mathrm{sig}} + 2\lambda_{\mathrm{bg}})\,e^{4\pi^2 f_0^2 \sigma_t^2}}{\pi^2 T^3 \lambda_{\mathrm{sig}}^2}$$
   obeys exact cubic window scaling $\mathrm{CRLB}(k T) = \mathrm{CRLB}(T) / k^3$ and exact background-clutter inflation factor $1 + 2\lambda_{\mathrm{bg}} / \lambda_{\mathrm{sig}}$.
4. **Wald SPRT / Anytime Stopping-Time KL Floor:** For Type-I error $\alpha \in (0, 1)$ and Type-II error $\beta \in (0, 1)$ ($\alpha + \beta < 1$), the binary KL divergence $d_{\mathrm{bin}}(1 - \beta, \alpha)$ is strictly positive and satisfies $d_{\mathrm{bin}}(1 - \beta, \alpha) \ge (1 - \beta)\ln(1/\alpha) - \ln 2$. Consequently, any sequential classifier obeying Wald's data-processing inequality $\mathbb{E}[T_{\mathrm{stop}}] D_{\mathrm{KL}} \ge d_{\mathrm{bin}}(1 - \beta, \alpha)$ requires $\mathbb{E}[T_{\mathrm{stop}}] \ge d_{\mathrm{bin}}(1 - \beta, \alpha)/D_{\mathrm{KL}} \ge ((1 - \beta)\ln(1/\alpha) - \ln 2)/D_{\mathrm{KL}}$.
5. **Poisson KL Divergence Rate & Strict Clutter Degradation:** For positive rates $\lambda_1, \lambda_0 > 0$, $D_{\mathrm{Pois}}(\lambda_1 \| \lambda_0) = \lambda_1\ln(\lambda_1/\lambda_0) - \lambda_1 + \lambda_0 \ge 0$ with equality iff $\lambda_1 = \lambda_0$; moreover, adding any positive shared background clutter $c > 0$ strictly degrades discrimination: $D_{\mathrm{Pois}}(\lambda_1 + c \| \lambda_0 + c) < D_{\mathrm{Pois}}(\lambda_1 \| \lambda_0)$ whenever $\lambda_1 \ne \lambda_0$.

## 2. Proofs

Theorem 1 uses $2\pi$-periodicity and evenness of $\cos$. Theorem 2 takes logarithms and isolates $\sigma_t$. Theorem 3 is exact rational algebra. Theorem 4 proves $d_{\mathrm{bin}} > 0$ via $\ln t < t - 1$ for $t \ne 1$ and bounds binary entropy $H_2(\beta) \le \ln 2$ by Gibbs' inequality against the uniform $(1/2, 1/2)$ distribution. Theorem 5 differentiates $g(t) = (\lambda_1 + t)\ln\frac{\lambda_1 + t}{\lambda_0 + t} - (\lambda_1 - \lambda_0)$ to obtain $g'(t) = \ln\frac{\lambda_1 + t}{\lambda_0 + t} + 1 - \frac{\lambda_1 + t}{\lambda_0 + t} < 0$ strictly on $[0, \infty)$ whenever $\lambda_1 \ne \lambda_0$.

## 3. Literature Context

Sequential probability ratio tests and exact expected stopping-time bounds were established by Wald (1945, *Ann. Math. Statist.* 16(2):117–186, [doi:10.1214/aoms/1177731118](https://doi.org/10.1214/aoms/1177731118)).
