# Discrete-Time Thermodynamic Uncertainty Relations: Counterexamples, Sharp Hierarchy, and Multi-Current Saturation

## Problem Statement

On a finite trajectory space $\Omega$ equipped with a time-reversal involution $\tau : \Omega \to \Omega$ ($\tau^2 = \mathrm{id}$), strictly positive forward path distribution $P$ ($\sum_\omega P(\omega) = 1$), reversed path distribution $\tilde{P}(\omega) = P(\tau\omega)$, and antisymmetric currents $J(\tau\omega) = -J(\omega)$ with mean $\mu_J = \mathbb{E}_P[J]$, variance $V_J = \mathbb{E}_P[J^2] - \mu_J^2$, and entropy production $\Sigma = \mathrm{KL}(P \| \tilde{P})$:

1. Construct an exact analytic family of discrete-time counterexamples refuting the continuous-time Thermodynamic Uncertainty Relation $(V_J / \mu_J^2)\Sigma \ge 2$.
2. Establish the exact Vincze–Le Cam triangular-discrimination discrete TUR, identify its unique SNR-maximizing current, and prove the universal discrete linear second-moment TUR.
3. Prove the tightest possible fluctuation-theorem TUR (Timpanaro–Guarnieri–Goold–Landi) and the exponential Hasegawa–Van Vu discrete TUR directly from supporting-tangent concavity.
4. Prove the **multi-current orthogonal precision-sum saturation law** and the **dissipation-independent $1/(k-1)$ simultaneous-SNR impossibility barrier** for $k \ge 2$ $\mu_{\mathrm{sym}}$-orthogonal antisymmetric currents.

## Literature Context and Novelty Boundaries

- The continuous-time TUR (Barato and Seifert, *Phys. Rev. Lett.* **114** (2015), 158101; Gingrich et al., *Phys. Rev. Lett.* **116** (2016), 120601) fails in discrete time (Proesmans and Van den Broeck, *EPL* **119** (2017), 20001; Shiraishi, *J. Stat. Phys.* **185** (2021), 19).
- The fluctuation-theorem exponential TUR $\mu_J^2 / V_J \le (e^\Sigma - 1)/2$ (Hasegawa and Van Vu, *Phys. Rev. Lett.* **123** (2019), 110602) and the tighter $\sinh^2(g^{-1}(\Sigma))$ bound (Timpanaro, Guarnieri, Goold, and Landi, *Phys. Rev. Lett.* **123** (2019), 090604) are established benchmarks in stochastic thermodynamics.
- **What is genuinely new in this entry** (verified by literature search against multidimensional and discrete-time TUR work):
  1. **Theorem 17.6 (Multi-Current Orthogonal Precision-Sum & Dissipation-Independent $1/(k-1)$ Impossibility Barrier):** Whereas continuous-time multidimensional TURs ($\mathbf{J}^T \Xi^{-1} \mathbf{J} \le \Sigma/2$) permit unbounded simultaneous precision across $k$ orthogonal reaction channels as $\Sigma \to \infty$, we prove via Bessel's inequality in $L^2(\Omega, \mu_{\mathrm{sym}})$ against the optimal current $v(\omega) = \tanh(\sigma(\omega)/2)$ that **every** discrete-time trajectory ensemble satisfies
     $$\sum_{a=1}^k \frac{\mu_{J_a}^2}{V_{J_a} + \mu_{J_a}^2} \le \frac{1}{2}\Delta(P, \tilde{P}) \le \tanh^2(u_0) < 1,$$
     implying that $k \ge 2$ $\mu_{\mathrm{sym}}$-orthogonal currents can **never** simultaneously exceed $\mathrm{SNR}^2 = \frac{\tanh^2 u_0}{k - \tanh^2 u_0} < \frac{1}{k - 1}$, even in the infinite-dissipation limit $\Sigma \to \infty$.
  2. **Unified Elementary Supporting-Tangent Formalization:** Both the tight $\sinh^2(u_0)$ bound and the exponential bound $(e^\Sigma - 1)/2$ (via the exact scalar inequality $\ln\cosh(2u) \le 2u\tanh u$) are proved from scratch in Lean 4 without requiring inverse-function calculus.

## Main Theorems

### Theorem 17.1 (Universal 2-State Counterexample to Continuous-Time TUR)

For every $p \in (1/2, 1)$ on $\Omega = \mathrm{Bool}$ with $\tau = \mathrm{not}$ and $J(\mathrm{true}) = 1, J(\mathrm{false}) = -1$, letting $u = \frac{1}{2}\ln\frac{p}{1-p} > 0$:

$$\frac{V_J}{\mu_J^2}\,\Sigma = \frac{4 u}{\sinh(2 u)} < 2,$$

strictly refuting the continuous-time TUR at every non-equilibrium bias (at $p = 9/10$, $(V_J/\mu_J^2)\Sigma = \frac{9}{20}\ln 9 < 1 < 2$).

### Theorem 17.2 (Vincze–Le Cam Triangular-Discrimination TUR & Optimal Current)

For any $(\Omega, \tau, P, J)$ with $P > 0$ and $J(\tau\omega) = -J(\omega)$, letting $\Delta(P, \tilde{P}) = \sum_\omega \frac{(P(\omega) - P(\tau\omega))^2}{P(\omega) + P(\tau\omega)}$:

$$\mu_J^2 \le \frac{1}{2}\Delta(P, \tilde{P})\,(V_J + \mu_J^2),$$

saturated identically by the hyperbolic-tangent current $J^*(\omega) = \frac{P(\omega) - P(\tau\omega)}{P(\omega) + P(\tau\omega)} = \tanh(\sigma(\omega)/2)$, which satisfies $\mu_{J^*} = M_{2,J^*} = \frac{1}{2}\Delta(P, \tilde{P})$.

### Theorem 17.3 (Universal Discrete Linear Second-Moment TUR)

Because $\tanh^2 u \le u \tanh u$ for all $u \ge 0$,

$$\frac{1}{2}\Delta(P, \tilde{P}) \le \frac{\Sigma}{2}, \qquad \mu_J^2 \le \frac{\Sigma}{2}\,(V_J + \mu_J^2),$$

showing that adding $\mu_J^2$ to $V_J$ rescues the linear $\Sigma/2$ law unconditionally in discrete time.

### Theorem 17.4 (Tightest Fluctuation-Theorem TUR & Exact 2-State Saturation)

For any $u_0 \ge 0$ with $\Sigma \le 2 u_0 \tanh u_0$, the supporting-tangent inequality for the concave curve $2u\tanh u \mapsto \tanh^2 u$ yields

$$\frac{1}{2}\Delta(P, \tilde{P}) \le \tanh^2 u_0, \qquad \mu_J^2 \le \tanh^2 u_0\,(V_J + \mu_J^2), \qquad \mu_J^2 \le \sinh^2 u_0\,V_J,$$

saturated simultaneously by the 2-state jump $p = e^{u_0}/(e^{u_0} + e^{-u_0})$.

### Theorem 17.5 (Hasegawa–Van Vu Exponential TUR & Minimum Dissipation Law)

Via $\ln\cosh(2u) \le 2u\tanh u$ and $1 + 2\sinh^2 u = \cosh(2u)$,

$$\mu_J^2 \le \frac{e^{\Sigma} - 1}{2}\,V_J, \qquad \Sigma \ge \ln\!\left(1 + 2\frac{\mu_J^2}{V_J}\right) \quad (V_J > 0).$$

### Theorem 17.6 (Multi-Current Orthogonal Precision Saturation & $1/(k-1)$ Ceiling)

For $k$ antisymmetric currents $J_1, \dots, J_k$ pairwise orthogonal under $\mu_{\mathrm{sym}}(\omega) = \frac{P(\omega)+P(\tau\omega)}{2}$ with $M_{2,a} > 0$ and $\Sigma \le 2 u_0 \tanh u_0$:

$$\sum_{a=1}^k \frac{\mu_{J_a}^2}{V_{J_a} + \mu_{J_a}^2} \le \frac{1}{2}\Delta(P, \tilde{P}) \le \tanh^2 u_0 < 1.$$

Whenever $k \ge 2$ and every channel achieves $\mathrm{SNR}_a^2 = \mu_{J_a}^2 / V_{J_a} \ge s \ge 0$ (with $V_{J_a} > 0$),

$$s \le \frac{\tanh^2 u_0}{k - \tanh^2 u_0} < \frac{1}{k - 1},$$

an unconditional dissipation-independent ceiling approached arbitrarily closely by $k$ disjoint strongly biased binary channels.

## Verification

- Formal Lean 4.34.1 / Mathlib proofs: [`Formal.Physics.DiscreteTUR`](../../formal/Formal/Physics/DiscreteTUR.lean) (audited strictly against `[propext, Classical.choice, Quot.sound]` in [`FormalTests.Axioms`](../../formal/FormalTests/Axioms.lean)).
- Exact rational certificates and tests: [`solved/discrete_tur.py`](../../solved/discrete_tur.py) and [`tests/test_discrete_tur.py`](../../tests/test_discrete_tur.py).
