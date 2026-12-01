# Bregman Mirror Descent, Hoeffding MGF, Hedge Exponential Weights, and Curvature-Sharpened Submodular Greedy

## 1. Statement of the Problem

Online adversarial selection, entropic mirror descent, and greedy combinatorial optimization are governed by five exact non-asymptotic identities and bounds:

1. **Bregman Divergence Exact Three-Point Identity:** In any real inner product space, for any potential $\psi$ and gradient map $\nabla\psi$, the Bregman divergence $D_\psi(x, y) = \psi(x) - \psi(y) - \langle \nabla\psi(y), x - y\rangle$ satisfies
   $$D_\psi(x, y) + D_\psi(y, z) - D_\psi(x, z) = \langle \nabla\psi(z) - \nabla\psi(y), x - y\rangle.$$
2. **Hoeffding's Lemma for Bounded $[0, 1]$ Distributions:** For any finite probability distribution $p$ on values $x_i \in [0, 1]$ with mean $\mu = \sum_i p_i x_i$, for every $s \in \mathbb{R}$,
   $$\sum_{i=1}^K p_i\,e^{s(x_i - \mu)} \le e^{s^2 / 8}, \qquad \ln\Bigl(\sum_{i=1}^K p_i\,e^{s(x_i - \mu)}\Bigr) \le \frac{s^2}{8}.$$
3. **Freund–Schapire (1997) Hedge / Exponential-Weights Regret Bound:** Over $T$ rounds with $K \ge 1$ experts, bounded losses $\ell_{t,i} \in [0, 1]$, and learning rate $\eta > 0$, exponential weights $p_{t,i} \propto \exp(-\eta \sum_{s < t} \ell_{s,i})$ guarantee for every expert $i^*$,
   $$\sum_{t=0}^{T-1} \sum_{i=1}^K p_{t,i}\ell_{t,i} - \sum_{t=0}^{T-1} \ell_{t,i^*} \le \frac{\ln K}{\eta} + \frac{\eta T}{8}.$$
4. **KL Mirror-Descent Gibbs Step Exact Optimality:** Minimizing $\langle g, p\rangle + \frac{1}{\eta} D_{\mathrm{KL}}(p \| q)$ over positive simplex distributions $p$ ($\eta > 0$) satisfies the exact identity
   $$\langle g, p\rangle + \frac{1}{\eta} D_{\mathrm{KL}}(p \| q) = -\frac{1}{\eta}\ln Z + \frac{1}{\eta} D_{\mathrm{KL}}(p \| p^*), \qquad D_{\mathrm{KL}}(p \| p^*) \ge 0,$$
   where $Z = \sum_i q_i e^{-\eta g_i}$ and $p^*_i = q_i e^{-\eta g_i} / Z$.
5. **Conforti–Cornuéjols (1984) Curvature-Sharpened Submodular Greedy Bound:** For budget $k \ge 1$, total curvature $c \in (0, 1]$, and greedy trajectory $g_0 = 0$ satisfying $g_{t+1} - g_t \ge \frac{1}{k}(\mathrm{OPT} - c\,g_t)$ for $t < k$,
   $$g_k \ge \frac{1 - (1 - c/k)^k}{c}\,\mathrm{OPT} \ge \frac{1 - e^{-c}}{c}\,\mathrm{OPT}.$$

## 2. Proofs

Theorem 1 expands $x - z = (x - y) + (y - z)$ in the inner product. Theorem 2 applies convexity of $e^{s x}$ on $[0, 1]$ to bound the MGF by $e^{-s\mu}(1 - \mu + \mu e^s)$ and proves $f(s) = -s\mu + \ln(1 - \mu + \mu e^s) - s^2/8 \le 0$ via exact first and second derivatives: $f(0) = f'(0) = 0$ and $f''(s) = p(s)(1 - p(s)) - 1/4 \le 0$. Theorem 3 telescopes $\ln(W_{t+1}/W_t) \le -\eta \mu_t + \eta^2 / 8$ using Theorem 2 and compares against $\ln W_T \ge -\eta L_{T,i^*}$. Theorem 4 substitutes $p^*_i = q_i e^{-\eta g_i}/Z$ into $\ln(p_i / p^*_i)$ and applies Gibbs' inequality. Theorem 5 proves inductively $\mathrm{OPT} - c\,g_t \le (1 - c/k)^t \mathrm{OPT}$ and uses $1 - c/k \le e^{-c/k}$.

## 3. Literature Context

Exponential weights and the Hedge algorithm were introduced by Freund and Schapire (1997, *J. Comput. Syst. Sci.* 55(1):119–139, [doi:10.1006/jcss.1997.1504](https://doi.org/10.1006/jcss.1997.1504)). Curvature-dependent greedy submodular guarantees $(1 - e^{-c})/c$ were proved by Conforti and Cornuéjols (1984, *Discrete Appl. Math.* 7(3):251–274, [doi:10.1016/0166-218X(84)90003-9](https://doi.org/10.1016/0166-218X(84)90003-9)).
