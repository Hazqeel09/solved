# Online e-LOND Arbitrary-Dependence FDR, Amdahl and Roofline Ceilings, and Successive Halving Budgets

## 1. Statement of the Problem

Sequential online hypothesis testing and compute-budgeted architecture/model search are governed by five sharp non-asymptotic bounds:

1. **Online e-LOND Arbitrary-Dependence FDR Control:** Consider a stream of $T$ online tests with nonnegative weights $\gamma_t \ge 0$ ($\sum_{t=1}^T \gamma_t \le 1$) and significance level $\alpha > 0$. At step $t$, let $R_{t-1}$ be the cumulative discoveries prior to $t$, set the threshold $\alpha_t = \alpha \gamma_t (R_{t-1} + 1)$, and reject $H_t$ if $E_t \ge 1/\alpha_t$ (so $D_t = \mathbf{1}\{E_t \ge 1/\alpha_t\}$). On every realization of any dependence structure, the false discovery proportion obeys the exact deterministic inequality
   $$\frac{\sum_{t \in \mathcal{H}_0} D_t}{\max(R_T, 1)} \le \alpha \sum_{t \in \mathcal{H}_0} \gamma_t E_t,$$
   and hence if $\mathbb{E}[E_t] \le 1$ for all $t \in \mathcal{H}_0$, taking expectations yields $\mathrm{FDR} \le \alpha \sum_{t \in \mathcal{H}_0} \gamma_t \le \alpha$ under arbitrary dependence.
2. **Strict Dominance of e-LOND over Online Bonferroni:** Whenever $R_{t-1} \ge 0$, the e-LOND rejection threshold $1/(\alpha \gamma_t (R_{t-1} + 1))$ is never stricter than the online Bonferroni threshold $1/(\alpha \gamma_t)$, and is strictly smaller whenever $R_{t-1} \ge 1$, giving an exact $(R_{t-1} + 1)$-fold threshold relaxation per prior discovery.
3. **Amdahl's Law Speedup Ceiling:** For a workload with serial fraction $s \in (0, 1]$ and parallel fraction $1 - s$ accelerated by factor $p \ge 1$, the end-to-end speedup $S(s, p) = 1/(s + (1 - s)/p)$ satisfies $1 \le S(s, p) < 1/s$ (with $S(s, p) \le p$) and is strictly bounded below $1/s$ for every finite $p$ whenever $s < 1$.
4. **Roofline Latency Floor & Ridge-Point Phase Transition:** On hardware with peak compute throughput $P > 0$ and memory bandwidth $B > 0$, any kernel performing $W > 0$ operations and transferring $Q > 0$ bytes obeys the latency floor $T \ge \max(W/P, Q/B)$, with attained throughput $W/T \le \min(P, (W/Q) B)$ transitioning sharply at the arithmetic-intensity ridge point $I^* = P/B$.
5. **Successive Halving / Hyperband Budget Conservation:** Across $R$ halving rounds starting from $n_0$ candidates with elimination factor $\eta \ge 2$ and per-round per-candidate resource $r_k = r_0 \eta^k$, maintaining $n_k \le n_0 / \eta^k$ candidates keeps every round's cost bounded by $n_0 r_0$, yielding total resource budget $\le R \cdot n_0 r_0$ while promoting survivors to horizon $r_0 \eta^{R-1}$.

## 2. Proofs

Theorem 1 notes that for each rejected null $t \in \mathcal{H}_0$ ($D_t = 1$), $E_t \ge 1/(\alpha \gamma_t (R_{t-1} + 1))$ implies $D_t \le \alpha \gamma_t (R_{t-1} + 1) E_t \le \alpha \gamma_t \max(R_T, 1) E_t$ since $R_{t-1} + 1 \le R_t \le R_T$ whenever $D_t = 1$; summing over $\mathcal{H}_0$ and dividing by $\max(R_T, 1) \ge 1$ gives the deterministic pathwise bound, and linearity of finite expectation yields $\mathrm{FDR} \le \alpha$. Theorem 2 follows directly from $R_{t-1} + 1 \ge 1$ (strict for $R_{t-1} \ge 1$). Theorem 3 uses $s + (1 - s)/p > s$ for $s < 1, p > 0$ and $s + (1 - s)/p \le 1$ for $p \ge 1$. Theorem 4 divides $W$ by $T \ge W/P$ and $T \ge Q/B$ and compares $P$ against $(W/Q)B$ at $W/Q = P/B$. Theorem 5 multiplies $n_k \le n_0/\eta^k$ by $r_0 \eta^k$ to get $n_k r_k \le n_0 r_0$ in every round and sums over $k = 0, \dots, R-1$.

## 3. Literature Context

Online FDR control under arbitrary dependence via e-LOND was introduced by Xu and Ramdas (2024, *AISTATS 2024*, [https://arxiv.org/abs/2311.06412](https://arxiv.org/abs/2311.06412)). The Roofline visual performance model and ridge-point characterization were introduced by Williams, Waterman, and Patterson (2009, *Communications of the ACM* 52(4):65–76, [doi:10.1145/1498765.1498785](https://doi.org/10.1145/1498765.1498785)).
