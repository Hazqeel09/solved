# Elementary bounds: Amdahl's law, Roofline algebra, successive-halving budgets

These are elementary algebraic facts (split out of the former `online-elond-barriers` entry); they are not statistics and not new.

## Setting

- **Amdahl.** Accelerated fraction $p$, acceleration factor $k$, $S(p,k) = 1/(1 - p + p/k)$.
- **Roofline (modelling assumption).** Work $F \ge 0$, traffic $B > 0$, peak compute $P > 0$, bandwidth $\beta > 0$. The Roofline model *assumes* the run time satisfies $T \ge F/P$ and $T \ge B/\beta$; $T_{\min} := \max(F/P, B/\beta)$ is a **definition**. Nothing here derives the model from hardware.
- **Successive halving.** Rounds $r = 0..R-1$, per-candidate budget $b_0\eta^r$ in round $r$, candidate counts $n_r$ with $n_r\eta^r \le N_0$ (a hypothesis, not derived from a halving rule).

## Results

1. (Amdahl 1967.) For $0 \le p < 1$ and $1 \le k_1 \le k_2$: $1 \le S(p,k_1) \le S(p,k_2)$ and, if $p > 0$, $S(p,k_2) < 1/(1-p)$. Lean: `Formal.Stats.ComputeScaling.amdahl_speedup_ceiling`. For $0\le p\le 1$ and $k \ge 1$: $S(p,k) \le k$. Lean: `amdahl_speedup_le_factor`. The ceiling $1/(1-p)$ is a strict upper bound; it is not claimed to be a supremum.
2. (Williams–Waterman–Patterson 2009, the Roofline model.) With $T_{\min}$ defined as above: if $F/B \le P/\beta$ then $T_{\min} = B/\beta$ and $F/T_{\min} = (F/B)\beta$; if $P/\beta \le F/B$ then $T_{\min} = F/P$ and, for $F > 0$, $F/T_{\min} = P$. Lean: `roofline_latency_floor`. Under the model assumption, any $T > 0$ with $T \ge F/P$ and $T \ge B/\beta$ has $F/T \le \min(P, (F/B)\beta)$. Lean: `roofline_throughput_bound`.
3. (Budget accounting behind Successive Halving, Karnin–Koren–Somekh 2013 and Jamieson–Talwalkar 2016, and Hyperband, Li et al., JMLR 18 (2018).) For any real $\eta$, $b_0 \ge 0$ and $n_r\eta^r \le N_0$ ($r < R$): $\sum_{r<R}n_r\,b_0\eta^r \le R\,N_0\,b_0$. Lean: `successive_halving_budget_eta` (the case $\eta = 2$ is `successive_halving_budget`). If $\eta > 0$ and $n_r = N_0/\eta^r$ the sum equals $R N_0 b_0$ exactly. Lean: `successive_halving_budget_tight`. No survival, regret or best-arm guarantee is proved.

## Proofs

1. $1 - p + p/k \in (0,1]$ and is nonincreasing in $k$; $1 - p + p/k > 1-p$ if $p > 0$. For $S \le k$: $k(1 - p + p/k) = k(1-p) + p \ge 1$ because $(k-1)(1-p) \ge 0$.
2. Case analysis of $\max$ and field arithmetic; the throughput bound uses $F \le PT$ and $F \le (F/B)\beta T$ (from $B \le \beta T$).
3. Multiply $n_r\eta^r \le N_0$ by $b_0 \ge 0$ and sum $R$ terms; in the tight case $(N_0/\eta^r)\,b_0\eta^r = N_0b_0$ (needs $\eta^r \ne 0$).

## Novelty and prior work

**Known.** Results are the classical Amdahl (1967) and Roofline (2009) statements, and elementary budget accounting. No claim of new mathematics; no novelty search was run.

## Verification

- Lean: `formal/Formal/Stats/ComputeScaling.lean`, see FORMALIZATION.md.
- Python (`solved/compute_scaling.py`, `tests/test_compute_scaling.py`, exact `Fraction`): a direct makespan simulation of a parallel job reproducing $S$ and confirming $S \le k$, $S < 1/(1-p)$, $S=1$ at $p=0$, monotonicity in $k$; randomised parameters with throughput $F/T_{\min}$ equal to the ceiling and strictly below it for slower runs, the ridge-point case, $F = 0$; exact halving schedules $n_k = \lfloor n_0/\eta^k\rfloor$ (tight when divisible, slack otherwise); invalid inputs.

## Scope and limitations

- The Roofline floor is the model's assumption, not derived. Amdahl: the standard model, no overheads. Halving: budget accounting only; no claim that halving finds good arms.

## References

- G. M. Amdahl, "Validity of the single processor approach to achieving large scale computing capabilities", AFIPS 1967, doi:10.1145/1465482.1465560.
- S. Williams, A. Waterman, D. Patterson, "Roofline: an insightful visual performance model for multicore architectures", CACM 52(4) (2009) 65–76, doi:10.1145/1498765.1498785.
- Z. Karnin, T. Koren, O. Somekh, "Almost optimal exploration in multi-armed bandits", ICML 2013 (PMLR 28), https://proceedings.mlr.press/v28/karnin13.html.
- K. Jamieson, A. Talwalkar, "Non-stochastic best arm identification and hyperparameter optimization", arXiv:1502.07943.
- L. Li, K. Jamieson, G. DeSalvo, A. Rostamizadeh, A. Talwalkar, "Hyperband: a novel bandit-based approach to hyperparameter optimization", JMLR 18(185) (2018), arXiv:1603.06560.
