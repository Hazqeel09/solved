# Formal statement correspondence

All main claims of [PROOF.md](PROOF.md) are formalized in the Lean 4.34.1 / Mathlib project
`formal/` in [`formal/Formal/Stats/Divergence.lean`](../../formal/Formal/Stats/Divergence.lean) and
[`formal/Formal/Stats/Certification.lean`](../../formal/Formal/Stats/Certification.lean).

| Mathematical object or theorem | Lean definition or theorem |
|---|---|
| Total variation $\mathrm{TV}(P, Q)$ and KL divergence $\mathrm{KL}(P \| Q)$ on finite types | `Solved.Stats.finTV`, `Solved.Stats.finKL` ([`Divergence.lean`](../../formal/Formal/Stats/Divergence.lean)) |
| Binary KL divergence $\mathrm{kl}(a \| b)$ and $n$-fold i.i.d. Bernoulli law | `Solved.Stats.binKL`, `Solved.Stats.iidLaw`, `Solved.Stats.bernPMF` |
| Le Cam's two-point inequality, Gibbs' inequality, log-sum inequality, data processing inequality, tensorization | `le_cam_two_point`, `finKL_nonneg`, `log_sum_ineq`, `binKL_le_finKL`, `finKL_iid` |
| Binary Pinsker inequality $2(a-b)^2 \le \mathrm{kl}(a \| b)$ for $a\in[0,1]$, $b\in(0,1)$ | `Solved.Stats.two_mul_sq_le_binKL` |
| Finite Pinsker inequality $2\,\mathrm{TV}(P,Q)^2 \le \mathrm{KL}(P \| Q)$ | `Solved.Stats.two_mul_finTV_sq_le_finKL` |
| Sharp Bretagnolle–Huber inequality $e^{-\mathrm{KL}(P\|Q)} \le 1 - \mathrm{TV}(P,Q)^2$ | `Solved.Stats.exp_neg_finKL_le_one_sub_finTV_sq` |
| Its logarithmic form $-\ln(1-\mathrm{TV}(P,Q)^2) \le \mathrm{KL}(P \| Q)$ when $\mathrm{TV}(P,Q)<1$ | `Solved.Stats.neg_log_one_sub_finTV_sq_le_finKL` |
| Minimal zero-violation sample size $n^\ast(\alpha, \delta) = \lceil \ln\delta / \ln(1 - \alpha) \rceil$ | `Solved.Stats.Certification.minTrials` ([`Certification.lean`](../../formal/Formal/Stats/Certification.lean)) |
| Theorem 1: $(1 - \alpha)^n \le \delta \iff \ln\delta / \ln(1 - \alpha) \le n$ | `Solved.Stats.Certification.zero_violation_iff` |
| Theorem 1 & Proposition 2: admissibility and strict minimality of $n^\ast(\alpha, \delta)$ | `Solved.Stats.Certification.minTrials_spec` |
| Theorem 3a: Pinsker lower bound $2(1 - 2\delta)^2 \le n\,\mathrm{kl}(p_1 \| p_2)$ for every randomized test | `Solved.Stats.Certification.detection_lower_bound_pinsker` |
| Theorem 3b: Bretagnolle–Huber lower bound $\ln(1/(4\delta(1-\delta))) \le n\,\mathrm{kl}(p_1 \| p_2)$ for every randomized test | `Solved.Stats.Certification.detection_lower_bound_bh` |
| Theorem 4a: $\ln(1-2\alpha)/\ln(1-\alpha) > 2$, $(1-2\alpha)^{n^\ast} < \delta^2$, and separation $< \delta$ | `Solved.Stats.Certification.log_ratio_doubled_gt_two`, `Solved.Stats.Certification.zero_violation_doubled_lt_sq` |
| Theorem 4b: halved-rate certification ceiling $(1 - \alpha/2)^{n^\ast} \le \delta^{\ln(3/4)/\ln(1/2)} < \delta^{2/5}$ | `Solved.Stats.Certification.zero_violation_halved_le` |

Every registered theorem is checked by `#guard_msgs` in
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) to depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit`, or
`native_decide`.

**Outside this formalization.** Floating-point decimal values in the worked table (checked
separately in Python) and any claims of priority or downstream application.
