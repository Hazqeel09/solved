# Formal statement correspondence

All five theorems and their sharpness witnesses in [PROOF.md](PROOF.md) are formalized in the
Lean 4.34.1 / Mathlib project `formal/` in
[`formal/Formal/Stats/RankingEnvelopes.lean`](../../formal/Formal/Stats/RankingEnvelopes.lean).

| Mathematical object or theorem | Lean definition or theorem |
|---|---|
| Discrete Mann–Whitney AUC with $\tfrac{1}{2}$ tie credit | `Solved.Stats.Ranking.finAUC`, `mwKernel` |
| Theorem 1a: discrete sharp ROC-AUC ceiling $\mathrm{AUC}(P, Q, s) \le \tfrac{1}{2} + \delta - \tfrac{\delta^2}{2}$ | `Solved.Stats.Ranking.finAUC_le_tv_ceiling` |
| Theorem 1b: 3-point attainment witness on `Fin 3` | `Solved.Stats.Ranking.finAUC_ceiling_attained` |
| Extremal curves $t_{\min}(r) = \max(0, r - \delta)$ and $t_{\mathrm{lin}}(r) = (1 - \delta)r$, and continuous ROC-AUC | `tMin`, `tLin`, `rocAUC` |
| Theorem 2a: continuous ROC-AUC upper bound and attainment at $t_{\min}$ | `Solved.Stats.Ranking.rocAUC_le_ceiling`, `Solved.Stats.Ranking.rocAUC_tMin` |
| Theorem 2b: continuous ROC-AUC lower bound $\tfrac{1+\delta}{2}$ on convex curves and attainment at $t_{\mathrm{lin}}$ | `Solved.Stats.Ranking.rocAUC_ge_lower`, `Solved.Stats.Ranking.rocAUC_tLin` |
| Precision-recall curve $\mathrm{PR\text{-}AUC}(\pi, t)$ and closed-form bounds $\Phi_{\max}, \Phi_{\min}$ | `prec`, `prAUC`, `prAUCMax`, `prAUCMin` |
| Theorem 3a: sharp PR-AUC upper bound $\Phi_{\max}(\pi, \delta)$ and attainment at $t_{\min}$ | `Solved.Stats.Ranking.prAUC_le_max`, `Solved.Stats.Ranking.prAUC_tMin` |
| Secant-integral lemma $\int_0^1 (t(r)/r)\,dr \le 1 - \delta$ for convex FPR curves | `Solved.Stats.Ranking.secant_integral_le` |
| Theorem 3b: sharp PR-AUC lower bound $\Phi_{\min}(\pi, \delta) = \frac{\pi}{1 - (1-\pi)\delta}$ and attainment at $t_{\mathrm{lin}}$ | `Solved.Stats.Ranking.prAUC_ge_min`, `Solved.Stats.Ranking.prAUC_tLin` |
| Theorem 4: sharp Top-$\chi$ Enrichment Factor ceiling $\min(1/\chi, 1/\pi, 1 + (1-\pi)\delta/\chi)$ and attainment | `Solved.Stats.Ranking.ef_le_max`, `Solved.Stats.Ranking.ef_max_attained` |
| Population Boltzmann recall, $\mathrm{BEDROC}(\alpha)$, and closed-form ceiling $\mathrm{BEDROC}_{\max}$ | `rMax`, `boltzRecall`, `boltzMax`, `popBEDROC`, `bedrocMax` |
| Theorem 5a: exact evaluation at $R_{\max}$ and sharp population $\mathrm{BEDROC}(\alpha)$ ceiling | `Solved.Stats.Ranking.boltzRecall_rMax_eq`, `Solved.Stats.Ranking.popBEDROC_le_max`, `Solved.Stats.Ranking.popBEDROC_rMax_eq` |
| Theorem 5b: convergence $\lim_{\alpha \to 0^+} \mathrm{BEDROC}_{\max}(\alpha, \pi, \delta) = \tfrac{1}{2} + \delta - \tfrac{\delta^2}{2}$ | `Solved.Stats.Ranking.bedrocMax_tendsto_rocAUC_ceiling` |

Every registered theorem is checked by `#guard_msgs` in
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) to depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit`, or
`native_decide`.

**Outside this formalization.** Decimal table entries (verified in Python) and priority/novelty
claims.
