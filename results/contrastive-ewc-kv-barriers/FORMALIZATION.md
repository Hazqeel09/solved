# Formalization: `contrastive-ewc-kv-barriers`

Module: [ContrastiveInfo.lean](../../formal/Formal/Stats/ContrastiveInfo.lean), namespace `Formal.Stats.ContrastiveInfo`; imports `Formal.Stats.Divergence`. Toolchain Lean 4 / Mathlib as pinned in `formal/`.

| PROOF.md result | Lean theorem | Exact content |
|---|---|---|
| 1 | `Formal.Stats.ContrastiveInfo.infonce_lower_bound` | `1 <= K`, `P >= 0`, `sum_x sum_y P = 1`, `0 < pX P x`, `0 < pY P y`, any `f`: `log K - infoNCE P f <= mi P`. |
| 2 | `Formal.Stats.ContrastiveInfo.infoNCE_nonneg` | `1 <= K`, `P >= 0`: `0 <= infoNCE P f`. |
| 3 | `Formal.Stats.ContrastiveInfo.infoNCE_const_critic` | `1 <= K`, `sum P = 1`: `infoNCE P (fun _ _ => c) = log K`. |
| 4 | `Formal.Stats.ContrastiveInfo.infonce_sample_loss_basic` | `L = log (sum_j exp (s j - s i0))`: `0 <= L`, `log K - L <= log K`, tied logits give `L = log K`. |
| 5 | `Formal.Stats.ContrastiveInfo.align_unif_decomp` | real inner product space, `‖u‖ = ‖v‖ = 1`, `0 < tau`: `-inner u v / tau = (‖u-v‖^2 - 2)/(2 tau)`. |
| 6 | `Formal.Stats.ContrastiveInfo.ewc_quadratic_minimizer` | `0<h2`, `0<F`: `J th = Jmin + ((h2+F)/2)(th - thStar)^2`, `Jmin <= J th`, `th1 != th2 -> 0 < Jmin`, `J th = Jmin -> th = thStar`. |
| 7 | `Formal.Stats.ContrastiveInfo.kv_cache_logit_err` | `0 < d`, `‖k - kHat‖ <= eps`: `|<q,k>/sqrt d - <q,kHat>/sqrt d| <= ‖q‖ eps / sqrt d`. |
| 8 | `Formal.Stats.ContrastiveInfo.attn_sink_floor` | `sum a = 1`, `sum_{i != s} a i <= 1 - m`: `m <= a s`. |

Definitions: `pX`, `pY`, `mi`, `negW`, `slotProb`, `critSoftmax`, `infoNCE` (slot-averaged, as in PROOF.md Setting). Helper lemmas: `sum_slot_marginal`, `sum_pi_prod`, `slotProb_eq`, `sum_slotProb`, `sum_refProb`, `sum_slotProb_log_ratio`, `sum_mul_log_div_le`, `sum_mul_log_le_posterior`, `slot_term_identity`, `total_gibbs`.

## Modelling assumptions taken as hypotheses

* The sampling model (one positive in slot `k`, `K-1` negatives i.i.d. from `P_Y`) is encoded in the definition of `slotProb`.
* Strictly positive marginals `pX`, `pY` (Result 1); `infonce_lower_bound` takes them as hypotheses.

## Not formalized

Asymptotics in `K`, optimal-critic existence/attainment, continuous variables, stochastic estimators, alignment-uniformity as an objective, EWC beyond the scalar quadratic, any Pareto-front statement. The removed `infonce_logk_cap` stated `log K - L <= log K` (equivalent to `L >= 0`) and is replaced by `infonce_sample_loss_basic` (elementary) and `infonce_lower_bound` (the actual bound); `ewc_pareto_opt` is renamed `ewc_quadratic_minimizer` with uniqueness added.

## Trust

Kernel-checked; no `sorry`, `axiom` or `native_decide`. Axioms are audited in the generated `formal/FormalTests/Axioms.lean` (integrator regenerates it).
