# Formalization: `sagawa-ueda-carnot-thermo`

Module: [InfoThermo.lean](../../formal/Formal/Physics/InfoThermo.lean), namespace `Formal.Physics.InfoThermo`; imports `Formal.Stats.Divergence` and `Formal.Stats.ContrastiveInfo`. Toolchain Lean 4 / Mathlib as pinned in `formal/`.

| PROOF.md result | Lean theorem | Exact content |
|---|---|---|
| 1 | `Formal.Physics.InfoThermo.carnot_clausius_cap` | `0<TC<TH`, `0<QH`, `QH/TH <= QC/TC` imply `0<1-TC/TH<1`, `(QH-QC)/QH <= 1-TC/TH`, and equality iff `QH/TH = QC/TC`. |
| 2 | `Formal.Physics.InfoThermo.curzon_ahlborn_maxp` | for `0<TC<TH`, `K>0`, `x>0` and `P` the reduced power: `P x <= P x*`, `P x = P x* -> x = x*`, `P x* = (K/2)(sqrt TH - sqrt TC)^2`, `0 < 1-x* < 1-TC/TH`. |
| 3 | `Formal.Physics.InfoThermo.landauer_protocol_work` | `X` finite nonempty, `kT>0`, `p` a probability vector, `p'` positive probability vector: `landauerWork = neqFree p' - neqFree p + kT * finKL p p'` and `neqFree p' - neqFree p <= landauerWork`. |
| 4 | `Formal.Physics.InfoThermo.landauer_bit_protocol` | `X = Bool`, `H = 0`, `p = (1/2,1/2)`, `p' = (eps,1-eps)`, `0<eps<1`: work `= kT (eps-1/2)(log eps - log(1-eps))` and `>= kT (log 2 + eps log eps + (1-eps) log(1-eps))`. |
| 5 | `Formal.Physics.InfoThermo.feedback_work_le` | `X, Y` finite, `X` nonempty, `kT>0`, `P >= 0`: `meanFeedbackWork <= kT (mutualInfo P + finKL (margX P) (gibbs kT H0))`. |
| 6 | `Formal.Physics.InfoThermo.feedback_work_le_mutualInfo` | additionally `margX P = gibbs kT H0` pointwise: `meanFeedbackWork <= kT * mutualInfo P`. |
| 7 | `Formal.Physics.InfoThermo.feedback_work_eq_mutualInfo_matched` | additionally `P x y = margY P y * gibbs kT (Hy y) x`: `meanFeedbackWork = kT * mutualInfo P`. |
| 8 | `Formal.Physics.InfoThermo.feedback_work_eq_mutualInfo_positive` | `X, Y` finite nonempty, `kT>0`, `P x y > 0`, `sum P = 1`: with `H0 = -kT log (margX P)`, `Hy y x = -kT log (P x y / margY P y)`, `meanFeedbackWork = kT * mutualInfo P`. |

Helper lemmas: `Formal.Stats.ContrastiveInfo.sum_mul_log_div_le` (the module imports `Formal.Stats.ContrastiveInfo`), `gibbs_pos`, `gibbs_sum`, `kT_mul_log_gibbs`, `gibbs_neg_kT_log` (Gibbs state of `-kT log p'` is `p'`), `feedbackWork_eq_log`, `mutualInfo_eq`, `sum_log_gibbs_le`.

## Modelling assumptions taken as hypotheses

* The work of a quench, of relaxation and of a quasi-static change is defined as in PROOF.md (`quenchWork`, `landauerWork`, `feedbackWork` encode the protocol; they are not derived from a dynamics).
* Clausius inequality (Result 1) is a hypothesis; the reduced Curzon-Ahlborn power is a definition.
* Positive marginals/targets where stated (Result 3 needs `p' > 0`).

## Not formalized

Universal Landauer principle, universal Sagawa-Ueda theorem and fluctuation relation, exact erasure to a pure state (`eps -> 0`), Maxwell-demon closed cycle (removed; it assumed both bounds), endoreversible derivation of the power function, quantum feedback. The removed theorems `landauer_erasure_lb` (positivity), `sagawa_ueda_work_cap` (assumed its conclusion) and `maxwell_demon_cycle` (linear arithmetic on hypotheses) have no replacement under those names.

## Trust

Kernel-checked; no `sorry`, `axiom` or `native_decide`. Axioms are audited in the generated `formal/FormalTests/Axioms.lean` (integrator regenerates it).
