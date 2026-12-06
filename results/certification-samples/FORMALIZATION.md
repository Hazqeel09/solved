# Formalization: certification-samples

- Lean modules: [`formal/Formal/Stats/Certification.lean`](../../formal/Formal/Stats/Certification.lean)
  (namespace `Solved.Stats.Certification`) and
  [`formal/Formal/Stats/Divergence.lean`](../../formal/Formal/Stats/Divergence.lean)
  (namespace `Solved.Stats`).
- Toolchain: Lean 4.34.1 with Mathlib (pinned in `formal/lake-manifest.json`).
- Status: `complete` for Results 1-4 of PROOF.md.

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1(a) | `Solved.Stats.Certification.zero_violation_sup` | for `alpha < 1`, every `n`: `(1-alpha)^n` is the greatest element of `{ iidLaw n (bernPMF p) (fun _ => false) \| alpha <= p <= 1 }` |
| 1(a) | `Solved.Stats.Certification.zero_violation_prob_eq` | `iidLaw n (bernPMF p) (fun _ => false) = (1-p)^n` for all real `p` |
| 1(b) | `Solved.Stats.Certification.zero_violation_iff` | `0<alpha<1`, `0<delta`: `(1-alpha)^n <= delta <-> log delta / log (1-alpha) <= n` |
| 1(c) | `Solved.Stats.Certification.minTrials_spec` | `minTrials alpha delta = ceil(log delta / log(1-alpha))` satisfies `(1-alpha)^n <= delta` and every `m < n` has `delta < (1-alpha)^m` |
| 2 | `Solved.Stats.Certification.zero_violation_minimal_sample` | `0<alpha<1`, `0<delta<1`, `n = minTrials alpha delta`: every `p in [alpha,1]` has zero-violation probability `<= delta` at `n`; every `m < n` has some `p in [alpha,1]` with probability `> delta` |
| 3 | `Solved.Stats.Certification.detection_lower_bound_pinsker` | `p1,p2 in (0,1)`, `delta <= 1/2`, `phi in [0,1]` with `sum (1-phi) P1 + sum phi P2 <= 2 delta` (on `iidLaw` of `bernPMF`): `2(1-2 delta)^2 <= n * binKL p1 p2` |
| 3 | `Solved.Stats.Certification.detection_lower_bound_bh` | same with `0 < delta < 1/2`: `log(1/(4 delta (1-delta))) <= n * binKL p1 p2` |
| 4(a) | `Solved.Stats.Certification.log_ratio_doubled_gt_two` | `0<alpha<1/2`: `2 < log(1-2alpha)/log(1-alpha)` |
| 4(a) | `Solved.Stats.Certification.zero_violation_doubled_lt_sq` | `0<alpha<1/2`, `0<delta<1`: `(1-2alpha)^n < delta^2` and `abs((1-alpha)^n - (1-2alpha)^n) < delta` at `n = minTrials alpha delta` |
| 4(b) | `Solved.Stats.Certification.zero_violation_halved_le` | `0<alpha<=1/2`, `0<delta<1`: `(1-alpha/2)^n <= delta^(log(3/4)/log(1/2)) < delta^(2/5)` at `n = minTrials alpha delta` |

Supporting results in `Divergence.lean` used by Result 3 (all in `Solved.Stats`):
`le_cam_two_point`, `finKL_nonneg` (Gibbs), `log_sum_ineq`, `binKL_le_finKL` (data processing),
`finKL_iid` (tensorization), `two_mul_sq_le_binKL` (binary Pinsker),
`two_mul_finTV_sq_le_finKL` (Pinsker), `exp_neg_finKL_le_one_sub_finTV_sq`
(`exp(-KL) <= 1 - TV^2`), `neg_log_one_sub_finTV_sq_le_finKL`.

## Modelling assumptions taken as hypotheses

None beyond the stated parameter ranges. The i.i.d. Bernoulli model is the definition of
`iidLaw n (bernPMF p)`; tests `phi` are `[0,1]`-valued functions on `Fin n -> Bool`.

## Not formalized

- Numerical worked values (Python only).
- That the detection bounds are not sharp / that no better test exists: not claimed.

## Trust

Kernel-checked Lean. The axiom audit is the generated file
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
