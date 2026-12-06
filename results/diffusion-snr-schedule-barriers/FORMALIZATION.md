# Formalization: `diffusion-snr-schedule-barriers`

Module: `formal/Formal/Physics/DiffusionSNR.lean`, namespace `Formal.Physics.DiffusionSNR`. Lean 4.34.1, Mathlib (pinned in `formal/lake-manifest.json`). Status: `supporting-lemmas` (the I-MMSE theorem is not formalized).

| PROOF.md result | Lean theorem | Content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Physics.DiffusionSNR.vp_ve_log_snr_monotone` | `0 < a1 < a2 < 1`: `SNR a1 > 0`, `SNR` and `log SNR` strictly increase, `sig (logSNR a1) = a1`, `logSNR (sig l) = l`. |
| 2 | `Formal.Physics.DiffusionSNR.tweedie_gaussian_score` | `K > 0`, `w i > 0`, `sigma > 0`: `p x > 0`, `sum q = 1`, `HasDerivAt p dp x`, `dp / p x = (sum q mu - x)/sigma^2`. |
| 3 | `Formal.Physics.DiffusionSNR.gaussian_mmse_snr_bound` | `v > 0`, `0 < s1 < s2`: `0 < mmse s1 < v`, `mmse s1 < 1/s1`, `mmse s2 < mmse s1`. |
| 4 | `Formal.Physics.DiffusionSNR.gaussian_channel_linear_mmse` | `X, N` in L2, `IndepFun X N`, `E N = 0`, `E X^2 = v > 0`, `E N^2 = 1`: `risk c = (1 - c g)^2 v + c^2` for all `c`; `risk c* = v/(1+g^2 v)`; `risk c* <= risk c`. |
| 5 | `Formal.Physics.DiffusionSNR.gaussian_rate_deriv_half_wiener` | `v > 0`, `s >= 0`: `HasDerivAt (fun t => 1/2 * log (1 + v t)) (1/2 * (v/(1+v s))) s`. |
| 6 | `Formal.Physics.DiffusionSNR.schedule_discretize_err` | `K > 0`: variance decomposition, floor `Lambda^2/K`, and `sum Delta^2 = Lambda^2/K <-> forall k, Delta k = Lambda/K`. |

Renamed: `immse_gaussian_capacity` (removed) is now `gaussian_rate_deriv_half_wiener`; `gaussian_channel_linear_mmse` is new.

## Modelling assumptions taken as hypotheses

- Result 4: second moments `E X^2 = v`, `E N^2 = 1`, `E N = 0`, independence.
- Result 5: `(1/2) ln(1 + v t)` is *used as* the Gaussian rate; no hypothesis encodes it because the theorem is only about the derivative of this function.

## Not formalized

- The I-MMSE theorem (Guo-Shamai-Verdu 2005), in general or for a Gaussian input with `I` and `mmse` derived from the channel.
- Optimality of the linear estimator for Gaussian `X` (conditional mean).
- Link of the quadratic discretization cost to sampler error.

## Trust

Kernel-checked; axiom audit in the generated `formal/FormalTests/Axioms.lean`.
