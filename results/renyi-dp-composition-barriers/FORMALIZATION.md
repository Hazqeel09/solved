# Formalization: renyi-dp-composition-barriers

- Lean module: [`formal/Formal/Stats/RenyiDP.lean`](../../formal/Formal/Stats/RenyiDP.lean),
  namespace `Formal.Stats.RenyiDP`; it imports
  [`formal/Formal/Stats/Divergence.lean`](../../formal/Formal/Stats/Divergence.lean) (namespace
  `Solved.Stats`) for `iidLaw`, `iidLaw_nonneg`.
- Toolchain: Lean 4.34.1 with Mathlib (pinned in `formal/lake-manifest.json`).
- Status: `complete` for Results 1-6 of PROOF.md.

Definitions: `renyiSum a p q = ∑ x, p x * (p x / q x)^(a-1)`, `renyiDiv a p q = log (renyiSum a p q)/(a-1)`,
`pushKernel K p y = ∑ x, p x * K x y`.

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.RenyiDP.gaussian_rdp_exact` | `1 < a`, `v : NNReal`, `v != 0`: `∫ gaussianPDFReal mu1 v x * (gaussianPDFReal mu1 v x / gaussianPDFReal mu2 v x)^(a-1) = exp (a (a-1) (mu1-mu2)^2/(2v))` and `log(∫ ...)/(a-1) = a (mu1-mu2)^2/(2v)` |
| 1 | `Formal.Stats.RenyiDP.gaussian_mechanism_rdp_le` | the same quantity is `<= a Delta^2/(2v)` when `|mu1 - mu2| <= Delta` |
| 1 | `Formal.Stats.RenyiDP.gaussian_renyi_integrand` | pointwise completion of the square (supporting) |
| 2 | `Formal.Stats.RenyiDP.renyiSum_prod` | `p, q >= 0` on both factors: `renyiSum` of the product laws equals the product of the `renyiSum` |
| 2 | `Formal.Stats.RenyiDP.renyiDiv_prod` | pmfs, `q > 0` on both factors: `renyiDiv` of the product laws is the sum |
| 2 | `Formal.Stats.RenyiDP.renyiSum_iid`, `Formal.Stats.RenyiDP.renyiDiv_iid` | `renyiSum a (iidLaw n p) (iidLaw n q) = renyiSum a p q ^ n`; `renyiDiv a (iidLaw n p) (iidLaw n q) = n * renyiDiv a p q` (for `q > 0`) |
| 3 | `Formal.Stats.RenyiDP.rdp_adaptive_composition` | `1 < a`, `p1` pmf, `p2 x` pmf for each `x`, `q1, q2 > 0`, `renyiDiv a p1 q1 <= eps1`, `∀ x, renyiDiv a (p2 x) (q2 x) <= eps2`: joint `renyiDiv <= eps1 + eps2` |
| 3 | `Formal.Stats.RenyiDP.renyiSum_adaptive_le` | supporting: joint `renyiSum <= renyiSum a p1 q1 * c` when each conditional `renyiSum <= c` |
| 4 | `Formal.Stats.RenyiDP.rdp_postprocessing` | `1 < a`, `p` pmf, `q > 0`, `K >= 0` with rows summing to 1: `renyiDiv a (pushKernel K p) (pushKernel K q) <= renyiDiv a p q` |
| 4 | `Formal.Stats.RenyiDP.renyiSum_postprocess_le` | the same for `renyiSum` (needs only `p >= 0`, `q > 0`) |
| 5 | `Formal.Stats.RenyiDP.rdp_order_monotone` | `1 < a1 <= a2`, `p` pmf, `q > 0`: `renyiDiv a1 p q <= renyiDiv a2 p q` |
| 6 | `Formal.Stats.RenyiDP.gaussian_rdp_formula_strictAnti` | `a > 1, Delta > 0, 0 < s1 < s2`: formula positive and strictly smaller at `s2` |
| 6 | `Formal.Stats.RenyiDP.rdp_budget_sum_le` | `eps t <= eps0` for all `t : Fin T`: `∑ eps t <= T * eps0` |
| 6 | `Formal.Stats.RenyiDP.conversion_bound_min` | `B, L > 0`, `a > 1`: `1 < 1 + sqrt(L/B)`, `B + 2 sqrt(BL) <= a B + L/(a-1)`, equality at `1 + sqrt(L/B)` |
| 6 | `Formal.Stats.RenyiDP.noise_variance_floor_iff` | `T, eps, sigma > 0`: `T a Delta^2/(2 sigma^2) <= eps <-> T a Delta^2/(2 eps) <= sigma^2` |

Supporting lemmas: `renyiSum_nonneg`, `renyiSum_pos`.

## Modelling assumptions taken as hypotheses

- Sensitivity: the Gaussian mechanism's `|mu1 - mu2| <= Delta` is a hypothesis on the query.
- Per-stage Renyi budgets `D_a <= eps1`, `D_a <= eps2` in Result 3, and the full-support
  reference laws, are hypotheses.
- Result 6 is arithmetic about formulas; it is not derived from the divergence definitions.

## Not formalized

- `T`-fold adaptive composition by induction; the adaptive statement is for two stages.
- Conversion of RDP to `(epsilon, delta)`-DP (Mironov 2017).
- Tensorization, composition and post-processing of continuous (including Gaussian) laws: Results
  2-5 are finite-space only, so Lean gives no Gaussian composition.
- Mixed discrete/continuous mechanisms, reference laws with zeros (other than outputs of a kernel
  in Result 4), subsampling amplification, orders `a <= 1`.
- Statement of the Gaussian divergence as a measure-theoretic Renyi divergence of the Gaussian
  measures `gaussianReal`; the integral over the Lebesgue density is the definition used.

## Trust

Kernel-checked Lean. The axiom audit is the generated file
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean); a local `#print axioms`
on `gaussian_rdp_exact`, `rdp_postprocessing`, `rdp_adaptive_composition`, `rdp_order_monotone` and
`renyiDiv_iid` showed `propext`, `Classical.choice`, `Quot.sound`.
