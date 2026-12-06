# Formalization notes: `weight-perturbation-barriers`

- Module: `formal/Formal/Stats/WeightPerturb.lean`, namespace `Formal.Stats.WeightPerturb`.
- Toolchain: Lean 4.34.1, Mathlib (see `formal/lean-toolchain`, `formal/lake-manifest.json`).

| PROOF.md result | Lean theorem | Content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Stats.WeightPerturb.schur_spectral_bound` | `A : Fin m -> Fin n -> R`, `x`: `sqNorm (matVec A x) <= matL1 A * matLInf A * sqNorm x`. |
| 2 | `Formal.Stats.WeightPerturb.relu_layer_error_bound` | Hypotheses `hL1`, `hL2` (operator bounds for `W'` and `W'-W`); conclusion the three-term drift bound in `l2Norm`. |
| 3 | `Formal.Stats.WeightPerturb.deep_composition_error` | `e 0 = 0`, `e (k+1) <= L k * e k + eps k`, `L k >= 0`, `alpha k >= 0`: telescoping sum bound and `prod (1+alpha) <= exp (sum alpha)`. |
| 4 | `Formal.Stats.WeightPerturb.quantization_error_ceiling` | `D >= 0`, `|DW i j| <= D/2`: `sum sq <= m*n*D^2/4` and `matL1 * matLInf <= m*n*D^2/4`. |
| 5 | `Formal.Stats.WeightPerturb.net2wider_function_preserving` | `g : Fin n' -> Fin n` surjective, copied incoming weights/bias, outgoing weight `U a (g i) / cnt (g i)`, arbitrary `sigma`, any `x`, any output `a`: outputs equal. |
| 6 | `Formal.Stats.WeightPerturb.argmax_margin_stability` | `delta >= 0`, margin `> 2 delta`, `abs (z' k - z k) <= delta`: strict argmax preserved; and an explicit existential witness `a, a'` on `Fin 2` with `a 0 - a 1 = 2 delta`, `|a' k - a k| <= delta`, `a' 0 = a' 1`. |

## Modelling assumptions taken as hypotheses

- Result 2: spectral-norm-type bounds `hL1`, `hL2` are hypotheses (they can be supplied by result 1).
- Result 3: the one-step error recursion `hstep` is a hypothesis.

## Not formalized

- Any claim that these bounds are tight (other than the threshold witness in result 6).
- Casting of the Schur bound as `||A||_2 <= sqrt(||A||_1 ||A||_inf)` for the operator norm (only the squared inequality is stated).
- The `k`-copy widening of a single neuron is the special case of result 5 and is not a separate Lean statement.

## Trust

Kernel-checked Lean; the axiom audit is generated in `formal/FormalTests/Axioms.lean` by the integrator and is expected to list only `propext`, `Classical.choice`, `Quot.sound`.
