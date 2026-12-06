# Formalization notes: `orthogonal-gauge-transfer`

- Module: `formal/Formal/Stats/OrthoGauge.lean`, namespace `Formal.Stats.OrthoGauge`.
- Toolchain: Lean 4.34.1, Mathlib.

| PROOF.md result | Lean theorem | Content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Stats.OrthoGauge.rmsnorm_orthogonal_equivar` | `Q^T Q = 1`, any `eps`, `W_in`, `W_out`, any `f`: norm preservation, RMSNorm equivariance, residual-block invariance. |
| 2 | `Formal.Stats.OrthoGauge.optimal_scalar_scale_pythagoras` | `0 < ||u||^2`: Pythagorean identity and minimality of `s*`. |
| 3 | `Formal.Stats.OrthoGauge.chained_transfer_triangle` | `Omega m` with `Omega^T Omega = 1`, `Omega Omega^T = 1`: self- and cycle-consistency; Lipschitz chained triangle inequality. |
| 4 | `Formal.Stats.OrthoGauge.glu_morph_exact_equivalence` | `sigma c != 0`: GLU coordinate identity; `||u|| = r`, `||u+f|| = r`, `<u,u+f> = r^2 cos`: `||f||^2 = 2 r^2 (1 - cos)`. |
| 5 | `Formal.Stats.OrthoGauge.cka_orthogonal_scale_invariant` | `Q^T Q = 1`, `R^T R = 1`, `c != 0`, `c' != 0`: `cka (c.(X Q)) (c'.(Y R)) = cka X Y`, with `cka` defined as `frobSq (X^T Y) / (sqrt (frobSq (X^T X)) * sqrt (frobSq (Y^T Y)))`. |
| 5 (support) | `frobSq_eq_trace`, `frobSq_smul`, `frobSq_orth_mul_left`, `frobSq_orth_mul_right`, `gram_transform`, `frobSq_gram_transform`, `frobSq_nonneg`, `frobSq_gram_pos` (all `Formal.Stats.OrthoGauge.`) | Frobenius-norm lemmas. |
| 6 | `Formal.Stats.OrthoGauge.cka_self_eq_one`, `Formal.Stats.OrthoGauge.cka_direct_transfer_decoupling`, `Formal.Stats.OrthoGauge.cka_decoupling_instance` | `0 < frobSq X`: `cka X X = 1`; `cka X (-X) = 1` and `frobSq (X - (-X)) = 4 frobSq X`; for all `c != 0`: `cka X (c.X) = 1` and `frobSq (X - c.X) = (1-c)^2 frobSq X`; `c = -1` case; for every `B` exists `c != 0` with `cka X (c.X) = 1` and `B < frobSq (X - c.X)`; explicit `2 x 1` centred instance with error `8`. |

## Modelling assumptions taken as hypotheses

- The direct-transfer error is *defined* as `frobSq (X - Y)`.
- RMSNorm here has no learnable gain (SliceGPT absorbs the gain into `W_in`); `eps` is an arbitrary real (no sign hypothesis).
- Result 1 requires `Q^T Q = 1` only (`Q Q^T = 1` follows for square `Q`).

## Not formalized

- `0 <= cka <= 1`.
- Centring is not a hypothesis of the Lean CKA theorems (they hold for all matrices); the concrete instance proves centring.
- Orthogonal Procrustes (Schoenemann 1966).

## Trust

Kernel-checked Lean; axiom audit generated in `formal/FormalTests/Axioms.lean` by the integrator.
