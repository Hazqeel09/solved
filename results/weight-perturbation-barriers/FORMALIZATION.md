# Formalization Notes: `weight-perturbation-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/WeightPerturb.lean`](../../formal/Formal/Stats/WeightPerturb.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.WeightPerturb.schur_spectral_bound` | Exact Schur / Hölder matrix spectral-norm certificate `‖A x‖₂² ≤ ‖A‖₁ ‖A‖_∞ ‖x‖₂²`. |
| `Formal.Stats.WeightPerturb.relu_layer_error_bound` | Single-layer affine + ReLU perturbation decomposition `‖ReLU(W'x'+b') - ReLU(Wx+b)‖₂ ≤ L_{W'}‖x'-x‖₂ + L_Δ‖x‖₂ + ‖b'-b‖₂`. |
| `Formal.Stats.WeightPerturb.deep_composition_error` | Depth-`N` compositional perturbation telescoping `e_N ≤ ∑ ε_l ∏_{j>l} L_j` and residual-block ceiling `∏(1 + α_j) ≤ exp(∑ α_j)`. |
| `Formal.Stats.WeightPerturb.quantization_and_widening` | Uniform step-`Δ` quantization Frobenius² and Schur product ceilings `m n Δ² / 4`, plus exact function-preserving `k`-copy neuron widening invariance. |
| `Formal.Stats.WeightPerturb.argmax_margin_stability` | Exact discrete argmax stability under `ℓ_∞` perturbations `≤ δ` when margin exceeds `2 δ`, plus exact sharpness witness at margin `2 δ`. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.WeightPerturb FormalTests.Axioms
python3 -m scripts.verify weight-perturbation-barriers
python3 -m unittest tests/test_weight_perturbation.py -v
```
