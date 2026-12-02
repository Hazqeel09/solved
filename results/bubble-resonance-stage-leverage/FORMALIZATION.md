# Formalization Notes: `bubble-resonance-stage-leverage`

## Lean Module

- **Source:** [`formal/Formal/Biophysics/BubbleStage.lean`](../../formal/Formal/Biophysics/BubbleStage.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Biophysics.BubbleStage.minnaert_resonance_law` | Exact Minnaert frequency-radius invariant $f_M(R) R = C_M$ and bijective swept frequency band. |
| `Formal.Biophysics.BubbleStage.cavity_off_res_safety` | Exact $1/(2\zeta)$ resonance amplification vs. quadratic $1/(k^2 - 1)$ off-resonance safety attenuation for larger cavities. |
| `Formal.Biophysics.BubbleStage.leslie_net_reprod_r0` | Exact stage-structured net reproduction number $R_0$, collapse threshold, and linear juvenile-mortality scaling. |
| `Formal.Biophysics.BubbleStage.juvenile_vs_adult_elast` | Exact juvenile-to-adult elasticity ratio $(1 - s_A)/s_A$ and sharp phase transition at $s_A = 1/2$. |
| `Formal.Biophysics.BubbleStage.leslie_growth_monotone` | Strict monotonicity of the Euler–Lotka function $\Phi(\lambda)$ and exact equivalence $\lambda_1 < 1 \iff R_0 < 1$. |

## Reproducibility

```sh
cd formal && lake build Formal.Biophysics.BubbleStage FormalTests.Axioms
python3 -m scripts.verify bubble-resonance-stage-leverage
python3 -m unittest tests/test_bubble_stage.py -v
```
