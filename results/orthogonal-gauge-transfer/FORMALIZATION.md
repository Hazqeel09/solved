# Formalization Notes: `orthogonal-gauge-transfer`

## Lean Module

- **Source:** [`formal/Formal/Stats/OrthoGauge.lean`](../../formal/Formal/Stats/OrthoGauge.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.OrthoGauge.rmsnorm_orthogonal_equivar` | Exact RMSNorm orthogonal equivariance and residual-stream block gauge invariance under any left-orthogonal $Q$ ($Q^\top Q = I$). |
| `Formal.Stats.OrthoGauge.scaled_procrustes_opt_scale` | Exact global optimality of $s^* = \langle u, y\rangle / \|u\|^2$ and Pythagorean excess $\|s u - y\|^2 = \|s^* u - y\|^2 + (s - s^*)^2 \|u\|^2$. |
| `Formal.Stats.OrthoGauge.chained_transfer_triangle` | Exact $N$-model canonical-universe cycle consistency $T_{b \to c} T_{a \to b} = T_{a \to c}$ and $L$-Lipschitz chained transfer triangle error bound. |
| `Formal.Stats.OrthoGauge.glu_morph_exact_equivalence` | Exact function-preserving embedding of any two-layer FFN inside a GLU block at $W_{\mathrm{up}} = 0, b_{\mathrm{up}} = \mathbf{1}$. |
| `Formal.Stats.OrthoGauge.cka_transfer_decoupling` | Exact linear CKA $= 1$ invariance under positive scaling and sign inversion simultaneous with unbounded / $4\|x\|^2$ direct-transfer error. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.OrthoGauge FormalTests.Axioms
python3 -m scripts.verify orthogonal-gauge-transfer
python3 -m unittest tests/test_ortho_gauge.py -v
```
