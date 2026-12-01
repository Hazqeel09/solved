# Formalization Notes: `precision-diffusion-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/PrecisionDrift.lean`](../../formal/Formal/Stats/PrecisionDrift.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.PrecisionDrift.higham_gamma_error_bound` | Higham Lemma 3.1 multiplicative rounding bound $\lvert\prod (1 + \delta_k) - 1\rvert \le K u / (1 - K u)$. |
| `Formal.Stats.PrecisionDrift.hybrid_trunk_diffusion_drift` | Exact two-stage error propagation decomposition combining initial trunk error $\varepsilon_1$ and $S$-step denoiser rounding errors $u_2 M_s$. |
| `Formal.Stats.PrecisionDrift.sub_ulp_stagnation_wall` | Strict nearest-neighbor absorption to $w$ for any perturbation $\lvert\Delta\rvert < u / 2$ against every nonzero integer grid multiple $w + k u$. |
| `Formal.Stats.PrecisionDrift.contractive_fixed_point_err` | Finite-step and asymptotic noise floors $\rho^K e_0 + \frac{1-\rho^K}{1-\rho}\eta \le \rho^K e_0 + \frac{\eta}{1-\rho}$ for contractive iterations. |
| `Formal.Stats.PrecisionDrift.double_vs_single_rounding` | Single-grid $\Delta/2$ bound, two-stage $(\Delta + \delta)/2$ bound, and exact constructive attainment witness. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.PrecisionDrift FormalTests.Axioms
python3 -m scripts.verify precision-diffusion-barriers
python3 -m unittest tests/test_precision_drift.py -v
```
