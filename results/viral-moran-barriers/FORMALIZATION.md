# Formalization Notes: `viral-moran-barriers`

## Lean Module

- **Source:** [`formal/Formal/Biophysics/ViralMoran.lean`](../../formal/Formal/Biophysics/ViralMoran.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Biophysics.ViralMoran.antiviral_r0_clearance` | Exact antiviral clearance threshold $\varepsilon > 1 - 1/R_0$ and dual-inhibitor strict efficacy dominance. |
| `Formal.Biophysics.ViralMoran.sir_peak_infected_exact` | Exact Kermack–McKendrick SIR peak-infected ceiling $T_0 + I_0 - (T_0/R_0)(1 + \ln R_0)$ with unique attainment at $T = T_0/R_0$. |
| `Formal.Biophysics.ViralMoran.mm_auc_superproportional` | Exact super-proportional exposure excess $\alpha(\alpha - 1) C_0^2 / (2 V_{\max}) > 0$ under Michaelis–Menten clearance. |
| `Formal.Biophysics.ViralMoran.moran_fixation_exact` | Exact Moran (1958) absorbing boundaries and interior birth-death harmonic recurrence for all $r > 0$. |
| `Formal.Biophysics.ViralMoran.moran_beneficial_limit` | Strict finite-size advantage $\rho_1(r, N) > 1 - 1/r$ and strict monotonicity in $N$ for beneficial mutants ($r > 1$). |

## Reproducibility

```sh
cd formal && lake build Formal.Biophysics.ViralMoran FormalTests.Axioms
python3 -m scripts.verify viral-moran-barriers
python3 -m unittest tests/test_viral_moran.py -v
```
