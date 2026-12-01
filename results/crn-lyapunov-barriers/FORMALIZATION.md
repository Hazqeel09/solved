# Formalization Notes: `crn-lyapunov-barriers`

## Lean Module

- **Source:** [`formal/Formal/Biophysics/CRNLyapunov.lean`](../../formal/Formal/Biophysics/CRNLyapunov.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Biophysics.CRNLyapunov.pseudo_helmholtz_nonneg` | Global nonnegativity and strict rigidity $G(c, c^*) = 0 \iff c = c^*$ of the pseudo-Helmholtz free energy. |
| `Formal.Biophysics.CRNLyapunov.detailed_balance_dissip` | Nonnegativity and equilibrium characterization $(J^+ - J^-)\ln(J^+ / J^-) = 0 \iff J^+ = J^-$. |
| `Formal.Biophysics.CRNLyapunov.complex_balanced_lyap` | Horn–Jackson (1972) global Lyapunov dissipation $\sum_{a,b} J_{ab} e^{\psi_a}(\psi_b - \psi_a) \le 0$ for any complex-balanced network. |
| `Formal.Biophysics.CRNLyapunov.stoichiometric_invar` | Exact conservation $\sum_i \ell_i (\sum_j S_{ij} v_j) = 0$ for every $\ell \in \ker(S^\top)$. |
| `Formal.Biophysics.CRNLyapunov.birch_equilib_unique` | Birch's theorem: $\langle \ln c_1 - \ln c_2, c_1 - c_2\rangle \ge 0$ with equality iff $c_1 = c_2$. |

## Reproducibility

```sh
cd formal && lake build Formal.Biophysics.CRNLyapunov FormalTests.Axioms
python3 -m scripts.verify crn-lyapunov-barriers
python3 -m unittest tests/test_crn_lyapunov.py -v
```
