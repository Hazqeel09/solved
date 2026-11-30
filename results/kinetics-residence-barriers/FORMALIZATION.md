# Formalization Notes: `kinetics-residence-barriers`

## Lean Module

- **Source:** [`formal/Formal/Biophysics/KineticsResidence.lean`](../../formal/Formal/Biophysics/KineticsResidence.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Biophysics.KineticsResidence.morrison_resolution` | Exact Morrison tight-binding quadratic root in `[0, min(E, I)]`, `IC₅₀ = K_i + E_T/2` iff characterization, relative bias `E_T/(2 K_i)`, and tight-binding resolution collapse wall `< min(K₂/K₁, 1 + 2(K₂-K₁)/E_T)`. |
| `Formal.Biophysics.KineticsResidence.residence_auo_law` | Exact pulse-plus-washout AUO conservation identity, universal sandwich `θ_eq T < AUO_total < (L/K_d) T`, and opposite strict monotonicity of in-pulse peak occupancy vs. total AUO in `k_off` at fixed `K_d`. |
| `Formal.Biophysics.KineticsResidence.acute_timing_horizon` | Exact peak-load log-reduction `ε r (T_p - t₀)`, necessary and sufficient delay bound `t₀ ≤ T_p - Δ/(ε r)`, universal `ε ≤ 1` impossibility horizon `t₀ > T_p - Δ/r`, and irreversible sunk-AUC floor. |
| `Formal.Biophysics.KineticsResidence.dosing_window_ceiling` | Exact steady-state oscillation `C_max/C_min = exp(k_e τ)`, strict logarithmic-mean sandwich `C_min < C_avg < C_max`, and necessary/sufficient therapeutic-window interval ceiling `τ ≤ ln(C_tox/C_eff)/k_e`. |
| `Formal.Biophysics.KineticsResidence.infusion_dominance` | Exact algebraic Jensen-gap identity for concave Langmuir occupancy proving strict dominance of constant-rate infusion over non-constant pulsatile schedules, exact variance lower bound, and constant-support equality characterization. |

## Reproducibility

```sh
cd formal && lake build Formal.Biophysics.KineticsResidence FormalTests.Axioms
python3 -m scripts.verify kinetics-residence-barriers
python3 -m unittest tests/test_kinetics_residence.py -v
```
