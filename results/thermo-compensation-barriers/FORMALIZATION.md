# Formalization Notes: `thermo-compensation-barriers`

## Lean Module

- **Source:** [`formal/Formal/Physics/ThermoComp.lean`](../../formal/Formal/Physics/ThermoComp.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Physics.ThermoComp.vant_hoff_statistical_eec` | Exact Krug–Hunter–Grieger van 't Hoff OLS harmonic-mean slope, exact squared correlation `x̄²/(x̄² + s_x²)`, Popoviciu inverse-temperature variance ceiling, and narrow-window spurious-EEC floor. |
| `Formal.Physics.ThermoComp.heat_capacity_window` | Unique global stability maximum at `T = T_s` (cold & hot denaturation) and exact two-sided quadratic envelope `(ΔC_p/(2 max T T_s))(T - T_s)² ≤ ΔG(T_s) - ΔG(T) ≤ (ΔC_p/(2 min T T_s))(T - T_s)²`. |
| `Formal.Physics.ThermoComp.gibbs_bogoliubov_reorg` | Forward and reverse Gibbs–Bogoliubov–Peierls identities, two-sided free-energy sandwich, and exact non-negative reorganization penalty `ΔF_reorg = β⁻¹ KL(p ‖ p₀) ≥ 0`. |
| `Formal.Physics.ThermoComp.jeffreys_work_dissipation` | Exact thermodynamic work-dissipation identity equating perturbation-energy shift `⟨ΔH⟩_{p₀} - ⟨ΔH⟩_p` to `β⁻¹` times the symmetrized Jeffreys divergence. |
| `Formal.Physics.ThermoComp.isoequilibrium_detuning` | Exact fractional detuning law `|ΔG(T) - ΔG₀| = |1 - T/T_c| · |T_c ΔS|` under linear enthalpy–entropy compensation. |

## Reproducibility

```sh
cd formal && lake build Formal.Physics.ThermoComp FormalTests.Axioms
python3 -m scripts.verify thermo-compensation-barriers
python3 -m unittest tests/test_thermo_compensation.py -v
```
