# Formalization Notes: `avidity-hook-barriers`

## Lean Module

- **Source:** [`formal/Formal/Biophysics/AvidityHook.lean`](../../formal/Formal/Biophysics/AvidityHook.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Biophysics.AvidityHook.ternary_hook_peak_symmetry` | Exact three-body ternary effective affinity peak at `L* = √(K₁ K₂)`, global log-symmetry, finite-concentration Douglass quadratic peak uniqueness, universal ceiling `x / min(A, B) ≤ κ* max(A, B) / (1 + κ* max(A, B))`, and exact symmetric `A = B` yield. |
| `Formal.Biophysics.AvidityHook.hook_window_cooperativity` | Exact `cosh` prozone window profile `(ρ + 2) / (ρ + 2 cosh u)` with `ρ ≥ 2`, universal half-max window `cosh u ≤ 3`, and exact cooperativity threshold `α ≥ κ₀ (√K₁ + √K₂)²`. |
| `Formal.Biophysics.AvidityHook.bivalent_chelate_avidity_law` | Exact bivalent avidity enhancement `β = 2 + C_eff / K_d`, statistical-vs-chelate phase transition at `C_eff = 2 K_d`, unique chelate-crosslinking peak `C_eff / (C_eff + 4 K_d)` at `L = K_d`, and exact 50%-chelation threshold `C_eff > 4 K_d`. |
| `Formal.Biophysics.AvidityHook.avidity_selectivity_ceiling` | Strict selectivity sandwich `S_mono < S_biv < S_mono²`, off-target-governed linear gain identity `(S_biv - S_mono)/(S_mono² - S_mono) = C_eff/(C_eff + 2 K₂)`, and exact log-midpoint `S_biv² = S_mono³` at `C_eff = 2 √(K₁ K₂)`. |
| `Formal.Biophysics.AvidityHook.multivalent_chelate_threshold` | Exact `m`-valent recruitment threshold `K_m < K_d ↔ C_eff > K_d`, strict per-arm free-energy ceiling `((m - 1)/m) ln(C_eff/K_d) < ln(C_eff/K_d)`, and `m`-valent selectivity scaling `(K₂/K₁)^m`. |

## Reproducibility

```sh
cd formal && lake build Formal.Biophysics.AvidityHook FormalTests.Axioms
python3 -m scripts.verify avidity-hook-barriers
python3 -m unittest tests/test_avidity_hook.py -v
```
