# Formalization: `bubble-resonance-stage-leverage`

Module: `formal/Formal/Biophysics/BubbleStage.lean`; namespace `Formal.Biophysics.BubbleStage`;
Lean 4.34.1 with Mathlib.

| PROOF.md result | Lean theorem | Exact content |
| --- | --- | --- |
| 1 | `Formal.Biophysics.BubbleStage.minnaert_stiffness_derivative` | `R > 0` implies `HasDerivAt (gasPressure γ P₀ R) (-(3γP₀/R)) 0`, where `gasPressure γ P₀ R x = P₀ (1 + x/R)^(-(3γ))` (real power) |
| 2 | `Formal.Biophysics.BubbleStage.minnaert_wall_force_derivative` | `R > 0` implies `HasDerivAt (wallForce γ P₀ R) (-(12πγP₀R)) 0`, `wallForce x = 4π(R+x)²(gasPressure x - P₀)` |
| 3 | `Formal.Biophysics.BubbleStage.minnaert_frequency` | `γ, P₀, ρ, R > 0`, `HasDerivAt (wallForce γ P₀ R) (-k) 0`, `m = 4πρR³`: `k = 12πγP₀R`; `√(k/m)/(2π) = CM/R`; that times `R` is `CM`; `0 < CM` |
| 4 | `Formal.Biophysics.BubbleStage.minnaert_sweep_band` | `C > 0`, `0 < Rmin ≤ Rmax`: membership equivalence for `R > 0`; strict antitonicity; each `f` in `[C/Rmax, C/Rmin]` has `C/f ∈ [Rmin,Rmax]` and `C/(C/f) = f` |
| 5 | `Formal.Biophysics.BubbleStage.magnification_bounds` | `ζ > 0`, `k > 1`: `mag ζ 1 = 1/(2ζ)`; `k ≤ r → mag ζ r ≤ 1/(k²-1)` |
| 5 (link) | `Formal.Biophysics.BubbleStage.drive_ratio_of_radius` | `C, Rres, R > 0`, `k·Rres ≤ R`: `(C/Rres)/(C/R) = R/Rres` and `k ≤ R/Rres` |
| 6 | `Formal.Biophysics.BubbleStage.leslie_r0_geometric` | `0 ≤ sA < 1`: `HasSum (t ↦ F·∏s·sA^t) (F·∏s/(1-sA))`, and `F·∏s/(1-sA) < 1 ↔ F·∏s < 1-sA` |
| 7 | `Formal.Biophysics.BubbleStage.leslie_r0_juvenile_scaling` | for any `s`, `j₀`, `μ`: `F·∏(update s j₀ ((1-μ)s j₀))/(1-sA) = (1-μ)·(F·∏s/(1-sA))` |
| 8 | `Formal.Biophysics.BubbleStage.r0_elasticities` | `F,S > 0`, `0 < sA < 1`: `HasDerivAt` of `x ↦ Fx/(1-sA)` and `a ↦ FS/(1-a)`; elasticity values `1` and `sA/(1-sA)`; equality iff `sA = 1/2`; `<` iff `sA < 1/2`; `>` iff `sA > 1/2` |
| 9 | `Formal.Biophysics.BubbleStage.euler_lotka_root` | `c ≥ 0`, `c a₀ > 0`: `Φ` strictly decreasing on `(0,∞)`; `∃! lam > 0, Φ lam = 1`; sign law relative to `Φ 1` |

## Modelling assumptions taken as hypotheses

- Wall force = wall area × (gas pressure − ambient pressure `P₀`), no surface tension (`wallForce` is defined so).
- Effective liquid mass `m = 4πρR³` (hypothesis `hm` of `minnaert_frequency`; not derived).
- Oscillator frequency `√(k/m)/(2π)` (the frequency formula itself is a definition in the statement).

Derived in Lean: the stiffness `k = 12πγP₀R` from the polytropic law and the wall-force definition.
- `mag ζ r = 1/√((1-r²)²+(2ζr)²)` is the definition of the magnification factor.
- `R₀ = F·∏s/(1-sA)` for the stated stage model; `Φ` is defined by its formula.

## Not formalized

- Derivation of the effective mass (radial-flow energy integral) and of `H` from an oscillator ODE or
  from Rayleigh-Plesset.
- Identification of the Euler-Lotka root with the dominant eigenvalue of a Leslie/stage matrix.
- Elasticity of the growth rate `λ`; any selective-rupture or application claim.

## Trust

Kernel-checked Lean; no `sorry`. The axiom audit in `formal/FormalTests/Axioms.lean` is generated
from the catalogue by the integrator.
