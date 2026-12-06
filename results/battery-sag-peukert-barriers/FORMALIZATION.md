# Formalization: `battery-sag-peukert-barriers`

Module: `formal/Formal/Physics/BatterySag.lean`; namespace `Formal.Physics.BatterySag`; Lean 4.34.1 with Mathlib.

| PROOF.md result | Lean theorem | Exact content |
| --- | --- | --- |
| 1 | `Formal.Physics.BatterySag.max_power_transfer` | `0<Voc`, `0<Rint`, any real `I`: `I(Voc-I Rint) = Pmax - Rint(I-I*)²`, `≤ Pmax`, `P(I*) = Pmax`, and `P(I) = Pmax ↔ I = I*` |
| 2 | `Formal.Physics.BatterySag.max_power_transfer_load` | positive `Voc Rint R R'`: `Voc²R/(R+Rint)² ≤ Voc²/(4Rint)`; equality iff `R = Rint`; `Rint/(Rint+Rint) = 1/2`; `R<R' → R/(R+Rint) < R'/(R'+Rint)` |
| 3 | `Formal.Physics.BatterySag.peukert_constant_current_optimal` | finite nonempty `ι`, `1<k`, `τ i>0`, `0≤I i`: `T*(Q/T)^k ≤ ∑ τ i * I i^k`, and equality `↔ ∀ i j, I i = I j` |
| 4(a) | `Formal.Physics.BatterySag.elec_efficiency_law` | strict decrease of `1 - I Rint/Voc`, value `1/2` at `Voc/(2Rint)`, range `(0,1)` for `0<I1<Voc/Rint` |
| 4(b) | `Formal.Physics.BatterySag.thrust_sag_collapse` | `0<T0`, `0<s<1`: `T0(1-s)² < T0(1-s)`, `1-(1-s)² = s(2-s)`, `s < 1-(1-s)²` |
| 4(c) | `Formal.Physics.BatterySag.peukert_cap_decay` | `1<k`, `0<I0<I1<I2`: capacity formula equals `C0` at `I0`, strictly decreasing |
| 4(d) | `Formal.Physics.BatterySag.sprint_hover_trade` | `Ph<Ps`, `0≤ts1<ts2≤T`: affine identity, envelope, strict increase |

## Modelling assumptions taken as hypotheses

Peukert's law and the drain functional `Σ τ_i I_i^k` (Result 3) are modelling assumptions encoded in the definition of the quantity bounded; the Thevenin source model is the definition of `P(I)`.

## Not formalized

Any derivation of Peukert's law, continuous-time profiles (`∫ I^k`), non-Thevenin cell models.

## Trust

Kernel-checked; no `sorry`/axioms/`native_decide`. Axiom audit generated in `formal/FormalTests/Axioms.lean` by the integrator.
