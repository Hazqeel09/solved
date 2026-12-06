# Formalization: enzyme-inhibition-bioavail

Module: [EnzymeBioavail.lean](../../formal/Formal/Biophysics/EnzymeBioavail.lean), namespace `Formal.Biophysics.EnzymeBioavail`. Lean 4.34.1 with Mathlib (toolchain pinned in `formal/lean-toolchain`).

| PROOF.md result | Lean theorem | Exact content |
|---|---|---|
| 1 | `Formal.Biophysics.EnzymeBioavail.cheng_prusoff_comp` | `Vmax,Km,Ki,S > 0`, `I >= 0`: `rateComp ... I = rateComp ... 0 / 2 <-> I = Ki*(1+S/Km)` |
| 2 | `Formal.Biophysics.EnzymeBioavail.comp_ic50_strict_mono` | `Ki,Km > 0`, `0<S1<S2`: `Ki < Ki(1+S1/Km) < Ki(1+S2/Km)` |
| 3 | `Formal.Biophysics.EnzymeBioavail.uncomp_ic50_derive` | same hypotheses with `rateUncomp`: iff `I = Ki*(1+Km/S)` |
| 4 | `Formal.Biophysics.EnzymeBioavail.uncomp_ic50_shift` | `Ki',Km>0`, `0<S1<S2`: `Ki' < Ki'(1+Km/S2) < Ki'(1+Km/S1)` |
| 5 | `Formal.Biophysics.EnzymeBioavail.comp_uncomp_cross` | `K,Km,S>0`: the two strict-order equivalences and `K(1+Km/Km) = 2K` |
| 6 | `Formal.Biophysics.EnzymeBioavail.oral_bioavail_cap` | `Fa,Fg,EH in [0,1]`: `0 <= F <= min Fa (min Fg (1-EH))` |
| 7 | `Formal.Biophysics.EnzymeBioavail.hepatic_extract` | `QH,fu,CLint,Cin>0`, `QH(Cin-Cout) = fu CLint Cout`: `(Cin-Cout)/Cin = fu CLint/(QH+fu CLint)`, in `(0,1)`, `< fu CLint/QH`, `1-EH = QH/(QH+fu CLint)` |

Definitions: `rateComp Vmax Km Ki S I = Vmax*S/(Km*(1+I/Ki)+S)`, `rateUncomp Vmax Km Ki S I = Vmax*S/(Km+S*(1+I/Ki))`.

## Modelling assumptions taken as hypotheses or definitions

- The two Michaelis–Menten rate laws (definitions `rateComp`, `rateUncomp`).
- The well-stirred elimination law, as the hypothesis `QH*(Cin-Cout) = fu*CLint*Cout` of `hepatic_extract`.
- `IC50` as the half-uninhibited-rate concentration.

## Not formalized

- The derivation of the rate laws from the enzyme mechanism.
- The equation-by-equation correspondence with the 1973 paper (title checked via Crossref only).
- Any pharmacological interpretation.

## Trust

Kernel checking by Lean. The axiom audit in `formal/FormalTests/Axioms.lean` is generated from the catalogue by the integrator.
