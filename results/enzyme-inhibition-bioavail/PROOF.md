# Cheng–Prusoff IC50 relations derived from Michaelis–Menten kinetics, and ADME factor arithmetic

## Setting

Real numbers. `Vmax, Km, Ki, Ki', S > 0` and inhibitor concentration `I >= 0`.

**Modelling assumptions** (standard steady-state rate laws, taken as the definition of the model, not derived from a mechanism here):

- competitive inhibitor: `v_c(I) = Vmax S / (Km (1 + I/Ki) + S)`;
- uncompetitive inhibitor: `v_u(I) = Vmax S / (Km + S (1 + I/Ki'))`.

`IC50` means the inhibitor concentration `I >= 0` at which `v(I) = v(0)/2`, at fixed `S`.

Part B (arithmetic, no pharmacology is claimed): `F = Fa * Fg * (1 - EH)` is a product of three numbers in `[0,1]`. The **well-stirred liver** model assumes the elimination rate is `fu * CLint * Cout`, with the steady-state balance `QH (Cin - Cout) = fu CLint Cout`, `QH, fu, CLint, Cin > 0`; `EH = (Cin - Cout)/Cin`.

## Results

1. (Cheng & Prusoff 1973) `v_c(I) = v_c(0)/2 <=> I = Ki (1 + S/Km)`. So the half-inhibition concentration exists, is unique, and is `Ki(1+S/Km)`. `cheng_prusoff_comp`.
2. `Ki < Ki(1+S1/Km) < Ki(1+S2/Km)` for `0 < S1 < S2`. `comp_ic50_strict_mono`.
3. (Cheng & Prusoff 1973) `v_u(I) = v_u(0)/2 <=> I = Ki'(1 + Km/S)`. `uncomp_ic50_derive`.
4. `Ki' < Ki'(1+Km/S2) < Ki'(1+Km/S1)` for `0 < S1 < S2`. `uncomp_ic50_shift`.
5. For equal constants `K`: `K(1+S/Km) < K(1+Km/S) <=> S < Km`, the reverse iff `Km < S`, and both equal `2K` at `S = Km`. Arithmetic on the formulas of 1 and 3. `comp_uncomp_cross`.
6. For `Fa, Fg, EH in [0,1]`: `0 <= Fa Fg (1-EH) <= min(Fa, Fg, 1-EH)`. Elementary arithmetic on a product of numbers in `[0,1]`. `oral_bioavail_cap`.
7. (Wilkinson & Shand 1975) Under the balance above, `(Cin-Cout)/Cin = fu CLint/(QH + fu CLint)`, which lies in `(0,1)`, is `< fu CLint/QH`, and `1 - EH = QH/(QH + fu CLint)`. `hepatic_extract`.

All names are in `Formal.Biophysics.EnzymeBioavail`.

## Proofs

1. Both rates have positive denominators `D(I) = Km(1+I/Ki)+S`. `v(I) = v(0)/2` iff `D(I) = 2 D(0)` (cancel `Vmax S > 0`). `D(I) = 2D(0)` means `Km I/Ki = Km + S`, i.e. `I = Ki(1+S/Km)`. (Cheng & Prusoff 1973 give this relation for competitive inhibition.)
2. `S1/Km < S2/Km` and `Ki > 0`.
3. Same as 1 with `D(I) = Km + S(1+I/Ki')`: `D(I) = 2D(0)` iff `S I/Ki' = Km + S`, i.e. `I = Ki'(1+Km/S)`.
4. `Km/S2 < Km/S1`.
5. `S/Km < Km/S <=> S^2 < Km^2 <=> S < Km` for positives; `K(1+1) = 2K`.
6. Each factor in `[0,1]` multiplies the other two, whose product is `<= 1`.
7. From the balance, `Cout = QH Cin/(QH + fu CLint)`, so `(Cin-Cout)/Cin = fu CLint/(QH+fu CLint)`. The bounds follow from `fu CLint > 0`, `QH > 0`.

## Novelty and prior work

Known. Results 1 and 3 are in Cheng & Prusoff (1973) (Crossref confirms the title; the paper's equations were not re-read in full text during this revision). Result 7 is the well-stirred model of Wilkinson & Shand (1975). Results 2, 4, 5, 6 are elementary consequences. The `[S] = Km` comparison and the bioavailability product are arithmetic and not claimed as new.

Search record (2026-12-06): Mathlib source grep for Michaelis/Cheng-Prusoff (no hits); repository grep (no earlier version); a web search for Lean formalizations of these results returned nothing relevant. Prior formalizations may exist unseen.

## Verification

`formal/Formal/Biophysics/EnzymeBioavail.lean` (kernel-checked). `tests/test_enzyme_bioavail.py` recovers the IC50 by exact bisection on the rate law (not from the closed form), recovers `EH` by bisection on the mass balance, and checks the product bound on an exhaustive rational grid, with attained and slack cases and input validation.

## Scope and limitations

- The rate laws and the well-stirred elimination law are assumptions; real kinetics (tight binding, mixed inhibition, enzyme depletion) are outside this entry.
- The IC50 here is the half-rate concentration of the model; the assay-level meaning is not claimed.
- Nothing is claimed about drug design or about real oral bioavailability. "F = Fa Fg FH" is only a product of numbers in `[0,1]`.
