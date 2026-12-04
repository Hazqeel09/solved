# Enzyme Inhibition Kinetics (Cheng–Prusoff Crossover) and Oral Bioavailability Barriers

## Problem Statement

Establish five exact enzymology and clinical ADME bioavailability theorems:

1. **Competitive Cheng–Prusoff Shift.** $\mathrm{IC}_{50} = K_i(1 + [S]/K_m) > K_i$, strictly increasing in substrate $[S]$.
2. **Uncompetitive Inverse Substrate Shift.** $\mathrm{IC}_{50} = K'_i(1 + K_m/[S]) > K'_i$, strictly decreasing in $[S]$.
3. **Competitive vs. Uncompetitive Crossover at $[S] = K_m$.** At $K_i = K'_i = K$, competitive beats uncompetitive iff $[S] < K_m$, uncompetitive beats competitive iff $[S] > K_m$, with exact parity $2 K$ at $[S] = K_m$.
4. **Oral Bioavailability Multiplicative Bottleneck.** $F = F_a F_g (1 - E_H) \in [0, \min(F_a, F_g, 1 - E_H)]$.
5. **Well-Stirred Hepatic Extraction Ratio.** $E_H = f_u \mathrm{CL}_{\mathrm{int}}/(Q_H + f_u \mathrm{CL}_{\mathrm{int}}) \in (0, 1)$, strictly bounded above by $f_u \mathrm{CL}_{\mathrm{int}}/Q_H$, with $1 - E_H = Q_H/(Q_H + f_u \mathrm{CL}_{\mathrm{int}})$.

## Literature Context

- Y.-C. Cheng and W. H. Prusoff (1973), *Relationship between the inhibition constant ($K_i$) and the concentration of inhibitor which causes 50 per cent inhibition ($I_{50}$) of an enzymatic reaction*, Biochemical Pharmacology 22(23):3099–3108, <https://doi.org/10.1016/0006-2952(73)90196-2>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [EnzymeBioavail.lean](../../formal/Formal/Biophysics/EnzymeBioavail.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [enzyme_bioavail.py](../../solved/enzyme_bioavail.py); tests: [test_enzyme_bioavail.py](../../tests/test_enzyme_bioavail.py).
