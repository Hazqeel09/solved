# Formalization — `optical-bloom-strobe-barriers`

Module: `formal/Formal/Physics/OpticalStrobe.lean`, namespace `Formal.Physics.OpticalStrobe`. Lean 4.34.1 / Mathlib.

| PROOF.md result | Lean theorem | Content |
|---|---|---|
| 1 | `Formal.Physics.OpticalStrobe.matched_filter_snr_le` | Finite `ι`, `v i>0`: `(∑ w s)² ≤ (∑ w² v)(∑ s²/v)`. |
| 2 | `Formal.Physics.OpticalStrobe.matched_filter_attained` | `w = s/v` gives equality. |
| 3 | `Formal.Physics.OpticalStrobe.gated_snr_optimal` | `b>0`, any `G`, any `w`: bound `|G| a²/b`; gate indicator gives equality (for `|G|=0` both sides are 0). |
| 4 | `Formal.Physics.OpticalStrobe.strobe_vs_cw_optimal`, `Formal.Physics.OpticalStrobe.strobe_vs_cw_optimum` | `0<m≤n`, `a,b>0`, `|G|=m`: both detector bounds for every `w` (from `gated_snr_optimal`) and ratio `n/m` (the second theorem alone: ratio, sqrt ratio `1/√(m/n)`, `1 ≤ n/m`). |
| 5 | `Formal.Physics.OpticalStrobe.gaussian_bloom_rad` | `0<Ith<Ip`, `σ>0`, `r≥0`. |
| 6 | `Formal.Physics.OpticalStrobe.strobe_snr_boost` | `0<d<1`: `SNR_strobe = SNR_CW/√d > SNR_CW`. |
| 7 | `Formal.Physics.OpticalStrobe.darkfield_contrast` | `0<B1<B2`, `S>0`. |
| 8 | `Formal.Physics.OpticalStrobe.motion_blur_ceil` | `v>0`: iff and halving. |

## Modelling assumptions taken as hypotheses

Noise variance equals a constant background variance `b` per bin (signal shot noise neglected); linear detectors over a finite bin set.

## Not formalized

Poisson photon statistics and the full signal-dependent variance; equality-case uniqueness (that only multiples of the matched weights attain the bound) is not proved.

## Trust

Kernel-checked; axiom audit in `formal/FormalTests/Axioms.lean` (generated). No `sorry`.
