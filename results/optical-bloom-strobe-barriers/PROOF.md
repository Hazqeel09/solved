# Optimal gated integration (matched filter) and the strobe gain, with elementary optics facts

Motivation only: pulsed illumination with a gated detector is used against ambient background. No claim about any instrument is made.

## Setting

Finitely many bins `i ∈ ι`; a linear detector with real weights `w_i` outputs `Σ w_i x_i`. Signal means `s_i`; noise variances `v_i > 0`. Squared SNR of `w`: `(Σ w s)² / Σ w² v`. **Modelling assumption:** noise variance is the background variance `b` in every bin; signal shot noise is neglected. A pulsed source puts amplitude `a>0` on a gate of `m` of `n` bins (duty `d = m/n`); a continuous source of equal total energy `m a` puts `m a/n` on every bin.

## Results

1. (Cauchy–Schwarz; North's 1943 RCA report, reprinted in Proc. IEEE 1963) `(Σ w s)² ≤ (Σ w² v)(Σ s²/v)`. `matched_filter_snr_le`.
2. Equality holds for `w = s/v`. `matched_filter_attained`.
3. For signal `a` on a nonempty gate `G` and `0` elsewhere, constant variance `b`: every `w` has `(Σ w s)² ≤ (|G| a²/b) Σ w² b`, with equality for the 0/1 indicator of `G`. `gated_snr_optimal`.
4. For `0<m≤n`, a gate `G` with `|G|=m`: every linear detector satisfies `SNR²_pulsed ≤ m a²/b` and `SNR²_uniform ≤ n(ma/n)²/b` (both attained), and the ratio of the two bounds, `(m a²/b) / (n (m a/n)²/b) = n/m = 1/d`; its square root equals `1/√d`. `strobe_vs_cw_optimal` (ratio alone: `strobe_vs_cw_optimum`).
5. (Elementary; general reference Saleh and Teich, *Fundamentals of Photonics*) Gaussian PSF `Ip exp(-r²/(2σ²)) ≤ Ith ⇔ r ≥ σ√(2 ln(Ip/Ith))`. `gaussian_bloom_rad`.
6. (Elementary) At fixed total energy, SNR of a duty-`d` strobe against a CW background is `1/√d` times the CW value. `strobe_snr_boost`.
7. (Elementary) Lowering background strictly raises Weber and Michelson contrast. `darkfield_contrast`.
8. (Elementary) `v t ≤ pb ⇔ t ≤ pb/v`. `motion_blur_ceil`.

## Proofs

1. Apply Cauchy–Schwarz to `u_i = w_i√v_i`, `y_i = s_i/√v_i`.
2. With `w=s/v` both sides equal `(Σ s²/v)²`.
3. Result 1 with `Σ s²/b = |G| a²/b`; for the indicator both sides equal `(|G| a)²`.
4. Result 3 gives best `m a²/b` (gate) and `n (ma/n)²/b = m²a²/(nb)` (uniform); divide.
5–8. Monotonicity of `exp`/`log`, division inequalities.

Result 4 says the `1/√d` gain is the best linear detectors can obtain in both cases, not merely the gain of a particular detector. The CW side is attained by weights `1/b`-proportional (Result 2).

## Novelty and prior work

Known (matched filter: North 1943/1963; Cauchy–Schwarz). The formalization is the only addition. Search (2026-12-06): web and arXiv queries for Lean formalizations of the matched-filter/Cauchy–Schwarz SNR bound found none; the search may be incomplete. No novelty is claimed. The earlier "TDM zero bloom" statement was transitivity of `<` and was removed.

## Verification

Lean: `formal/Formal/Physics/OpticalStrobe.lean`. Python (`tests/test_optical_strobe.py`): exhaustive enumeration of integer weight vectors in `{-2..2}^4` against the bound (maximum reached by the gate), seeded random property tests with exact `Fraction`s, ratio `n/m` computed from first principles including `m=n`, input validation.

## Scope and limitations

- Linear detectors, independent bins, noise = background variance; the Poisson/shot-noise coupling to the signal and non-Gaussian effects are not modelled.
- The matched-filter bound is given only for real weights on a finite bin set.
- Results 5–8 are elementary algebra.
