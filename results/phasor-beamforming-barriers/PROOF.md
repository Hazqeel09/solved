# Coherent Combining Gain, ULA Dirichlet Beampattern, Spatial Nyquist, Phase Errors and Matched Filter

## Setting

All results are textbook facts of array processing, restated precisely (Van Trees, *Optimum Array Processing*, Wiley 2002, Ch. 2 and 6). Real scalars throughout, except that the ULA array factor `F(psi) = sum_{m=0}^{M-1} e^{i m psi}` is written through `C(psi) = sum cos(m psi)` and `S(psi) = sum sin(m psi)`, so that `|F|^2 = C^2 + S^2`.

- **Modelling assumption (Result 1):** the noise at the `M` elements is zero-mean, square-integrable, pairwise independent with common variance `sigma2 > 0`, on a probability space `(Omega, mu)`. Element output `y_m = A + n_m`. SNR of a scalar output `Z` is `(E Z)^2 / Var Z`.
- Result 3 uses direction cosine `s = sin(theta)` in `(-1, 1)`, spacing `d > 0`, wavelength `lam > 0`, phase `psi(s) = (2 pi d / lam) s`.

## Results

1. **Coherent combining gain** (Van Trees 2002, Sec. 2.6). Let `M >= 1`, `n_m` as above, `Y = sum_m (A + n_m)`. Then `E Y = M A`, `Var Y = M sigma2`, and `(E Y)^2 / Var Y = M * (A^2 / sigma2)`: `M` times the single-element SNR. `Formal.Physics.PhasorArray.coherent_combining_snr_gain`.
2. **ULA Dirichlet identity, value at zero, first null** (Van Trees 2002, Sec. 2.4). For every `M` and real `psi`: (a) `C(0)^2 + S(0)^2 = M^2` (the value at 0; that it is the maximum is not proved); (b) `sin(psi/2)^2 (C^2 + S^2) = sin(M psi / 2)^2`; for `M >= 2`: (c) `C^2 + S^2 = 0` at `psi = 2 pi / M`; (d) `C(t)^2 + S(t)^2 > 0` for `0 < t < 2 pi / M`, so `2 pi / M` is the first positive null. `Formal.Physics.PhasorArray.ula_dirichlet_pattern`.
3. **Spatial Nyquist** (Van Trees 2002, Sec. 2.4). (a) If `d <= lam/2`, then `|psi(s1) - psi(s2)| < 2 pi` for all `s1, s2` in `(-1, 1)`, so a beam steered to `s2` has no second peak of the array factor inside the visible region. (b) If `d > lam/2`, the explicit pair `s1 = lam/(2d)`, `s2 = -lam/(2d)` lies in `(-1, 1)`, is distinct, and `psi(s1) - psi(s2) = 2 pi`. `Formal.Physics.PhasorArray.grating_lobe_nyquist`.
4. **Phase-error floor.** If `|phi_m| <= Delta <= pi/2` then `M (1 - Delta^2/2) <= M cos Delta <= sum_m cos phi_m`. This is a lower bound on the in-phase sum only; it says nothing about the quadrature part. `Formal.Physics.PhasorArray.phase_error_gain_loss`.
5. **Matched filter** (Van Trees 2002, Sec. 6.2; Cauchy-Schwarz). For real `a, w` with `sum w^2 > 0`: `(sum w_m a_m)^2 / sum w_m^2 <= sum a_m^2`, with equality at `w = a` when `sum a_m^2 > 0`. Equality only at `w = a` (up to scale) is not claimed. `Formal.Physics.PhasorArray.cauchy_schwarz_beam_opt`.

## Proofs

1. `Y = M A + sum n_m`. By linearity and `E n_m = 0`, `E Y = M A`. `Var` is invariant under adding a constant, and for pairwise independent L2 variables `Var(sum n_m) = sum Var n_m = M sigma2` (Mathlib `ProbabilityTheory.IndepFun.variance_sum`). Divide: `(M A)^2 / (M sigma2) = M A^2 / sigma2`.
2. Induction with `2 sin(t/2) cos(m t) = sin((m+1/2)t) - sin((m-1/2)t)` and the analogous identity for sines telescopes `2 sin(t/2) C(t) = sin((M-1/2)t) + sin(t/2)` and `2 sin(t/2) S(t) = cos(t/2) - cos((M-1/2)t)`. Squaring, adding and using `cos(a+b)` and `cos(2x) = 1 - 2 sin^2 x` gives (b). (a) is `C(0) = M`, `S(0) = 0`. For (c) and (d): if `0 < t <= 2 pi / M` then `sin(t/2) > 0` (for `M >= 2`, `t/2 <= pi/M <= pi/2`), and `0 < M t / 2 < pi` for `t < 2 pi / M` gives `sin(M t/2) > 0`, so by (b) `C^2 + S^2 > 0`; at `t = 2 pi / M`, `sin(M t / 2) = sin pi = 0`.
3. (a) `|psi(s1) - psi(s2)| = (2 pi d/lam) |s1 - s2| < (2 pi d/lam) * 2 <= 2 pi`. (b) `s1 - s2 = lam/d`, so `psi(s1) - psi(s2) = 2 pi`; `s1 < 1` iff `lam < 2d`.
4. `cos` is decreasing on `[0, pi]` and even; `cos D = 1 - 2 sin^2(D/2) >= 1 - D^2/2` as `0 <= sin x <= x`.
5. Cauchy-Schwarz `(sum w a)^2 <= (sum w^2)(sum a^2)`; at `w = a` both sides equal `sum a^2`.

## Novelty and prior work

Known. Each result is standard (Van Trees 2002; Cauchy-Schwarz; Dirichlet kernel). The entry is a formalization and restatement; no novelty is claimed. The earlier version of Result 1 was the arithmetic identity `(M A)^2/(M sigma2) = M A^2/sigma2` with the noise power `M sigma2` assumed; it is replaced by the statement above, which derives `M sigma2` from independence.

## Verification

Lean: `formal/Formal/Physics/PhasorArray.lean`. Python `tests/test_phasor_array.py` (independent oracles): exact enumeration of all `2^M` noise sign patterns for the combiner mean and variance (Result 1); `|sum e^{i m psi}|^2` computed with complex arithmetic and a grid scan for the first null (Result 2, float sanity check, not a certificate); brute-force search for alias pairs on a rational grid including the boundary `d = lam/2` (Result 3); seeded random weights against `sum a^2` and the equality case (Result 5).

## Scope and limitations

- Independent equal-variance noise across elements is a modelling assumption; correlated noise or element-dependent amplitudes are not covered. Gaussianity is not needed.
- No claim about realistic arrays (mutual coupling, 2-D arrays, wideband). Result 3 is the visible-region statement for a scanned broadside-referenced ULA, not a full grating-lobe analysis for arbitrary steering.
- Result 5 is for real-valued weights; the complex case follows the same way but is not formalized.
