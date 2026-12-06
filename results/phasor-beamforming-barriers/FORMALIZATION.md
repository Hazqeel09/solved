# Formalization: `phasor-beamforming-barriers`

Module: `formal/Formal/Physics/PhasorArray.lean`, namespace `Formal.Physics.PhasorArray`. Lean 4.34.1, Mathlib (version pinned by `formal/lake-manifest.json`).

| PROOF.md result | Lean theorem | Content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Physics.PhasorArray.coherent_combining_snr_gain` | Probability measure `mu`, `M > 0`, `n : Fin M -> Omega -> R` with `MemLp 2`, `E n m = 0`, `Var n m = sigma2 > 0`, pairwise `IndepFun`; for `Y = fun w => sum m, (A + n m w)`: `E Y = M A`, `Var Y = M sigma2`, `(E Y)^2 / Var Y = M (A^2 / sigma2)`. |
| 2 | `Formal.Physics.PhasorArray.ula_dirichlet_pattern` | For all `M`, `psi`: `C 0 ^2 + S 0 ^2 = M^2`; `sin(psi/2)^2 (C^2+S^2) = sin(M psi/2)^2`; if `2 <= M`: zero at `2 pi / M`, and `C^2 + S^2 > 0` on `0 < t < 2 pi / M`. |
| 3 | `Formal.Physics.PhasorArray.grating_lobe_nyquist` | `d, lam > 0`. (a) `d <= lam/2` gives `|psi s1 - psi s2| < 2 pi` on `(-1,1)`. (b) `lam/2 < d` gives the explicit pair `s1 = lam/(2d)`, `s2 = -s1` with `psi s1 - psi s2 = 2 pi`. |
| 4 | `Formal.Physics.PhasorArray.phase_error_gain_loss` | `0 <= Delta <= pi/2`, `|phi m| <= Delta`: `M (1 - Delta^2/2) <= M cos Delta <= sum cos (phi m)`. |
| 5 | `Formal.Physics.PhasorArray.cauchy_schwarz_beam_opt` | Real `a, w`, `0 < sum w^2`: `(sum w a)^2 / sum w^2 <= sum a^2`; if `0 < sum a^2`, equality at `w = a`. |

## Modelling assumptions taken as hypotheses

- Result 1: zero-mean, square-integrable, pairwise independent noises with common variance (hypotheses `hmean`, `hL2`, `hvar`, `hind`).

## Not formalized

- `C^2 + S^2 = |sum e^{i m psi}|^2` (the link to the complex array factor) is a one-line identity used only in the description, not a Lean statement.
- Complex-weight matched filter; uniqueness of the matched-filter optimum.
- The earlier theorem `coherent_m2_snr_gain` (an algebraic cancellation) was removed.

## Trust

Kernel-checked. The axiom audit of every exported theorem is in the generated `formal/FormalTests/Axioms.lean`.
