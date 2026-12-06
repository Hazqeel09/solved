# Formalization — `turing-fisher-reaction-diffusion`

Module: [TuringFisher.lean](../../formal/Formal/Biophysics/TuringFisher.lean). Namespace: `Formal.Biophysics.TuringFisher`. Toolchain: Lean 4.34.1, Mathlib (as pinned in `lake-manifest.json`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Biophysics.TuringFisher.homog_stab_trace_det` | For reals `a b c d lam` with `a + d < 0`, `0 < a d - b c`, `0 <= lam`: `0 < lam^2 - (a + d) lam + (a d - b c)`. |
| 2 | `Formal.Biophysics.TuringFisher.equal_diff_no_turing` | For `0 <= D`, `a + d < 0`, `0 < a d - b c`, `0 <= q`: `(a - D q) + (d - D q) < 0` and `0 < turingDet D D a b c d q`. |
| 3 | `Formal.Biophysics.TuringFisher.turing_onset_thresh` | For `0 < Du`, `0 < Dv`, `0 < a d - b c`: `(exists q, 0 < q and turingDet Du Dv a b c d q < 0) <-> 2 * sqrt(Du Dv (a d - b c)) < Dv a + Du d`. |
| 4 | `Formal.Biophysics.TuringFisher.turing_crit_wavenum` | For `0 < Du`, `0 < Dv`, `0 < Dv a + Du d`, with `qc = (Dv a + Du d) / (2 Du Dv)`: `0 < qc`; `turingDet q = turingDet qc + Du Dv (q - qc)^2` for all real `q`; `turingDet qc <= turingDet q`; and `q != qc -> turingDet qc < turingDet q`. |
| 5 | `Formal.Biophysics.TuringFisher.turing_negative_det_positive_eigenvalue` | If `turingDet Du Dv a b c d q < 0` (no sign hypotheses on `Du, Dv, q`): `(a - Du q)(d - Dv q) - b c = turingDet ...` and `exists lam > 0` with `lam^2 - ((a - Du q) + (d - Dv q)) lam + turingDet ... = 0`. |
| 6 | `Formal.Biophysics.TuringFisher.kpp_exp_profile_residual` | For all reals `D r c lam t x`: `HasDerivAt` facts `d/dt exp(-lam (x - c t)) = lam c exp(..)`, `d/dx exp(-lam (x - c t)) = -lam exp(..)`, `d/dx (-lam exp(..)) = lam^2 exp(..)`, and the residual identity `lam c u - D (lam^2 u) - r u = (lam c - D lam^2 - r) u` with `u = exp(-lam (x - c t))`. |
| 7 | `Formal.Biophysics.TuringFisher.kpp_positive_decay_rate_iff` | For `0 < D`, `0 < r`, any real `c`: `(exists lam > 0, D lam^2 - c lam + r = 0) <-> 2 sqrt(D r) <= c`. |
| 8 | `Formal.Biophysics.TuringFisher.kpp_speed_min_over_decay_rates` | For `0 < D`, `0 < r`, `0 < lam`: `2 sqrt(D r) <= (D lam^2 + r) / lam` and `(2 sqrt(D r) = (D lam^2 + r) / lam <-> lam = sqrt(r / D))`. |
| 9 | `Formal.Biophysics.TuringFisher.kpp_discriminant_double_root` | For `0 < D < D2`, `0 < r < r2`, `0 < c`: `(0 <= c^2 - 4 D r <-> 2 sqrt(D r) <= c)`; `-sqrt(r/D) < 0` and `D (-sqrt(r/D))^2 + 2 sqrt(D r) (-sqrt(r/D)) + r = 0`; `2 sqrt(D r) < 2 sqrt(D2 r)`; `2 sqrt(D r) < 2 sqrt(D r2)`. |

The old theorem `fisher_kpp_min_speed` was renamed to `kpp_discriminant_double_root` (same statement) because it only proves the discriminant algebra. Its previous label "Fisher-KPP minimum traveling wave speed" is withdrawn; the linear-analysis statement is Result 7.

## Modelling assumptions taken as hypotheses

* The Turing instability setting (Fourier-mode linearization giving the matrices `M_q`) is a definition: Lean statements are about the polynomial `turingDet` and the matrix entries, not about a PDE.
* The linearized KPP equation `u_t = D u_xx + r u` is used only through explicit exponential profiles (Result 6); no PDE existence or uniqueness theory is invoked.

## Not formalized

* Existence, uniqueness and stability of nonlinear Fisher-KPP travelling fronts, and selection of the minimal speed (KPP 1937; Aronson-Weinberger 1978).
* That `tr < 0` and `det > 0` imply that both eigenvalues (including complex pairs) have negative real part, and the full equivalence "some eigenvalue has positive real part iff `det M_q < 0`" under `tr M_q < 0`. Only the real-eigenvalue statements 1, 2 and 5 are proved.
* Sign changes of oscillatory solutions for `c < 2 sqrt(D r)`.

## Trust

Kernel checking by Lean. The axiom audit of every theorem listed in the catalogue is generated in `formal/FormalTests/Axioms.lean` and checked with `python -m scripts.check_formalization`; only `propext`, `Classical.choice` and `Quot.sound` are permitted.
