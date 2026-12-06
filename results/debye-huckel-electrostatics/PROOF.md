# Debye–Hückel screened potential from the radial linearised Poisson–Boltzmann equation

## Setting

**Modelling assumptions (cited, not formalized):** the mean-field Poisson–Boltzmann equation, its linearisation for small `q φ/(kT)`, and electroneutrality give outside an ion the equation `∇²φ = κ² φ`, with `κ² = Σ n_i q_i²/(ε k_B T)` (Debye & Hückel, Phys. Z. 24, 185–206 (1923); McQuarrie, *Statistical Mechanics*, ch. 15; see Honig & Nicholls 1995 for the continuum framework). For radial symmetry this is `(1/r²)(r² φ')' = κ² φ` on `r > 0`. The Debye length is `λ_D = 1/κ`.

Real `κ >= 0`, `r > 0`; an ion of radius `a > 0` with charge `q` in a medium of permittivity `ε > 0`.

## Results

1. (Debye & Hückel 1923) `φ(r) = C e^{-κ r}/r` has `φ' = -C e^{-κ r}(1+κ r)/r²`, the flux `F = r² φ'` equals `-C e^{-κ r}(1+κ r)` with `F' = C κ² r e^{-κ r}`, hence `(1/r²) F' = κ² φ`. `screened_radial_solution`.
2. For `κ > 0`: every function `u` on `(0,∞)` with `u'' = κ² u` is `c1 e^{κ r} + c2 e^{-κ r}`. `radial_general_solution`.
3. If `c1 e^{κ r} + c2 e^{-κ r}` is bounded on `(0,∞)` then `c1 = 0`. `bounded_forces_decay`.
4. Every radial solution `φ` of the equation in item 1 form (with differentiable flux `F = r²φ'`, `F' = κ² r² φ`) has `r φ = c1 e^{κ r} + c2 e^{-κ r}`, and if `r φ` is bounded then `φ = c2 e^{-κ r}/r`. `radial_pb_solution`.
5. (Gauss's law) With `C = q e^{κ a}/(4π ε (1+κ a))`, the flux `-4π ε a² φ'(a) = q`; `C` is the unique constant with this property; and `φ(r) = q/(4π ε (1+κ a)) · e^{-κ (r-a)}/r`. For `κ = 0` this is the Coulomb potential `q/(4π ε r)`. `dh_constant`.
6. Elementary monotonicity of the Yukawa factor: `0 < e^{-κ r} < 1`; `|q| e^{-κ r}/r < |q|/r`; strictly decreasing in `κ` and in `r`. `yukawa_screen_strict`.
7. If `κ = √(c I)` with `c, I > 0` then `1/κ = (1/√c)/√I`. `debye_length_from_kappa`. Scaling: `C/√(4 I) = (C/√I)/2`, strictly decreasing in `I`, `(C/√I)² I = C²`. `debye_len_inv_sqrt`.
8. For `κ > 0`, `0 < r_c <= r`: `|q| e^{-κ r}/r <= |q| e^{-κ r_c}/r_c` (a pointwise bound on the pair potential beyond the cutoff, not a bound on the total truncation error of a sum). `cutoff_trunc_bound`.
9. Attractive screened energy `U(κ) = -A e^{-κ r}/r`, `A, r > 0`, `κ1 < κ2`: `U(κ1) < U(κ2) < 0`, and `U(κ2) - U(κ1) = (A/r)(e^{-κ1 r} - e^{-κ2 r})`. `salt_binding_atten`.
10. **Arithmetic only.** For `ξ = l_B/b` (`l_B, b > 0`): `1 < ξ <=> b < l_B`; for `ξ > 1`, `1 - 1/ξ` and `1/ξ` lie in `(0,1)`. `manning_threshold_arith`. This is **not** a derivation of Manning counterion condensation (Manning 1969: threshold `ξ = 1`, condensed fraction `1 - 1/ξ` for monovalent counterions); those statements are cited and not formalized.

Lean names are in `Formal.Physics.DebyeHuckel`.

## Proofs

1. Quotient and chain rules for `C e^{-κ r}/r`; `F = -C e^{-κ r}(1+κ r)` has derivative `-C(-κ e^{-κ r}(1+κ r) + κ e^{-κ r}) = C κ² r e^{-κ r}`; divide by `r²`.
2. Put `p = (u' + κ u) e^{-κ r}` and `q = (u' - κ u) e^{κ r}`. Both have derivative `0` on the connected open set `(0,∞)`, so they are constants `a`, `b`. Then `u' + κ u = a e^{κ r}`, `u' - κ u = b e^{-κ r}`, and `u = (a e^{κ r} - b e^{-κ r})/(2κ)`.
3. If `c1 != 0`, `|c1| e^{κ r} <= M + |c2|` for all `r` contradicts `e^{κ r} >= 1 + κ r` at `r = (M+|c2|)/(|c1| κ) + 1`.
4. Set `u = r φ`, `u' = φ + F/r`. Then `u'' = κ² u` follows from `F' = κ² r² φ`; apply 2 and 3.
5. `r² φ'(a) = F(a)`; solve the linear equation for `C`; `e^{κ a} e^{-κ a} = 1`.
6–9. Monotonicity of `exp`, division by positive numbers.
10. `1 < l_B/b <=> b < l_B` for `b > 0`.

## Novelty and prior work

Known. Results 1–5 are the classical Debye–Hückel point/finite-ion solution (Debye & Hückel, Phys. Z. 24, 185–206 (1923); textbook treatments, e.g. McQuarrie ch. 15). Results 6–10 are elementary. Nothing is claimed as new; the content is a formal proof of the radial solution and its uniqueness class.

Search record (2026-12-06): Mathlib grep for Debye/Poisson–Boltzmann (no hits); repository grep; web search for Lean formalizations (nothing found). The search may be incomplete. The 1923 paper has no DOI and was not re-read.

## Verification

`formal/Formal/Physics/DebyeHuckel.lean`. `tests/test_debye_huckel.py` checks, with high-precision numerical differentiation (mpmath), that the profile satisfies the radial equation and Gauss's law; a finite-difference boundary-value solve (float sanity check) reproduces the profile; the Debye length is rebuilt from physical constants (0.304 nm / sqrt(I) for a 1:1 salt in water at 25 C, and the ionic-strength equivalence of a 2:1 salt); cutoff and Manning boundary cases and input validation are covered.

## Scope and limitations

- The linearisation of Poisson–Boltzmann, electroneutrality, the formula for `κ²`, and the Manning limiting law are cited, not derived. The solution is valid only in the regime where the linearisation is.
- Result 4 assumes a differentiable flux; spherical symmetry and a single ion are assumed.
- No statement about real binding energies or simulations is made.
