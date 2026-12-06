# Velocity-Verlet and explicit Euler for the harmonic oscillator, and the variance fixed point of a discrete Ornstein–Uhlenbeck step

**Scope: the one-dimensional unit-mass harmonic oscillator `x'' = −ω² x` only.** Nothing below is a statement about anharmonic or many-body molecular dynamics, thermostats such as BAOAB as a whole, or ergodicity.

## Setting

State `(x, v) ∈ ℝ²`, parameters `ω, h > 0` (frequency, step size). Energy `E(x, v) = (v² + ω² x²)/2`.

* **Explicit Euler:** `(x, v) ↦ (x + h v, v − h ω² x)`.
* **Velocity-Verlet:** `x' = x + h v − (h²/2) ω² x`, `v' = v − (h/2) ω² (x + x')`. This is the matrix map `M (x, v)ᵀ` with `M = [[c, h], [d, c]]`, `c = 1 − ω²h²/2`, `d = −ω² h (1 − ω²h²/4)`.
* **Shadow form** `H̃(x, v) = v²/2 + (ω²/2)(1 − ω²h²/4) x²`.
* **Variance recursion (modelling assumption):** for a velocity `v` of variance `s` and noise `ξ` independent of `v` with mean `0` and variance `1`, the step `v' = γ v + σ ξ` gives `Var v' = γ² s + σ²` (independence is assumed, not formalized). `v_T = k_B T/m > 0`, `|γ| < 1`, `σ² ≥ 0`.

## Results

1. (Euler energy growth.) `E(x + hv, v − hω²x) = (1 + ω²h²) E(x, v)`; for `ω, h ≠ 0` and `E(x,v) > 0` it is strictly larger. After `n` steps the factor is `(1 + ω²h²)^n`. `euler_energy_blowup`, `euler_energy_iter`.
2. `det M = 1` for all `ω, h`. `verlet_symplectic_det`.
3. (Defining form.) `v' = v − (h/2) ω² (x + x')` with `x'` as above equals the second row of `M`. `verletV_eq`.
4. `H̃` is invariant under one Verlet step, hence under `n` steps. `verlet_shadow_invar`, `verlet_shadow_iter`.
5. (Trace criterion.) For `ω, h > 0`: `tr M = 2 − ω²h²`; `1 − ω²h²/4 > 0 ⟺ ωh < 2`; `|tr M| < 2 ⟺ ωh < 2`; `tr M < −2 ⟺ ωh > 2`. `verlet_stab_cutoff`.
6. (Instability for `ωh > 2`.) There is a real `λ` with `|λ| > 1` such that `(h, λ − c)` (nonzero as `h > 0`) satisfies `M (h, λ − c)ᵀ = λ (h, λ − c)ᵀ`; `n` steps from this vector multiply it by `λ^n`. `verlet_unstable_eigen`, `verletIter_eigen`.
7. (Fixed point of the variance recursion.) For `|γ| < 1`, `v_T > 0`: `γ² v_T + σ² = v_T ⟺ σ² = (1 − γ²) v_T`, and `(1−γ²) v_T > 0`. `langevin_fdt_balance`.

## Proofs

**1, 2, 3, 4** are polynomial identities (`ring`); the `n`-step statements are inductions on `n`.

**5.** With `u = ωh > 0`: `1 − u²/4 > 0 ⟺ u² < 4 ⟺ u < 2`; `tr M = 2c = 2 − u²`, so `|2 − u²| < 2 ⟺ 0 < u² < 4`; `2 − u² < −2 ⟺ u² > 4`.

**6.** For `ωh > 2`, `c < −1`. Put `s = √(c² − 1)` and `λ = c − s < c < −1`. Since `h·d = c² − 1` (this is `det M = 1`), one checks `c h + h(λ − c) = λ h` and `d h + c(λ − c) = λ(λ − c)`, the latter being equivalent to `λ² − 2cλ + 1 = 0`, i.e. `(c − s)² − 2c(c − s) + 1 = s² − (c² − 1) = 0`.

**7.** Rearrangement; positivity from `γ² < 1`.

## Novelty and prior work

Known. The Euler energy growth factor, the symplectic character of Verlet, the existence of a modified (shadow) quadratic invariant, and the step-size stability limit `ωh < 2` for the harmonic oscillator are textbook material: Hairer, Lubich and Wanner, *Geometric Numerical Integration* (Springer, 2nd ed. 2006), Chapter I (examples of Euler, Störmer–Verlet), Chapter VI (symplectic integrators) and Chapter IX (backward error analysis); Verlet (1967) for the scheme. The Ornstein–Uhlenbeck variance recursion is elementary. Exact section numbers were not checked. No novelty is claimed.

Searched (2026-12-06): Crossref title lookups for the cited books and papers; this repository; Mathlib (no Verlet or symplectic-integrator development found).

## Verification

Lean: `formal/Formal/Physics/SymplecticMD.lean`. Python (`solved/symplectic_md.py`, `tests/test_symplectic_md.py`), exact `Fraction` arithmetic:

* Velocity-Verlet written in its defining force form (`a = −ω²x`, `x' = x + hv + h²a/2`, `v' = v + h(a + a')/2`) agrees with the matrix form on 200 random inputs.
* `det M = 1`, `tr M = 2 − ω²h²` on 100 random parameter pairs; `H̃` conserved for 40 steps on several `(ω, h)`; true energy is not conserved.
* Euler energy factor `(1 + ω²h²)^n` for `n ≤ 7` and on random parameters.
* Rational eigenpair for `ω = 5/2, h = 1` (`λ = −4`): iterates equal `λ^n` times the eigenvector exactly. A bounded orbit for `ωh = 3/2`. At `ωh = 2` the matrix is `[[−1, 1], [0, −1]]` and `|x_n| = n` grows linearly, so the boundary is not stable even though `|tr M| = 2` is not covered by result 5.
* Variance fixed point by exact enumeration of a two-point velocity and a two-point noise distribution (`γ = 3/5`, `σ = 4/5`), and the wrong noise values change the variance.

## Scope and limitations

* Harmonic oscillator, unit mass, one degree of freedom. The shadow form `H̃` is an exact invariant here only because the force is linear.
* Result 5 says nothing at the boundary `ωh = 2` (see the test above: linear growth). Instability for `ωh > 2` is stated through an eigenvector (result 6), not as a bound for every initial condition.
* Result 7 concerns the fixed point of the variance map; stationarity of the full Gaussian distribution, mean zero, and independence of the noise are not formalized.
