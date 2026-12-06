# Minnaert bubble resonance and stage-structured R0: two textbook computations

This entry joins two unrelated topics: (A) acoustics of a gas bubble in a liquid, (B) a stage-structured
population model. Everything here is a known textbook computation; the entry is a Lean formalization
and an exact-arithmetic test suite, not new mathematics.

## Setting

**Part A (Minnaert 1933).** Spherical gas bubble of equilibrium radius `R > 0` in an incompressible
liquid of density `rho > 0`; gas pressure `P0 > 0`, polytropic law `p V^gamma = const` (`gamma > 0`);
surface tension and viscosity neglected. Modelling assumptions taken as hypotheses (not derived in Lean):
(i) the force on the wall is the wall area `4 pi (R+x)^2` times the pressure excess over the ambient pressure `P0` (ambient pressure equals the equilibrium gas pressure; no surface tension), (ii) the effective radial mass of the liquid is `m = 4 pi rho R^3` (kinetic energy of the radial flow
`r' = R^2 R'/r^2`; the integral is not formalized), (iii) small oscillations obey `omega^2 = k/m`, and (iv) `H(r, zeta) = 1/sqrt((1-r^2)^2 + (2 zeta r)^2)`
is the steady-state magnification factor of a damped harmonic oscillator, `r = f/f0`, damping ratio
`zeta > 0` (taken as the definition of `H`).

**Part B (Leslie 1945; Caswell 2001).** `m >= 0` juvenile stages with survival probabilities
`s_1, ..., s_m` to the next stage, one adult stage with per-step survival `0 <= s_A < 1` and fecundity `F`
per adult per step. `S = prod s_j`. Elasticity of a function `g(x)` in `x` is `(x/g) dg/dx`. This is the
elasticity of `R0`, not of the growth rate `lambda`; the two share the threshold `R0 = 1 <-> lambda = 1`
but not their elasticity values (Caswell 2001, chapter on sensitivity and elasticity analysis; the threshold equivalence is from the net-reproductive-number theory, Cushing and Zhou 1994, Nat. Resour. Model. 8).
The Euler-Lotka function is `Phi(x) = sum_{a<n} c_a x^{-(a+1)}`, `c_a >= 0`, some `c_{a0} > 0`.

## Results

1. (Minnaert 1933) Stiffness. The gas pressure under wall displacement `x`,
   `p(x) = P0 (1 + x/R)^(-3 gamma)`, has `p'(0) = -3 gamma P0 / R`. `minnaert_stiffness_derivative`.
2. (Minnaert 1933) The wall force `4 pi (R+x)^2 (p(x) - P0)` has derivative `-12 pi gamma P0 R` at `x = 0`
   (product rule; `p(0) = P0`), so the restoring constant is `k = 12 pi gamma P0 R`.
   `minnaert_wall_force_derivative`.
3. (Minnaert 1933; Leighton 1994, The Acoustic Bubble, chapter on bubble dynamics) If `k` is the restoring constant of the wall force
   (`HasDerivAt wallForce (-k) 0`) and `m = 4 pi rho R^3`, then `k = 12 pi gamma P0 R`,
   `sqrt(k/m)/(2 pi) = C_M / R`, `C_M = sqrt(3 gamma P0 / rho)/(2 pi) > 0`, so `f R = C_M`.
   `minnaert_frequency`. Derived in Lean: `k` and the algebra; assumed: items (i)-(iii) of the Setting.
4. (Elementary) For `0 < Rmin <= Rmax` and `C > 0`: `R |-> C/R` is strictly decreasing on `(0, inf)`; for `R > 0`,
   `R in [Rmin, Rmax] <-> C/R in [C/Rmax, C/Rmin]`; every `f` in the band is attained at the radius `C/f`.
   `minnaert_sweep_band`.
5. (Standard second-order response; Leighton 1994) For `zeta > 0`: `H(1) = 1/(2 zeta)`; for `k > 1` and
   `r >= k`: `H(r) <= 1/(k^2 - 1)`. The value `1/(2 zeta)` is the value at `r = 1`, not the maximum of `H`
   (for `zeta < 1/sqrt 2` the maximum is at `r^2 = 1 - 2 zeta^2`), and the bound is not claimed sharp.
   `magnification_bounds`. If the drive frequency is `C/Rres` and `R >= k Rres`, then
   `r = (C/Rres)/(C/R) = R/Rres >= k`. `drive_ratio_of_radius`.
6. (Cushing and Zhou 1994; Caswell 2001, net reproductive rate; Lotka 1907, Sharpe and Lotka 1911 for the renewal setting) For `0 <= s_A < 1`, the expected lifetime offspring
   `sum_{t>=0} F S s_A^t` converges to `F S/(1 - s_A) = R0`, and `R0 < 1 <-> F S < 1 - s_A`.
   `leslie_r0_geometric`.
7. (Elementary) Multiplying one juvenile survival by `1 - mu` multiplies `R0` by `1 - mu`.
   `leslie_r0_juvenile_scaling`.
8. (Caswell 2001, elasticity analysis; for `R0`, not `lambda`) For `F, S > 0`, `0 < s_A < 1`: the elasticity of `R0` in a juvenile
   survival (through `S`) is `1`; in `s_A` it is `s_A/(1 - s_A)`; the two are equal iff `s_A = 1/2`, the
   adult one is smaller iff `s_A < 1/2` and larger iff `s_A > 1/2`. The derivatives are `HasDerivAt` facts.
   `r0_elasticities`. (A crossover of the ordering at `1/2`; there is no phase transition in any
   physical sense.)
9. (Lotka 1907; Sharpe and Lotka 1911; Caswell 2001, Euler-Lotka equation) `Phi` is strictly decreasing on `(0, inf)`, has exactly
   one positive root `lambda` of `Phi(lambda) = 1`, and `lambda < 1 <-> Phi(1) < 1`,
   `1 < lambda <-> 1 < Phi(1)`. `euler_lotka_root`.

## Proofs

(1) `x |-> 1 + x/R` has derivative `1/R`; apply the chain rule for real powers at `1`.
(2) Product rule: `d/dx[4 pi (R+x)^2] = 8 pi R` multiplies `p(0) - P0 = 0`, and `4 pi R^2 p'(0) = -12 pi gamma P0 R`.
(3) Uniqueness of the derivative gives `k = 12 pi gamma P0 R`; `k/m = 12 pi gamma P0 R/(4 pi rho R^3) = (3 gamma P0/rho)/R^2`; take square roots and divide by `2 pi`.
(4) Division by positive reals reverses order; the preimage of `f` is `C/f`.
(5) At `r = 1` the radicand is `(2 zeta)^2`. For `r >= k > 1`, `(r^2 - 1)^2 >= (k^2 - 1)^2`, so the radicand
is at least `(k^2 - 1)^2` and `H <= 1/(k^2 - 1)`.
(6) Geometric series `sum s_A^t = 1/(1 - s_A)`.
(7) Factor the product at the modified index.
(8) `d/dS (F S/(1-s_A)) = F/(1-s_A)` gives `S/R0 * F/(1-s_A) = 1`; `d/ds_A (F S/(1-s_A)) = F S/(1-s_A)^2`
gives `s_A/R0 * F S/(1-s_A)^2 = s_A/(1-s_A)`; compare `s_A/(1-s_A)` with `1`.
(9) Each term is strictly decreasing when `c_a > 0` and non-increasing otherwise. Existence: `Phi` is
continuous on `[lo, hi]` with `lo = min(1, c_{a0})/2` (where `Phi(lo) >= c_{a0}/lo > 1`) and `hi = sum c + 2`
(where `Phi(hi) <= sum c / hi < 1`); apply the intermediate value theorem. Uniqueness: strict monotonicity.
The sign law follows from strict monotonicity compared at `1`.

## Novelty and prior work

Known. Results 1-5: Minnaert 1933; Leighton, The Acoustic Bubble (1994); Brennen, Cavitation and Bubble
Dynamics (1995). Results 6-9: Lotka 1907; Sharpe and Lotka 1911; Leslie 1945 (matrix model; it does not treat
`R0` or elasticities); Caswell, Matrix Population Models, 2nd ed. (2001). Section numbers of the books were not
checked. Crossref titles of the journal sources were checked on 2026-12-06. No originality is claimed.

## Verification

Lean module `formal/Formal/Biophysics/BubbleStage.lean`. Python `solved/bubble_stage.py`,
`tests/test_bubble_stage.py`: exact `R0` is compared with the next-generation matrix computed by
exact Gauss-Jordan elimination on the stage matrix; geometric partial sums with exact tail; elasticities
against sympy differentiation; the stiffness against an mpmath numerical derivative of the polytropic
pressure; `1/H^2` against the real and imaginary parts of the oscillator response; the Euler-Lotka root
by exact rational bisection with strict-monotonicity grid checks; a float power-iteration sanity check
of a Leslie matrix (labelled non-certificate); `f R ~ 3.26 m/s` for air in water.

## Scope and limitations

Not formalized: the radial kinetic-energy integral giving `m`, the derivation of `H` from the
Rayleigh-Plesset equation or from the oscillator ODE, the identification of the Euler-Lotka root with the
dominant eigenvalue of a Leslie matrix (the Python test checks one instance in floats), and elasticity of
`lambda`. Surface tension, viscosity and compressibility are ignored. No claim about any application
(for example selective bubble rupture) is made.
