# SIR peak from the ODE, Michaelis–Menten exposure, antiviral threshold algebra, and the Moran fixation probability as the unique harmonic function

## Setting

- **Antiviral threshold.** `R₀ > 0` basic reproduction number, efficacy `ε`. Combined efficacy of two independent inhibitors is *defined* by Bliss independence `1 − (1−ε₁)(1−ε₂)` (modelling assumption; Bliss 1939).
- **SIR ODE.** `S' = −β S I`, `I' = β S I − γ I`, `β, γ > 0`, on `[0,∞)` (`HasDerivAt` at every `t ≥ 0`; since `HasDerivAt` is two-sided, at `t = 0` this requires the solution to be defined and differentiable on a neighbourhood of `0`, e.g. extended slightly to negative times), with `S(t) > 0`. `R₀ = β S(0)/γ`.
- **Michaelis–Menten elimination.** `C' = −V C/(K + C)` on `[0,∞)` with `V, K > 0`, `C ≥ 0`.
- **Moran chain.** Population `N ≥ 1`, mutants `i ∈ {0..N}`, mutant fitness `r > 0`, wild type 1. One step: `P(i→i+1) = r i (N−i) / ((r i + N − i) N)` (`moranUp`), `P(i→i−1) = (N−i) i / ((r i + N − i) N)` (`moranDown`), otherwise stay; `0` and `N` absorbing. `x : ℕ → ℝ` satisfies the *first-step equations* (`MoranFirstStep`) if for `0 < i < N`: `x_i = up_i x_{i+1} + down_i x_{i−1} + (1 − up_i − down_i) x_i`. The closed form `moranFix r N i = (1 − r^{−i})/(1 − r^{−N})` (`r ≠ 1`), `i/N` (`r = 1`).

## Results

1. `antiviral_r0_clearance`: `(1−ε)R₀ < 1 ⇔ 1 − 1/R₀ < ε`; for `ε₁, ε₂ ∈ (0,1)`, `max(ε₁,ε₂) < 1 − (1−ε₁)(1−ε₂) < 1`. (Algebra.)
2. `sir_first_integral`: for a solution as in the Setting, `S + I − (γ/β) ln S` is constant on `[0,∞)`. `sir_peak_infected_ode`: for all `t ≥ 0`, `I(t) ≤ S(0) + I(0) − (γ/β)(1 + ln R₀)`, and equality holds iff `S(t) = γ/β` (Kermack–McKendrick 1927). `sir_ceiling_at_zero_iff`: `I(0)` equals the ceiling iff `β S(0) = γ`. `sir_peak_from_invariant` is the algebraic step with the invariant as a hypothesis.
3. `mm_auc_finite_time`: `∫₀ᵀ C = (K(C(0) − C(T)) + (C(0)² − C(T)²)/2)/V` for `T ≥ 0`. `mm_auc_total`: if moreover `C(t) → 0`, then `∫₀ᵀ C → (C₀/V)(K + C₀/2)`, `C₀ = C(0)`. `mm_auc_superproportional`: for the function `AUC(C) = (C/V)(K + C/2)` and `α > 1`, `AUC(αC₀) − α AUC(C₀) = α(α−1)C₀²/(2V) > 0`.
4. (Moran 1958.) `moranFix_harmonic`: `moranFix r N 0 = 0`, `moranFix r N N = 1`, and for `0 < i < N`, `x_i = (r/(r+1)) x_{i+1} + (1/(r+1)) x_{i−1}` (jump-chain form). `moran_fixation_unique`: for `N ≥ 1`, `r > 0`, `moranFix r N` satisfies boundary values and the first-step equations of the chain, and every `x` with `x 0 = 0`, `x N = 1` and the first-step equations equals `moranFix r N i` for `0 ≤ i ≤ N`.
5. `moran_beneficial_limit`: for `r > 1`, `N ≥ 1`: `moranFix r N 1 > 1 − 1/r` and `moranFix r (N+1) 1 < moranFix r N 1`.

## Proofs

1. Elementary inequalities.
2. `d/dt[S + I − (γ/β) ln S] = −βSI + βSI − γI − (γ/β)(−βSI/S) = 0`; a function with zero right-derivative on `[0,T]` is constant. Then put `T₀ = S(0)`: `T₀/R₀ = γ/β` and the minimum of `T − (T₀/R₀) ln T` is at `T = T₀/R₀` (from `ln t ≤ t − 1`, strict for `t ≠ 1`), giving the ceiling and the equality case. *Attainment:* equality at a time `t` is equivalent to `S(t) = γ/β`. At `t = 0` this means `R₀ = 1` (`sir_ceiling_at_zero_iff`), so for `R₀ = 1` the ceiling is attained at `t = 0`. For `R₀ > 1` and `I(0) > 0` one expects `S` to cross `γ/β` at some `t > 0` (then `I` peaks there and the ceiling is attained); this is not proved here. With `I(0) = 0` the solution has `I ≡ 0` and `S` constant (by uniqueness of ODE solutions), so the ceiling (which is `S(0) − (γ/β)(1 + ln R₀) > 0` for `R₀ ≠ 1`) is not attained unless `R₀ = 1`.
3. `F(s) = (K(C₀ − C(s)) + (C₀² − C(s)²)/2)/V` has `F' = −(K + C)C'/V = C`; the fundamental theorem of calculus gives the finite-time identity (`C` is continuous, hence integrable). The limit follows by continuity of the formula under `C → 0`; `C → 0` is a hypothesis (modelling assumption), not derived. Super-proportionality: algebra.
4. For `0 < i < N` the two transition probabilities satisfy `up_i = r · down_i` with `down_i > 0`, so the first-step equation is equivalent to `r(x_{i+1} − x_i) = x_i − x_{i−1}`. By induction, any solution with `x_0 = 0` equals `x_1 · s_i`, `s_i = Σ_{j<i} r^{−j}`. Imposing `x_N = 1` fixes `x_1 = 1/s_N`, so the solution is unique; `moranFix` is a solution (from the harmonic recurrence, which is checked directly from the closed form), hence equals it.
5. Direct comparison of the closed forms (`r⁻¹ < 1`, denominators `1 − r^{−N}` increase with `N`).

## Novelty and prior work

All results are textbook: Kermack–McKendrick (1927); Moran (1958; the birth–death first-step analysis is standard, e.g. Ewens, *Mathematical Population Genetics* I, §3.2); Bliss (1939) for independence; Michaelis–Menten kinetics. Novelty `known`. Search record (2026-12-06): web searches for Lean/Isabelle/Coq formalizations of Moran-process fixation probability and of CRN/epidemic ODE results found none; a grep of Mathlib for "Moran process" found none; a GitHub repository/code search returned nothing for these terms. The search may be incomplete.

## Verification

Lean module `formal/Formal/Biophysics/ViralMoran.lean`. `tests/test_viral_moran.py`: the closed form equals the exact `Fraction` Gauss–Jordan solution of the chain's first-step equations (`r ∈ {1/3,…,7}`, `N ∈ {1,…,14}`); transition probabilities satisfy `up = r·down`, are `0` on absorbing states and sum to at most 1; perturbed solutions violate the equations; invalid inputs. RK4 sanity checks (floating point, not certificates): the SIR invariant is constant, the numerical peak matches the ceiling for `R₀ > 1` and stays strictly below it for `R₀ < 1`, and the Michaelis–Menten trapezoid exposure matches `(C₀/V)(K + C₀/2)` and the super-proportional excess.

## Scope and limitations

- The identification of `moranFix` with the probability that a stochastic process is absorbed at `N` is not formalized; what is proved is that it is the unique solution of the first-step (boundary-value) equations. No martingale or absorption argument is formalized.
- Attainment of the SIR ceiling at a time `t > 0` is not proved (see Proofs 2); at `t = 0` it holds iff `R₀ = 1`. Existence of solutions of the ODEs is not proved; they are hypotheses.
- `C(t) → 0` is a hypothesis in `mm_auc_total`. The Bliss combination rule is a definition.
- Clinical or drug-design conclusions are not claimed.
