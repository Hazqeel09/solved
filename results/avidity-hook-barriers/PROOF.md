# Ternary-complex hook effect (free-ligand parametrization) and multivalent avidity

## Setting

- *Ternary equilibrium.* Partners `A`, `B` with **total** concentrations `A_T, B_T > 0` (written `A, B` below), a bridging ligand with binary dissociation constants `K₁, K₂ > 0` and cooperativity `α > 0`. Species balance with free partner concentrations `a, b`, free ligand `L > 0` and ternary complex `x`: `A = a + aL/K₁ + x`, `B = b + bL/K₂ + x`, `x = α L a b/(K₁K₂)`. Eliminating `a, b` gives `x = κ (A − x)(B − x)` with `κ = K_eff(L) = αL/((K₁+L)(K₂+L))`. The physical root is `x = (1 + κ(A+B) − √((1+κ(A+B))² − 4κ²AB))/(2κ)`.
- **Scope of the hook statements: the variable is the FREE ligand concentration `L`.** The total ligand needed to realize a given free `L` is `L_tot = L + aL/K₁ + bL/K₂ + x`, which exceeds `L + x`. Results 1 and 3 maximize over free `L`; maximization over total ligand (where depletion matters) is **not** claimed. That `L ↦ L_tot` is monotone is not proved (the tests check it on a grid only).
- *Bivalent 4-state box.* Dimensionless `l = L/K_d`, `c = C_eff/K_d`; statistical weights: unbound `1`, singly bound `2l`, chelate `l c`, doubly occupied `l²`; `Z = 1 + (2 + c) l + l²`; chelate fraction `l c/Z`. The apparent dissociation constant is **defined** as the reciprocal of the low-ligand slope: `K_app = K_d²/(2K_d + C_eff)` (Result 4).
- *Multivalent chain (modelling assumption).* For `m` arms, one intermolecular binding with constant `K_d` followed by `m − 1` closing steps, each with association constant `C_eff/K_d`, no statistical factors: `K_m = K_d (K_d/C_eff)^{m−1}`. This is an idealization (for `m = 2` it gives `K_d²/C_eff`, larger than the 4-state `K_app`).

## Results

1. (Peak in free ligand; known in outline, see Novelty) For `α, K₁, K₂, A, B > 0`, with `L* = √(K₁K₂)` and `κ* = α/(√K₁ + √K₂)²`: `K_eff(L*) = κ*`; for all `L > 0`, `K_eff(L) ≤ κ*` with equality iff `L = L*`; `K_eff(L*e^u) = K_eff(L*e^{−u})` and the same for the root `x`; `x(L) ≤ x(L*)` with equality iff `L = L*`; `x(L)/min(A,B) ≤ κ* max(A,B)/(1 + κ* max(A,B))`; and for `A = B`, `x(L*)/A = (2κ*A + 1 − √(4κ*A + 1))/(2κ*A)`. Lean: `Formal.Biophysics.AvidityHook.ternary_hook_peak_symmetry`.
2. (Species model and mass balance) For `L > 0` and `x` the physical root: `x` is the only solution of `y = κ(A − y)(B − y)` with `0 ≤ y < min(A,B)`; with `a = (A−x)K₁/(K₁+L)`, `b = (B−x)K₂/(K₂+L)`: `a, b > 0`, `x = αLab/(K₁K₂)`, `A = a + aL/K₁ + x`, `B = b + bL/K₂ + x`, and `L + x < L + aL/K₁ + bL/K₂ + x`. Lean: `ternary_mass_balance`. (The uniqueness statement in the Lean theorem is for `y ≥ 0` with `y < A`, `y < B`.)
3. (Window and cooperativity threshold) With `ρ = (K₁+K₂)/√(K₁K₂)`: `ρ ≥ 2` with equality iff `K₁ = K₂`; `K_eff(L*e^u)/K_eff(L*) = (ρ+2)/(ρ+2cosh u)`; for `0 < τ ≤ 1`, `K_eff(L*e^u) ≥ τκ*` iff `cosh u ≤ 1 + (1−τ)(ρ+2)/(2τ)` (for `τ = 1/2` and `ρ = 2` this is exactly `cosh u ≤ 3`); `cosh u ≤ 3` implies `K_eff ≥ κ*/2`; and for `κ₀ > 0`, some `L > 0` has `K_eff(L) ≥ κ₀` iff `α ≥ κ₀(√K₁ + √K₂)²`. Lean: `hook_window_cooperativity`.
4. (4-state box) `Z − 1 = L(1/K_app + L/K_d²)` for `L > 0` (so `1/K_app` is the low-ligand slope) and chelate fraction `= l c/Z`: Lean `bivalent_partition_low_ligand`. For `K_d, C_eff > 0`: `K_d/K_app = 2 + C_eff/K_d`; if `C_eff ≤ 2K_d` then `K_d/K_app ≤ 4`; if `C_eff ≥ 2K_d` then `K_d²/(2C_eff) ≤ K_app < K_d²/C_eff`; the chelate fraction equals `C_eff/(C_eff + 4K_d)` at `L = K_d`, is `≤` that value for all `L > 0` with equality iff `L = K_d`; and it exceeds `1/2` iff `C_eff > 4K_d`. Lean: `bivalent_chelate_avidity_law`.
5. (Selectivity) For `0 < K₁ < K₂`, `C_eff > 0`, `S_mono = K₂/K₁`, `S_biv = K_app(K₂)/K_app(K₁)`: `S_biv = S_mono²(2K₁ + C_eff)/(2K₂ + C_eff)`; `S_mono < S_biv < S_mono²`; `(S_biv − S_mono)/(S_mono² − S_mono) = C_eff/(C_eff + 2K₂)`; at `C_eff = 2√(K₁K₂)`, `S_biv² = S_mono³`. Lean: `avidity_selectivity_ceiling`.
6. (Multivalent threshold; under the chain assumption) For `m ≥ 2`: `K_m < K_d` iff `K_d < C_eff`; when `K_d < C_eff`, `−ln(K_m/K_d)/m = ((m−1)/m) ln(C_eff/K_d) < ln(C_eff/K_d)`; `K_m(K_d')/K_m(K_d) = (K_d'/K_d)^m`. Lean: `multivalent_chelate_threshold`, with `multivalentKd_chain` recording `K_m = K_d/(C_eff/K_d)^{m−1}` and `K_2 = K_d²/C_eff`. **The threshold `C_eff > K_d` is an artefact of the stepwise-closing idealization**: in the 4-state box, `K_app = K_d²/(2K_d + C_eff) < K_d` for every `C_eff > 0`, so the box shows no such threshold; `multivalentKd_chain` only rewrites the definition.

## Proofs

1. `K_eff(L) = α/((√K₁ + √K₂)² + (√L − √(K₁K₂)/√L)²)` (completing the square in the denominator `(K₁+L)(K₂+L)/L`), so the maximum is at `L = L*`; `L ↦ L*²/L` swaps `L*e^u` and `L*e^{−u}`. The root is strictly increasing in `κ` (the function `x − κ(A−x)(B−x)` is increasing in `x` and decreasing in `κ`), giving the peak and equality conditions. The ceiling: `x ≤ κ(A−x)(B−x)` with `x < min` gives `x/min ≤ κ max/(1+κ max)` and monotonicity in `κ`. The `A = B` case solves the quadratic.
2. Both `x` and `y` satisfy `κt² − (1 + κ(A+B))t + κAB = 0`, so `(y−x)(κ(y+x) − S) = 0`; the other root has `κ y = S − κ x > κ B`, contradicting `y < B`. The identities are field algebra.
3. `(K₁+L)(K₂+L)/L = K₁ + K₂ + L + K₁K₂/L`, which at `L = L*e^u` equals `K₁ + K₂ + 2L* cosh u`; dividing by its value at `u = 0` gives the cosh form. The threshold is a rearrangement. `K_eff ≥ κ₀` at some `L` iff `κ* ≥ κ₀` by Result 1.
4. `Z − 1 = (2 + c)l + l²` and `1/K_app = (2K_d + C_eff)/K_d²`. The chelate fraction `lc/(1 + (2+c)l + l²)`: `1 + (2+c)l + l² ≥ (4 + c)l` by AM-GM (`1 + l² ≥ 2l`), with equality iff `l = 1`.
5. Field algebra from the definition of `K_app`; the sandwich uses `K₂ > K₁`; the midpoint uses `(2K₁+C_eff)/(2K₂+C_eff)` at `C_eff = 2√(K₁K₂)`.
6. `(K_d/C_eff)^{m−1} < 1` iff `K_d < C_eff`; logarithms of the power; ratios of powers.

## Novelty and prior work

Status: **known** (formalization and re-derivation of established models, with elementary corollaries).

- Three-body equilibria and the hook effect: Douglass et al. 2013 (main text, quadrant I discussion, and SI eq. S34) show that the total bridging-species concentration at the ternary maximum reduces to `(K_AB K_BC)^{1/2}` when the dissociation constants are much larger than the partner concentrations, i.e. when free ligand ≈ total ligand. Result 1 is the exact free-ligand version of that optimum, with symmetry, ceiling and uniqueness. Douglass et al. also show that there is no algebraic solution for cooperativity `α ≠ 1` and give an inverse expression (their eq. 6), and they define a critical cooperativity `α_crit` (their eq. 7), which is prior work for the cooperativity threshold in Result 3. Roy, Rosenmund and Stefan 2017 treat cooperativity and the hook effect.
- Multivalent thermodynamics with an effective molarity: Mammen, Choi and Whitesides 1998; Kitov and Bundle 2003.
- The cosh-window formula (Result 3) and the selectivity formulas (Result 5) are elementary algebraic consequences of the cited models. No source stating them in this form was located; this is reported as a negative search result, not as a claim of novelty.

Search record, 2026-12-06: three web queries (hook-effect optimum at the geometric mean of two dissociation constants; bivalent selectivity with effective molarity; Lean/Mathlib formalizations of related finite equilibria). They returned Douglass et al. 2013, Roy et al. 2017 and multivalency reviews, and no matching closed form for Result 5. No arXiv, Google Scholar or GitHub tracker search was run, so the record is thin and may be incomplete.

## Verification

- Lean: `formal/Formal/Biophysics/AvidityHook.lean` (checked on the project pod; no `sorry`).
- Python (`solved/avidity_hook.py`, `tests/test_avidity_hook.py`): exact rational bisection of the species equation as an independent oracle for the quadratic root (agreement to 1e-9 with the closed form on random inputs); exact mass-balance residuals at 200 bisection steps; a grid scan over free ligand with a total-ligand monotonicity check and a check that `x` peaks at `L*` (a finite check, not a proof); the 4-state partition identity at small `L`; stepwise-closing model against the closed form; earlier exact rational examples for the selectivity and avidity formulas; invalid inputs.

## Scope and limitations

- Free-ligand parametrization only; see Setting. Monotonicity of total ligand in free ligand, and hence the location of the hook peak in total-ligand units, is not proved.
- `K_app` is defined from the low-ligand slope of the box; the box weights are a modelling choice (identical sites, statistical factor 2, no further cooperativity).
- The `m`-valent formula is the stepwise-closing idealization above; its threshold `C_eff > K_d` does not appear in the 4-state box (see Result 6).
- No claim about any drug-design, degrader or assay performance.
