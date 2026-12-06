# Tight-binding Morrison kinetics, pulse-plus-washout occupancy, a toy delayed-suppression model, and periodic dosing

## Setting

All quantities are real; every "model" below is a stated modelling assumption, not a claim about any real system.

- *Morrison model.* Total enzyme `E > 0`, total inhibitor `I ≥ 0`, inhibition constant `K > 0`; the complex `x` satisfies `(E − x)(I − x) = K x`.
- *One-site binding kinetics.* Occupancy `θ(t)` obeys `θ' = k_on L (1 − θ) − k_off θ`, with `K_d = k_off/k_on`, constant ligand `L > 0` on `[0, T]` and `L = 0` afterwards, `θ(0) = 0`. Write `θ_eq = L/(L + K_d)`, `k_obs = k_off(1 + L/K_d)`.
- *Toy growth model* (modelling assumption). `V(t) = V₀ e^{rt}`, `r > 0`; from time `t₀ ≤ T_p` the rate is `r(1 − ε)`, `0 < ε ≤ 1`.
- *Periodic dosing model* (modelling assumption). A bolus adds `C₀ > 0`, concentration decays as `e^{−k_e t}`, doses every `τ > 0`. The steady state is the periodic solution: `C_max = C_min + C₀`, `C_min = C_max e^{−k_e τ}`, i.e. `C_max = C₀/(1 − e^{−k_e τ})`; `C_avg = C₀/(k_e τ)` is the time average of the dose profile.
- *Langmuir occupancy* `θ(c) = c/(c + K_d)` of a schedule with weights `w_i ≥ 0`, `Σ w_i = 1`, concentrations `0 ≤ c_i ≤ c_max`.

## Results

1. (Morrison 1969) With `x = (E + I + K − √((E+I+K)² − 4EI))/2` (`morrisonComplex`): `0 ≤ x < E`, `x ≤ I`, `(E − x)(I − x) = K x`; `x = E/2` iff `I = K + E/2`; `((K+E/2) − K)/K = E/(2K)`; and for `K₁ < K₂`, `(K₂+E/2)/(K₁+E/2) < min(K₂/K₁, 1 + 2(K₂−K₁)/E)`. Lean: `Formal.Biophysics.KineticsResidence.morrison_resolution`.
2. (Uniqueness of the physical root) Any `y ≤ I` with `(E − y)(I − y) = K y` equals `morrisonComplex E I K`. Lean: `morrison_root_unique`.
3. (Explicit solution of the one-site ODE; Copeland–Pompliano–Meek 2006 for the setting) `pulseOcc` `= θ_eq(1 − e^{−k_obs t})` has `pulseOcc 0 = 0` and satisfies `θ' = (k_off/K_d) L (1 − θ) − k_off θ`. Lean: `pulseOcc_ode`. The washout solution is `θ(T) e^{−k_off(t−T)}`.
4. (Area under occupancy; `T > 0` is required for the bounds and the monotonicity, which fail at `T = 0` and `T < 0`) `∫₀ᵀ pulseOcc + ∫_T^∞ θ(T) e^{−k_off(t−T)} dt = totalAUO` (no sign condition on `T` needed). For `T > 0` and every `k_off > 0`: `totalAUO = θ_eq T + θ_eq² (1 − e^{−k_obs T})/k_off` and `θ_eq T < totalAUO < (L/K_d) T`; at fixed `K_d`, for `0 < k₁ < k₂`: peak occupancy at `T` with `k₁` is strictly smaller than with `k₂`, while `totalAUO(k₂) < totalAUO(k₁)`. Lean: `totalAUO_eq_integral`, `residence_auo_law` (the latter assumes `0 < T`).
5. (Toy model) `log(V_untreated/V_treated) = ε r (T_p − t₀)`; a log-reduction `Δ` is reached iff `t₀ ≤ T_p − Δ/(ε r)`; if `t₀ > T_p − Δ/r` no `ε ≤ 1` reaches `Δ`. Lean: `delayed_growth_suppression`. This is elementary algebra about the stated toy model; no application claim is made. (The earlier "sunk-burden" part, which was a trivial inequality, was removed.)
6. (Periodic dosing) With the steady state above and `C_eff < C_tox`: `C_max/C_min = e^{k_e τ}`, `C_max − C_min = C₀`, `C_min < C_avg < C_max`, and some dose `C_dose > 0` keeps the steady state in `[C_eff, C_tox]` iff `τ ≤ ln(C_tox/C_eff)/k_e`. Lean: `dosing_window_ceiling`.
7. (Jensen gap; elementary) `θ(c̄) − Σ w_i θ(c_i) = (K_d/(c̄+K_d)²) Σ w_i (c_i − c̄)²/(c_i + K_d) ≥ (K_d/((c̄+K_d)²(c_max+K_d))) Var_w(c) ≥ 0`, with equality of the two sides of `Σ w_i θ(c_i) ≤ θ(c̄)` iff `c_i = c̄` whenever `w_i > 0`. Lean: `infusion_dominance`.

## Proofs

1. The quadratic `x² − (E+I+K)x + EI = 0` has discriminant `(E−I)² + 2K(E+I) + K² > 0`; the smaller root is `x`. The bounds follow from comparing squares with `S − 2E`, `S − 2I` (`S = E+I+K`). At `x = E/2` the equation gives `I = K + E/2`, and conversely the discriminant is then `(E/2 + 2K)²`. The ratio inequalities are cross-multiplications.
2. For two solutions `x, y`: `(y − x)(y + x − S) = 0`. If `y ≠ x` then `y = S − x = (E − x) + I + K > I`, contradicting `y ≤ I`.
3. Direct differentiation; `L/(L+K_d) · k_on L-terms` cancel because `k_on L = k_obs θ_eq`.
4. Fundamental theorem of calculus with antiderivative `θ_eq(t + e^{−k_obs t}/k_obs)` on `[0, T]` and `∫_T^∞ e^{−k_off t} dt = e^{−k_off T}/k_off`. The sandwich uses `1 − e^{−u} < u`; monotonicity uses strict convexity of `e^{−u}` (`(1 − e^{−u})/u` is strictly decreasing).
5. Exponents subtract: `r T_p − (r t₀ + r(1−ε)(T_p − t₀)) = ε r (T_p − t₀)`; the threshold is a division by `ε r > 0`; `ε ≤ 1` gives the wall.
6. Direct algebra; `C_min < C_avg` is `1 + u < e^u`, `C_avg < C_max` is `1 − e^{−u} < u` with `u = k_e τ`; the iff uses `ln` monotonicity.
7. Rewrite `θ(c̄) − θ(c_i)` as `K_d/(c̄+K_d)² · ((c_i − c̄)²/(c_i+K_d) − (c_i − c̄))` and use `Σ w_i (c_i − c̄) = 0`; the lower bound uses `c_i + K_d ≤ c_max + K_d`.

## Novelty and prior work

Status: **known**. Results 1–2: Morrison 1969 (quadratic form; root selection is standard). Result 3–4: standard one-site binding kinetics (relation of residence time and occupancy discussed in Copeland–Pompliano–Meek 2006); the area identity is an elementary integral of the exponential solutions. Result 6: elementary geometric-series accumulation for linear first-order elimination (no source is recorded in the catalogue for this). Result 7: Jensen's inequality for the concave Langmuir isotherm with an explicit remainder. Result 5 is a toy computation.

No search for earlier treatments of the exact remainder form in Result 7 was done beyond the sources above; nothing is claimed as new.

## Verification

- Lean: `formal/Formal/Biophysics/KineticsResidence.lean` (checked on the project pod; no `sorry`).
- Python (`solved/kinetics_residence.py`, `tests/test_kinetics_residence.py`): exact rational bisection of the mass-action equation as an independent oracle for the Morrison root (and a grid sign check for uniqueness); RK4 integration of the one-site ODE as an independent oracle for the area (float sanity check, tolerance 1e-6); a repeated-dose recurrence converging to the steady state; random schedules against direct occupancy sums in `Fraction`; exact scans for the delayed-suppression threshold; invalid-input checks.

## Scope and limitations

- Models are stated assumptions (constant ligand during the pulse, first-order elimination, exponential growth). Nothing here supports any statement about drug efficacy or clinical outcomes.
- `T > 0` is needed for the bounds and monotonicity in Result 4 (they fail at `T <= 0`); `totalAUO_eq_integral` and the identity itself do not assume it. `L, K_d, k_off > 0` are required throughout.
- The derivation of the Morrison equation from mass action (`E_T = E + EI`, `I_T = I + EI`, `K = [E][I]/[EI]`) is the definition of `K` and is not formalized.
