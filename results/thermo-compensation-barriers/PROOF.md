# Van 't Hoff least squares and statistical compensation, heat-capacity stability window, Gibbs-Bogoliubov identities

## Setting

- *Regression.* Index set `s` (finite, `|s| = n ≥ 2`), temperatures `T_i ∈ [T_min, T_max]` with `T_min > 0`, regressors `x_i = 1/T_i`, `x̄ = (1/n) Σ x_i`, `S_xx = Σ (x_i − x̄)² > 0` (not all temperatures equal), `s_x² = S_xx/n`. Data `y_i = ln K(T_i)` are fitted by `y ≈ a + b x`; enthalpy and entropy estimates are `ΔĤ = −R b̂`, `ΔŜ = R â` with `R > 0` (the van 't Hoff relation `ln K = −ΔH/(R T) + ΔS/R`, taken as the model).
- *Noise model (modelling assumption).* On a finite probability space `(Ω, P)` the observations `Y_i` are random variables with `Cov(Y_i, Y_j) = σ² δ_ij`, `σ² > 0`; their means are arbitrary. Covariance is `E[UV] − E[U]E[V]` with `E[U] = Σ_ω P(ω) U(ω)`.
- *Heat capacity.* `ΔG(T) = ΔH_s + ΔC_p((T − T_s) − T ln(T/T_s))`, `ΔC_p > 0`, `T_s > 0` (constant-`ΔC_p` Gibbs–Helmholtz form, taken as the model).
- *Finite ensembles.* `H = H₀ + ΔH` on a finite nonempty state set, `β > 0`, Boltzmann weights `p₀, p`, `F = −β⁻¹ ln Z`, `KL`, Shannon entropy as in the Lean module.

## Results

1. (Least squares) `(â, b̂)` with `b̂ = Σ (x_i − x̄) y_i / S_xx`, `â = ȳ − x̄ b̂` is the unique minimizer of `Σ (y_i − a − b x_i)²` when `S_xx > 0`. Lean: `Formal.Physics.ThermoComp.ols_unique_minimizer`.
2. (Krug–Hunter–Grieger 1976 for the correlation of the estimators; the dispersion bound is Popoviciu 1935 and the floor an elementary corollary) Under the noise model, the covariances of the estimators `ΔĤ, ΔŜ` satisfy `Var(ΔĤ)/Cov(ΔĤ, ΔŜ) = 1/x̄ = T_hm`, `Cov(ΔĤ,ΔŜ)²/(Var ΔĤ · Var ΔŜ) = x̄²/(x̄² + s_x²)`, `s_x² ≤ ((T_max − T_min)/(2 T_min T_max))²` (Popoviciu), and `ρ² ≥ 1/(1 + ((T_max − T_min)/(2 T_min))²)`. The covariances are the actual covariances of the least-squares estimators, not assumed values: `Var ΔĤ = R²σ²/S_xx`, `Cov = R²σ² x̄/S_xx`, `Var ΔŜ = R²σ²(1/n + x̄²/S_xx)` are derived. Lean: `vant_hoff_statistical_eec`.
3. (Constant-`ΔC_p` window) `ΔG(T_s) = ΔH_s`, `ΔG(T) ≤ ΔH_s` with equality iff `T = T_s`, and `(ΔC_p/(2 max(T,T_s)))(T−T_s)² ≤ ΔG(T_s) − ΔG(T) ≤ (ΔC_p/(2 min(T,T_s)))(T−T_s)²` for all `T, T_s > 0`. (The envelope constants are not claimed optimal.) Lean: `heat_capacity_window`.
4. (Gibbs–Bogoliubov–Peierls; Peierls 1938) `F − F₀ = ⟨ΔH⟩_{p₀} − β⁻¹ KL(p₀‖p) = ⟨ΔH⟩_p + β⁻¹ KL(p‖p₀)`, hence `⟨ΔH⟩_p ≤ F − F₀ ≤ ⟨ΔH⟩_{p₀}`, and `(⟨H₀⟩_p − ⟨H₀⟩_{p₀}) − β⁻¹(S(p) − S(p₀)) = β⁻¹ KL(p‖p₀) ≥ 0`. Lean: `gibbs_bogoliubov_reorg`.
5. (Jeffreys form) `⟨ΔH⟩_{p₀} − ⟨ΔH⟩_p = β⁻¹(KL(p₀‖p) + KL(p‖p₀)) ≥ 0`. Lean: `jeffreys_work_dissipation`.
6. (Elementary identity) If `ΔH = ΔG₀ + T_c ΔS` and `ΔG(T) = ΔH − TΔS`, then `ΔG(T) − ΔG₀ = (T_c − T)ΔS` and `|ΔG(T) − ΔG₀| = |1 − T/T_c| |T_c ΔS|`. This is algebra, not a result about real compensation. Lean: `isoequilibrium_detuning`.

## Proofs

1. Let `r̂_i` be the residuals at `(â, b̂)`. Then `Σ r̂_i = 0` and `Σ x_i r̂_i = 0` (normal equations, from `â = ȳ − x̄ b̂` and `S_xx b̂ = Σ (x_i − x̄) y_i`). For any `(a, b)`, expanding the square gives `ssr(a,b) = ssr(â,b̂) + n((a−â) + (b−b̂)x̄)² + S_xx (b−b̂)²`, which is `≥ ssr(â,b̂)` with equality iff `b = b̂` and then `a = â`.
2. `b̂ = Σ w_i y_i`, `â = Σ a_i y_i` with `w_i = (x_i − x̄)/S_xx`, `a_i = 1/n − x̄ w_i`. Covariance of linear forms is bilinear, so with `Cov(Y_i,Y_j) = σ²δ_ij`: `Cov(Σu_iY_i, Σv_iY_i) = σ² Σ u_i v_i`. Using `Σ w_i = 0`, `Σ w_i² = 1/S_xx`: `Σ a_i w_i = −x̄/S_xx`, `Σ a_i² = 1/n + x̄²/S_xx`. Substituting gives the three covariances; the ratio and correlation follow algebraically (`R²σ²` cancels). Popoviciu: with midpoint `m = (T_min⁻¹ + T_max⁻¹)/2`, `Σ (x_i − x̄)² ≤ Σ (x_i − m)² ≤ n((T_min⁻¹ − T_max⁻¹)/2)²`. The floor follows from `x̄ ≥ T_max⁻¹`.
3. With `u = T/T_s`, `ΔG(T_s) − ΔG(T) = ΔC_p T_s φ(u)`, `φ(u) = u ln u − u + 1`, `φ'(u) = ln u`, `φ(1) = 0`. Put `ℓ(u) = (1 − u⁻²)/2`; from `ln u² ≥ 1 − u⁻²` we get `ln u ≥ ℓ(u)`; and `ln u ≤ u − 1`. For `u ≥ 1`: `g = φ − (u−1)²/(2u)` has `g' = ln u − ℓ(u) ≥ 0` and `h = (u−1)²/2 − φ` has `h' = (u − 1) − ln u ≥ 0`; both vanish at `u = 1`, so `g, h ≥ 0`. For `u ≤ 1`: `φ − (u−1)²/2` has derivative `ln u − (u−1) ≤ 0` and `(u−1)²/(2u) − φ` has derivative `ℓ(u) − ln u ≤ 0`; both are `0` at `u = 1`, hence `≥ 0` on `(0,1]`. Equality `ΔG = ΔH_s` forces `φ(u) = 0`, i.e. `u = 1` (φ is strictly decreasing on `(0,1)` and increasing on `(1,∞)`).
4. `ln p_i = −βH_i − ln Z`; substituting into KL and expanding gives the identities; non-negativity is Gibbs' inequality (log-sum).
5. Add the two identities in 4.
6. Direct expansion.

## Novelty and prior work

Status: **known**. Result 2 is the statistical compensation artefact of Krug, Hunter and Grieger (1976, parts 1 and 2), derived here inside a finite least-squares model; the variance bound uses Popoviciu (1935, no source recorded in the catalogue) and the floor is an elementary corollary. Result 3 is the standard stability-curve form (Becktel and Schellman 1987). Results 4–5 are the Peierls/Gibbs–Bogoliubov free-energy inequality with its exact KL remainder (Peierls 1938). Result 6 is algebra.

Searches, 2026-12-06: web checks of the primary sources above only (titles verified via Crossref). The least-squares-in-Lean derivation was not searched for in other proof assistants; nothing is claimed as new.

## Verification

- Lean: `formal/Formal/Physics/ThermoComp.lean` (checked on the project pod; no `sorry`).
- Python (`solved/thermo_compensation.py`, `tests/test_thermo_compensation.py`): `Fraction` least squares from the normal equations; brute-force grid check that perturbing `(a,b)` increases the residual sum; exact enumeration of all `2^n` sign-noise patterns (uniform on `(±σ)^n`, which has exactly `Cov = σ²δ`) to compute the covariances of the actual estimators, compared with the closed forms, the harmonic-mean slope, the correlation and the floor; two-point window; float checks of the heat-capacity envelope (re-evaluating the same closed form, so a sanity check only) and of the Gibbs–Bogoliubov identities (float sanity checks; the identities are proved in Lean); invalid inputs.

## Scope and limitations

- Only second-moment (covariance) statements; no distributional assumptions on the noise beyond uncorrelated equal variance.
- The van 't Hoff relation and the constant-`ΔC_p` free energy are taken as the models; no claim is made that real data satisfy them.
- The sharpness of the envelope constants in Result 3 is not claimed.
