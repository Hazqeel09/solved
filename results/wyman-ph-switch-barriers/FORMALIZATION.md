# Formalization: `wyman-ph-switch-barriers`

- **Module:** `formal/Formal/Biophysics/WymanLinkage.lean`, namespace `Solved.Biophysics.Wyman`.
- **Toolchain:** Lean 4.34.1 with Mathlib (pinned in `formal/lake-manifest.json`).

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Solved.Biophysics.Wyman.wyman_linkage_deriv` | `K_0 > 0`, coefficients `>= 0` with one positive in each of `b, u`, `x : R`: `HasDerivAt` of `ln K_app(e^x)` equals `nu_B - nu_U`, `|nu_B - nu_U| <= k`, `HasDerivAt` of `nu_B(e^x)` equals `Var_B`, and `0 <= Var_B`. |
| 2 | `Solved.Biophysics.Wyman.ph_switch_global_ceiling` | same hypotheses, `0 < h_1 <= h_2`: `|log(K_app(h_1)/K_app(h_2))| <= k log(h_2/h_1)` and ratio `<= (h_2/h_1)^k`. |
| 3 | `Solved.Biophysics.Wyman.ph_switch_global_ceiling_attained` | `0 < h_1`, `0 < h_2`, any `k`: with `b = e_0`, `u = e_k`, `K_0 = 1`, ratio `= (h_2/h_1)^k` exactly. |
| 3' | `Solved.Biophysics.Wyman.ph_switch_global_ceiling_supremum` | `0 < k`, `0 < h_1 < h_2`, `eps > 0`: exists `A > 0` with `b = (1,0,..,0)`, `u = (1,0,..,0) + A e_k`, `K_0 = 1`, ratio `< (h_2/h_1)^k` and `> (h_2/h_1)^k - eps`. |
| 4 | `Solved.Biophysics.Wyman.single_site_optimal_pka_ceiling` | `0 < h_1 < h_2`, `1 <= rho`, `0 < K_U`: remainder identity, `S <= opt`, for `1 < rho`: `S = opt <-> K_U = sqrt(h_1 h_2 / rho)`, and `opt < h_2/h_1`, `opt < rho`. |
| 5 | `Solved.Biophysics.Wyman.ph_switch_affinity_inequality` | `0 < K_U <= K_B`, `0 < h_1 <= h_2`: deficit identity and `S + (r-1) R(h_1) <= r`. |
| 6 | `Solved.Biophysics.Wyman.multisite_ph_affinity_inequality` | `k > 0`, per-site `0 < K_U(i) <= K_B(i)`, `0 < h_1 <= h_2`: `S_tot^(1/k) + (r-1) R_tot^(1/k) <= r`. |
| 7 | `Solved.Biophysics.Wyman.weak_base_solubility_identities` | `K_a, S_0 > 0`, `0 < h_1 <= h_2`: the three algebraic statements of result 7. |

## Modelling assumptions taken as hypotheses

- `K_app = K_0 P_B / P_U` with nonnegative coefficients (definition `apparentKa`).
- Independent sites: the `k`-site statement takes products of single-site factors as its definition of `S_tot`, `R_tot`.

## Not formalized

- Attainability of the bound by physical (e.g. electrostatically realizable) systems; the attaining model is the monomial `P_U = h^k`.
- Sharpness of result 6 (not claimed).
- Wyman and Gill's book-length general linkage theory beyond the single-proton-type setting.

## Trust

Kernel-checked Lean. The axiom audit is generated in `formal/FormalTests/Axioms.lean` by the catalogue tooling;
this file does not restate its output.
