# Formalization notes: `certified-alo-multinomial`

- **Module:** [`formal/Formal/Stats/CertifiedALO.lean`](../../formal/Formal/Stats/CertifiedALO.lean) (imports the ten files in `formal/Formal/Stats/CertifiedALO/`)
- **Namespace:** `Formal.Stats.CertifiedALO`
- **Toolchain:** Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`.

## PROOF.md results and Lean statements

Common setting of every theorem below: general `n, m` and `K ≥ 1` (the manuscript has `K ≥ 2`), `A : Fin n → Matrix (Fin K) (Fin m) ℝ`, labels `y : Fin n → Fin K`, `lam : Fin m → ℝ` with `lam ≥ 0` (the diagonal of `Lam`), a sample `i`, and a point `φh` (`φ̂`, not required to be a minimiser). `objS`/`gradS`/`hessS` are the objective `∑_{j∈s} (lse(A_j φ) - (A_j φ)_{y_j}) + ½ φ'Λφ`, its gradient and Hessian for a sample set `s`; `Hfull = hessS univ φh`, `Nmat = Hfull - A_i' S_i A_i` (equal to `hessS (univ.erase i) φh`, lemma `Nmat_eq`), `Gobj = objS (univ.erase i)`. The certificate quantities `Gam`, `qj`, `eta`, `qbar`, `dstep`, `phiT`, `ghat`, `gam`, `rho`, `acert`, `tau`, `kappa`, `Mmat`, `cvec`, `rTwo` are the manuscript's `Γ_j, q_j, η_i, q, d, φ~, ĝ, γ, ρ, a, τ, κ, M, c, r₂`, defined by the manuscript's formulas (`qj`: maximum over ordered pairs of `((e_c-e_c')'Γ_j(e_c-e_c'))^{1/2}`; `eta`: `sup_{v≠0} (A_i v)'S_i(A_i v)/(v'Hv)`, shown equal to `λ_max(S_iΓ_i)` by `eta_isGreatest_eigenvalue`; `lmax`: maximal Rayleigh quotient on the unit sphere). Hypotheses named `hlam : ∀ a, 0 ≤ lam a`, `hH : (Hfull A lam φh).PosDef`, `hη : eta A lam i φh < 1`, `ha : acert A y lam i φh < 1`.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| Lemma 1 | `Formal.Stats.CertifiedALO.lemma1_softmax_derivatives` | For all `z, u, w ∈ R^K`: `d/ds lse(z+sw) = E_{π(z+sw)}[w]`; `d/ds E_{π(z+su)}[u] = Var_{π(z+su)}(u)` (this is `D² lse(z)[u,u]`), `Var_π(u) = u'S(z)u`; `d/ds Var_{π(z+sw)}(u) = E_π[(u-ū)²(w-w̄)]` (this is `D³ lse(z)[u,u,w]`); `|E_π[(u-ū)²(w-w̄)]| ≤ range(w) Var_π(u)`; `u'Su ≤ ∑ π_c u_c²`; `u'Su ≤ p_max ‖u‖²` for any `p_max ≥ max π`; `u'Su ≤ ‖u‖²/2`. All derivatives are `HasDerivAt` facts about the real `lse`/`softmax`. |
| Lemma 2 | `Formal.Stats.CertifiedALO.lemma2_hessian_sandwich` | For every `φ₀, u, w`, `s ∈ [0,1]`: `e^{-s r} D²G(φ₀)[w,w] ≤ D²G(φ₀ + s u)[w,w] ≤ e^{s r} D²G(φ₀)[w,w]`, `r = max_{j≠i} range(A_j u)` (`maxRng`), `D²G[w,w] = hessQ`, which equals `w' hessS w` and is the second derivative of `objS` along lines (`hasDerivAt_gradS_line_dot`). |
| Lemma 3(a) | `lemma3a`, `Nmat_posDef` | `(1-η_i) H ≤ N` as quadratic forms (needs `hlam`, `hH`); with `η_i < 1`, `N` is positive definite. |
| Lemma 3(b), (c) | `lemma3b_invertible`, `lemma3_bc_result3` | `η_i < 1` implies `det(I-Γ_iS_i)`, `det(I-S_iΓ_i)` are units; `N⁻¹ = H⁻¹ + H⁻¹A'STAH⁻¹`, `N⁻¹A' = H⁻¹A'U`, `M = A N⁻¹ A' = ΓU` with `T=(I-ΓS)⁻¹`, `U=(I-SΓ)⁻¹`; `M` symmetric and `0 ≤ b'Mb`. |
| Lemma 3(d) | `lemma3d`, `range_le_qbar` | `range(A_j u) ≤ q_j (1-η_i)^{-1/2} ‖u‖_N` for every `j` and `u` (`lemma3d`); `range(A_j u) ≤ q ‖u‖_N` for `j ≠ i` with the manuscript's `q = max_{j≠i} q_j/√(1-η_i)`. |
| Result 1(i) | `thm1_i` (and `Gobj_strictConvex`) | `G` strictly convex on `R^m`; `∃! φ*` with `G φ* ≤ G φ` for all `φ`; every minimiser satisfies `‖φ* - φ~‖_N ≤ τ` (`τ = -ln(1-a)/q`, `τ = γe^ρ` if `q = 0`). |
| Result 1(ii) | `thm1_ii` | For every minimiser `φ*`: `‖z*_i - (z~_i - c)‖₂ ≤ r₂ = √λ_max(M)(e^κ - 1)γ`, `‖c‖ - r₂ ≤ ‖z*_i - z~_i‖₂ ≤ ‖c‖ + r₂`. |
| Result 1 (headline) | `certified_alo`, `logit_error_le_tau` | Under `hlam, hH, hη, ha`: a unique minimiser `φ*` exists, `‖φ*-φ~‖_N ≤ τ`, `‖z*_i - z~_i‖₂ ≤ √λ_max(M) τ`, and the `thm1_ii` bounds. |
| Result 1(iii) | `thm1_iii` | With `z₂ = z~_i - c`, `g₂ = softmax(z₂) - e_{y_i}`, `L = min(1/2, max_c softmax(z₂)_c e^{√2 r₂})`, `D₀ = l_i(z₂) - l_i(z~_i)`: `|l_i(z*_i) - l_i(z₂)| ≤ ‖g₂‖ r₂ + L r₂²/2` and `|l_i(z*_i) - l_i(z~_i)| ≤ max(D₀ + ‖g₂‖ r₂ + L r₂²/2, -D₀ + ‖g₂‖ r₂)` (supporting `loss_taylor`, `taylor_two_sided`). |
| Result 2 | `result2_sharpness`, `exact_of_gamma_zero` | If `r₂ < ‖c‖` then `z*_i ≠ z~_i` and `(‖c‖+r₂)/‖z*_i-z~_i‖ ≤ (‖c‖+r₂)/(‖c‖-r₂)`; if `γ = 0` then `ĝ = 0` and `φ~` minimises `G`. |
| Result 3 | `lemma3_bc_result3` | `z~_i = z_i + Γ_i h`, `h = (I-S_iΓ_i)⁻¹ g_i`; `d = H⁻¹A_i'h`; `M = Γ_i(I-S_iΓ_i)⁻¹`; with `s = H⁻¹ĝ`, `a_v = A_i s`: `c = (I-Γ_iS_i)⁻¹a_v`, `γ² = ĝ's + a_v'S_i(I-Γ_iS_i)⁻¹a_v`. |
| Setting (`η_i`) | `eta_isGreatest_eigenvalue` | `η_i ≥ 0`, `η_i` is a real eigenvalue of `S_iΓ_i` and every real eigenvalue of `S_iΓ_i` is `≤ η_i`, so `η_i = λ_max(S_iΓ_i)`. (`η_i ≤ 1` always holds: `eta_ratio_le_one`.) |

## Gaps closed relative to `arah/lean/Arah/CertifiedAlo.lean`

That file proves the pieces in 1-D with derivatives supplied as hypotheses. Here:

- **Derivative hypotheses derived, not assumed.** `ψ, ψ', ψ''` along every `N`-unit ray `t ↦ G(φ~ + t e)` come from `HasDerivAt` of the actual objective (`hasDerivAt_objS_line`, `hasDerivAt_gradS_line_dot`, built from `hasDerivAt_lse_line`, `hasDerivAt_expect_line`, `hasDerivAt_pvar_line`); the Gronwall inequality `|f'| ≤ r f` of Lemma 2 is derived from the third-cumulant bound for the real softmax.
- **Assembled multivariate theorem.** `thm1_i`: the exact minimiser exists (compactness of an `N`-ball, `isCompact_nball`, plus `min_in_ball`), is unique (strict convexity from the Hessian sandwich), and lies in the ball of radius `-ln(1-a)/q` (also for `q = 0`, which arah's lemma excludes).
- **Lemma 3 from `η_i < 1`.** Invertibility of `I-ΓS`, `I-SΓ` and positive definiteness of `N` are proved from `η_i < 1` (arah takes them as hypotheses), and Lemma 3(d) for the actual `q_j` is proved with Cauchy-Schwarz in the `N` geometry.
- **Second step without a spectrum.** `thm1_ii` replaces the spectral statement for `T₀ = N^{-1/2}H̄N^{-1/2}` by a mean-value Hessian `H̄ = ∫₀¹ D²G(φ~+su)ds` (`mean_value_hessian`, symmetric, inherits the Loewner sandwich, `H̄u = ∇G(φ*) - ∇G(φ~)`) and the spectrum-free `second_step_norm_bound`.
- **Loss certificate from the real `lse`.** `loss_taylor` derives the Taylor bounds from `HasDerivAt` of the per-sample loss and Lemma 1.
- **`η_i` and `λ_max`.** `η_i` is tied to the eigenvalue formulation (`eta_isGreatest_eigenvalue`); `λ_max(M)` is the Rayleigh supremum (`rayleigh_le`).
- Ported (credited in file headers): `third_moment_le_range_mul_var`, `var_upper_bounds`, `hessian_sandwich_gronwall_aux`, `woodbury_rank_k_downdate`, the 1-D localisation (extended to `q = 0` in `localization`), `range_le_sqrt_two_l2`, `softmax_prob_perturbation`, `loss_certificate_from_taylor`, the triangle sandwich.

## Modelling assumptions taken as hypotheses

- `H = Hess F(φ̂)` positive definite (`hH`), `Λ = diag(lam) ≥ 0` (`hlam`), `η_i < 1` (`hη`), `a < 1` (`ha`), exactly the manuscript's hypotheses. `φ̂` is arbitrary (need not be an optimiser); `K ≥ 1` (`[NeZero K]`) rather than `K ≥ 2`.
- The design blocks `A_j` are arbitrary real `K × m` matrices, so both model instances of the manuscript (unpenalised zero-sum intercept, all coordinates penalised) are special cases; the construction of those `A_j` is not formalized.

## Not formalized

- Results 4 and 5 (the finite verification grid and the `mpmath.iv` implementation statement): empirical / implementation claims, not theorems.
- The Remark on weights `v_j ≥ 0` and per-sample offsets: only the unweighted objective is formalized (the proofs are insensitive to the change but it was not stated or proved).
- The equivalence of the zero-sum-intercept parametrisation with the solver's model (a statement about the `arah` fit, not about the certificate).
- Lemma 1 is stated as derivatives along lines (`D²lse[u,u]` and `D³lse[u,u,w]` as `s`-derivatives of `E_π[u]` and `Var_π(u)`), not as full symmetric multilinear forms.
- Novelty and prior-art claims.

## Errors found in PROOF.md

None. Every numbered claim was formalized with its stated constants. Two clarifications that do not change any statement: `η_i ≤ 1` holds automatically (`N ⪰ 0`, lemma `eta_ratio_le_one`), and `η_i < 1` implies `N ≻ 0` (the converse was not formalized); and the "status" line of PROOF.md (no Lean formalization) is now outdated.

## Trust

Kernel-checked; no `sorry`/`axiom`/`native_decide`. Axiom audit: `formal/FormalTests/Axioms.lean` (generated).
