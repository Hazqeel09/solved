# Formalization notes: `se3-frame-equivariance`

- **Module:** [`formal/Formal/Geometry/SE3Frames.lean`](../../formal/Formal/Geometry/SE3Frames.lean)
- **Namespace:** `Formal.Geometry.SE3Frames`
- **Toolchain:** Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`.

## PROOF.md results and Lean statements

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Geometry.SE3Frames.se3_group_action_laws` | For `R₁ R₂` with `R₁ᵀ R₁ = 1`, `R₁ R₁ᵀ = 1`: composition law; `applyFrameInv` is a two-sided inverse of `applyFrame`; `sqNorm (T x - T y) = sqNorm (x - y)`. |
| 2 | `Formal.Geometry.SE3Frames.fape_se3_invariance` | For `Qᵀ Q = 1`, `Q'ᵀ Q' = 1`, any `a a'`, predicted frames/points moved by `(Q,a)` and true ones by `(Q',a')`: all local coordinates unchanged, and `∑ᵢⱼ min c (√(sqNorm(Δ) + ε))` unchanged, for all real `c`, `ε`. |
| 3 | `Formal.Geometry.SE3Frames.reflection_signed_vol_flip` | For `Qᵀ Q = 1`: `det Q = ±1`; `det Q = 1 → det (QM) = det M`; `det Q = -1 → det (QM) = -det M`; and `≠` when `det M ≠ 0`. Distances: `se3_group_action_laws`. |
| 4(a) | `Formal.Geometry.SE3Frames.frame_aggregation_equivariance` | For fixed real weights `α` (no normalisation hypothesis is needed): local aggregates unchanged, `T' agg' = G (T agg)`. Elementary lemma, **not** IPA. |
| 4(b) | `Formal.Geometry.SE3Frames.ipa_softmax_equivariance` | For `0 < n`, real `α γ`, `Qᵀ Q = 1`, frames replaced by `(Q R_j, Q t_j + a)` with all local data fixed, using `ipaLogit`, `ipaAttn = softmax ∘ ipaLogit`, `ipaGlobalOut`: logits equal, weights equal, weights `> 0`, `∑ⱼ a_ij = 1`, global output `= applyFrame Q a (old output)`, local output `applyFrameInv` unchanged. |
| 5(a) | `Formal.Geometry.SE3Frames.additive_monge_identity` | `(f i₁ + g j₁) + (f i₂ + g j₂) = (f i₁ + g j₂) + (f i₂ + g j₁)`. |
| 5(b) | `Formal.Geometry.SE3Frames.pair_monge_1d_obstruction` | `Δ²/4 ≤` sum of the four squared residuals, for all `M f g` and indices. |
| 5(c) | `Formal.Geometry.SE3Frames.pair_monge_linf_floor` | `|Δ|/4 ≤` max of the four absolute residuals. |
| 5(d) | `Formal.Geometry.SE3Frames.pair_monge_floor_attained` | For every `M : Fin 2 → Fin 2 → ℝ` there are `f g` with all four residuals of absolute value `|Δ|/4` and squared sum `Δ²/4`. |

Renamed: the former `ipa_attention_equivariance` (fixed weights, normalisation hypothesis unused) is now `frame_aggregation_equivariance`; the IPA claim is `ipa_softmax_equivariance`. `fape_se3_invariance` gained separate true frames and the `ε` term.

## Modelling assumptions taken as hypotheses

- Frame matrices are orthogonal (`Qᵀ Q = 1` is assumed only for the global motion; the per-residue `R_j` are arbitrary matrices in Results 2 and 4 — orthogonality of `R_j` is not needed there, only of `Q`; Result 1 assumes it for `R₁`).
- IPA is one head with free real parameters `α, γ`; `qs, ks, b, qp, kp, vp` are arbitrary invariant (local) data.

## Not formalized

- Multiple heads, learned linear layers, the output projection, numerical stability; the construction of frames from atoms; sharpness of Result 5 beyond `2 × 2` matrices.

## Trust

Kernel-checked; no `sorry`/`axiom`/`native_decide` (`scripts/check_catalogue.py`). Axiom audit: `formal/FormalTests/Axioms.lean` (generated).
