# Formalization notes: `bit-allocation-interactions`

- **Modules:** [`BitAllocationInteractionsCore.lean`](../../formal/Formal/Stats/BitAllocationInteractionsCore.lean), [`BitAllocationInteractionsSpectral.lean`](../../formal/Formal/Stats/BitAllocationInteractionsSpectral.lean), [`BitAllocationInteractions.lean`](../../formal/Formal/Stats/BitAllocationInteractions.lean) (imports the other two, `Formal.Stats.BitAllocation` and `Formal.Stats.LagrangeDual`).
- **Namespace:** `Formal.Stats.BitAllocationInteractions`.
- **Toolchain:** Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`. Built with `lake build Formal.Stats.BitAllocationInteractions`; no `sorry`; `#print axioms` of every theorem below lists only `propext`, `Classical.choice`, `Quot.sound`.

## PROOF.md results and Lean statements

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| Section 1 | `value_eq_second_order`, `modelA`, `modelQ` | `value (modelA g Δ) (modelQ B Δ) x = g D + B D D / 2` for `D = (Δ_{i,x_i})_i`: the quadratic MCKP objective is the second-order model (`expand_linear`, `expand_bilinear` of `BitAllocation`). |
| T12 (certificate bound) | `certificate_bound` (support `sum_ind`, `quad_ind`, `quad_sub`, `selQuad_diag`) | Option type `Opt κ = Σ i, κ i` (finite), `Q = S + P + Diag δ` with `S` symmetric and PSD (`∀ z, 0 ≤ zᵀ S z`) and `P` a gauge (`selQuad P x / 2 = ∑ i, r ⟨i, x i⟩`): for every tangent point `ẑ` and selection `x`, `∑ i (a + r + δ/2 + S ẑ)⟨i,x i⟩ - quad S ẑ / 2 ≤ value a Q x`. |
| T12, gauges `E`, `W` | `gauge_E`, `gauge_W`, `certificate_bound_gauged` | `E` zero across layers and on the diagonal has `selQuad E x = 0`; `G_W(p,q) = w (layer p) q + w (layer q) p` has `selQuad G_W x / 2 = ∑ i ∑ l, w l ⟨i, x i⟩`; the bound holds with `r p = ∑ l, w l p`. |
| T12 (budget, MCKP link) | `OPT_le_value`, `sepInstance` | For a feasible selection (`∑ c ≤ B`), `OPT (sepInstance c d) B ≤ value a Q x + quad S ẑ / 2` with `d = a + r + δ/2 + S ẑ`; `OPT` is the `WithTop ℝ` optimum of `Formal.Stats.BitAllocation`. |
| T12 (Lagrangian form) | `lagrangian_layer_bound` | Uses `Formal.Stats.LagrangeDual.lagrangian_le_primal`: `lam ≥ 0`, layer bounds `mn i ≤ d + lam c`, feasible `x`: `∑ mn - lam B ≤ ∑ d`. |
| T13 (order of OPT) | `OPT_sepInstance_mono`, `OPT_shift_ge_envelope` | Pointwise larger distortions (same costs) give a larger `OPT`; with `u2 ≥ 0` and `sh i ≥ -γ i`, `OPT` of the T10 envelope instance `g - γ/2 u2` is `≤` `OPT` of the shifted instance. |
| T13 (a) | `gamma_admissible` | `Γ` symmetric non-negative, `|B(slot i ∋ a, slot j ∋ b)| ≤ Γ_ij ‖a‖‖b‖`, `p > 0`: `-∑ γ_i ‖D_i‖² ≤ B D D` (`majGamma`, `weighted_am_gm_majorant` of `BitAllocation`). |
| T13 (model bound) | `shift_model_bound`, `shiftVal`, `shiftVal_eq_majorant` | `∑ sh_i ‖D_i‖² ≤ B D D` implies `shiftVal g D sh ≤ g D + B D D / 2`; `shiftVal (fderiv L θ0) D (-γ) = majorant L θ0 D γ (-1)`, the T10 lower envelope. |
| T13 (b) | `shift_gain` | `sh ≥ -γ`: `shiftVal sh = shiftVal (-γ) + (∑ (sh_i + γ_i) ‖D_i‖²)/2`, and `shiftVal (-γ) ≤ shiftVal sh`. |
| T14 (1-D) | `grow_bound`, `taylor3_bound` | `|φ'' t - φ'' 0| ≤ c t` on `[0,1]` gives `|φ 1 - φ 0 - φ' 0 - φ'' 0 / 2| ≤ c/6`. |
| T14 | `second_order_remainder` | `L` is `C²` on an open set containing the segment, Hessian along the segment satisfies `|D²L(θ0+tD)(D,D) - D²L(θ0)(D,D)| ≤ c t`: `|L(θ0+D) - L θ0 - (DL θ0 D + D²L θ0 D D / 2)| ≤ c/6`. |
| T14' | `certified_true_regret` | Under the same hypotheses for every allocation, `c x ≤ cmax`, `lb ≤ value` for all allocations: `L(θ0+Δ(xh)) - L(θ0+Δ(xs)) ≤ value xh + c xh/6 - (lb - cmax/6)`. |
| T15 (i) | `subset_sum_value`, `subset_sum_iff` | `∑ (-T w_i) b_i + (∑∑ (w_i b_i)(w_j b_j))/2 = (∑ w_i b_i - T)²/2 - T²/2`, and equals `-(T²/2)` iff `∑ w_i b_i = T`. |

## Modelling assumptions taken as hypotheses

- Options are an arbitrary `Fintype` per layer with decidable equality; selections are dependent functions `∀ i, κ i`; the real field is used (the Python code uses `Fraction`).
- T12 is stated for any real data; the PSD hypothesis is the real quadratic form on all of `Opt κ → ℝ`. The *exact rational check* of positive semidefiniteness (`is_psd_exact`, LDL^T) and the float proposal of certificates are Python-only and are not formalized (the Python tests cross-check the LDL test against numpy eigenvalues on random matrices and check every certificate by enumeration).
- The Hessian Lipschitz condition A3 is taken *along the segment* (`|D²L(θ0+tD)(D,D) - D²L(θ0)(D,D)| ≤ c t`), which follows from a Lipschitz Hessian in the Euclidean block norm with `c = M ‖D‖³`; that implication is a one-line estimate in PROOF.md section 4 and is not separately formalized. The module's `sqrt_up` bound `s ≥ sqrt w` is Python-only.
- The spectral-shift option-space matrix `D^T (H - blockdiag m) D` is PSD (Python verifies it exactly for every use); the Lean statement is the model-level inequality `shift_model_bound`.

## Not formalized

- NP-hardness (T15 (ii), Max-Cut; the Max-Cut identity `f = -cut` is tested on small graphs only) and the complexity classification; only the subset-sum identity (T15 (i)) is formalized, not the NP-membership or the polynomial-time reduction as a statement about Turing machines.
- The heuristic certificate search (spectral-shift and diagonal-shift line searches, Frank-Wolfe tangent iterations), local search, the numerical table of section 7, and the literature section.
- That the Lean model `value` equals the Python `QuadModel.value`: they are the same formula (`sum a + (1/2) sum Q`), checked by construction and by the test comparing `hessian_model` values with brute-force enumeration.
