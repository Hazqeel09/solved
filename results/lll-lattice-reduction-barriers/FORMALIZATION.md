# Statement correspondence: `lll-lattice-reduction-barriers`

Module: `formal/Formal/Geometry/LLLLattice.lean`, namespace `Formal.Geometry.LLLLattice`, Lean 4 with Mathlib (toolchain pinned in `formal/lean-toolchain`). Imports Mathlib's `GramSchmidtOrtho` and `Orientation`.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Geometry.LLLLattice.lovasz_2d_bound` | `⟨b2,b1⟩=0`, `|μ|≤1/2`, `δ‖b1‖² ≤ ‖b2+μb1‖²` ⟹ `(δ−1/4)‖b1‖² ≤ ‖b2‖²`, and `(1/2)‖b1‖² ≤ ‖b2‖²` if `δ=3/4`. |
| 2 | `Formal.Geometry.LLLLattice.lll_first_vector_bound` | `b : ℕ → E`, `IsLLLReduced b n δ`, `1/4<δ≤1`, `z : ℕ → ℤ` nonzero on some `i<n` ⟹ `‖b 0‖² ≤ (4/(4δ−1))^(n−1) ‖Σ_{i<n} z i • b i‖²`. `IsLLLReduced` uses Mathlib's `gramSchmidt ℝ b` and `gsCoeff`. |
| 2 | `Formal.Geometry.LLLLattice.lll_first_vector_bound_norm` | Same hypotheses ⟹ `‖b 0‖ ≤ √((4/(4δ−1))^(n−1)) · ‖Σ z i • b i‖`. |
| 2 (abstract) | `Formal.Geometry.LLLLattice.lll_first_vector_bound_abstract` | Same conclusion for any orthogonal `bs`, coefficients `μ` with `b i = bs i + Σ_{k<i} μ i k • bs k`, `bs i ≠ 0` for `i<n`, size-reduction and Lovász hypotheses on `bs, μ`. |
| 2 (helpers) | `gs_chain`, `inner_b_bs_lt`, `inner_b_bs_self`, `inner_lattice_vec` (all in `Formal.Geometry.LLLLattice`) | `‖bs 0‖² ≤ (1/(δ−1/4))^j ‖bs j‖²` for `j<n`; `⟨b i, bs j⟩ = 0` for `i<j`; `⟨b j, bs j⟩=‖bs j‖²`; `⟨Σ z i • b i, bs j⟩ = z j ‖bs j‖²` when `z i = 0` for `j<i<n`. |
| 3 | `Formal.Geometry.LLLLattice.gs_norm_le_norm`, `Formal.Geometry.LLLLattice.prod_gs_norm_le` | Under the decomposition and orthogonality hypotheses: `‖bs i‖ ≤ ‖b i‖`, and `∏_{i<n}‖bs i‖ ≤ ∏_{i<n}‖b i‖`. |
| 4 | `Formal.Geometry.LLLLattice.hadamard_det_le` | `finrank ℝ E = n`, orthonormal basis `e : OrthonormalBasis (Fin n) ℝ E`, `v : Fin n → E` ⟹ `|e.toBasis.det v| ≤ ∏‖v i‖`. |
| 4 | `Formal.Geometry.LLLLattice.hadamard_matrix_det_le` | `M : Matrix (Fin n) (Fin n) ℝ` ⟹ `|det M| ≤ ∏_j √(Σ_i M i j ^ 2)`. |
| 5 | `Formal.Geometry.LLLLattice.gauss_2d_minkowski` | `0≤n1sq`, `0≤n2sq`, `|μ|≤1/2`, `n1sq ≤ n2sq+μ²n1sq` ⟹ `(3/4)n1sq ≤ n2sq`, `n1sq² ≤ (4/3)n1sq n2sq`, `n1sq ≤ (2/√3)√(n1sq n2sq)`. |
| 5 | `Formal.Geometry.LLLLattice.hexagonal_attains_gauss_bound` | For the fixed vectors `b1=(1,0)`, `b2=(1/2,√3/2)` in `ℝ×ℝ`: `μ=1/2`, `n1sq=1`, `n2sq=3/4`, `n1sq = n2sq+μ²n1sq`, and `n1sq = (2/√3)√(n1sq n2sq)`. |
| 6 | `Formal.Geometry.LLLLattice.lovasz_swap_drop` | `0<n1sq`, `n2projSq<δ n1sq`, `δ<1` ⟹ `n2projSq/n1sq<δ` and `<1`. |

## Modelling assumptions taken as hypotheses

None. Reducedness (size-reduction, Lovász, independence) is the definition of the reduced basis, not a modelling assumption; the Gram–Schmidt decomposition is derived from Mathlib's `gramSchmidt` (`gramSchmidt_def''`, `gramSchmidt_orthogonal`).

## Not formalized

LLL algorithm, termination and running time; the potential function; sharpness of the `(4/(4δ−1))^{(n−1)/2}` factor; Hermite's constant as a supremum over lattices; Lagrange–Gauss existence of a reduced basis and shortest-vector property of `b1`; equality `|det| = ∏‖b*_i‖` (only the inequality via Mathlib's Hadamard is stated).

## Trust

Kernel-checked by Lean. The axiom audit is `formal/FormalTests/Axioms.lean`, which is generated from the catalogue.
