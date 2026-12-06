# LLL-reduced bases: first-vector bound, Hadamard's inequality, and the 2D Hermite equality case

## Setting

- `E` is a real inner product space; `b_0, …, b_{n−1}` are vectors, `b*_i` their Gram–Schmidt vectors (Mathlib `gramSchmidt`), `μ_{ik} = ⟨b*_k, b_i⟩/‖b*_k‖²` for `k < i`, so that `b_i = b*_i + Σ_{k<i} μ_{ik} b*_k` and the `b*_i` are pairwise orthogonal.
- `b` is *δ-LLL-reduced on n vectors* (Lenstra–Lenstra–Lovász 1982) if `b*_i ≠ 0` for `i < n` (linear independence), `|μ_{ik}| ≤ 1/2` for `k < i < n` (size-reduced), and `δ‖b*_i‖² ≤ ‖b*_{i+1} + μ_{i+1,i} b*_i‖²` for `i+1 < n` (Lovász condition), with `1/4 < δ ≤ 1`.
- Lattice vectors are `v = Σ_{i<n} z_i b_i` with `z_i ∈ ℤ`.

## Results

1. (2D Lovász step; LLL 1982, step in the proof of (1.6)) If `⟨b2*,b1*⟩=0`, `|μ| ≤ 1/2` and `δ‖b1*‖² ≤ ‖b2*+μb1*‖²`, then `(δ−1/4)‖b1*‖² ≤ ‖b2*‖²`. Lean: `lovasz_2d_bound`.
2. (First-vector bound; LLL 1982, Prop. (1.11); the general-δ factor `4/(4δ−1)` is from the remark after (1.6); reducedness is (1.4)–(1.5); (1.12) is the version for `t` independent vectors) If `b` is δ-LLL-reduced on `n` vectors and `z ∈ ℤ^n` is not zero, then `‖b_0‖² ≤ (4/(4δ−1))^{n−1} ‖Σ z_i b_i‖²`, and `‖b_0‖ ≤ √((4/(4δ−1))^{n−1}) ‖Σ z_i b_i‖`. At `δ=3/4` the factor is `2^{n−1}`. Since `b` is independent, this bounds `‖b_0‖` by the stated factor times the length of every nonzero lattice vector, in particular `λ₁`. Lean: `lll_first_vector_bound`, `lll_first_vector_bound_norm`, from the abstract-data version `lll_first_vector_bound_abstract` and `gs_chain`.
3. (Gram–Schmidt norms do not exceed basis norms) For a decomposition `b_i = b*_i + Σ_{k<i} μ_{ik} b*_k` with `b*` orthogonal: `‖b*_i‖ ≤ ‖b_i‖`, hence `∏_{i<n}‖b*_i‖ ≤ ∏_{i<n}‖b_i‖`. Lean: `gs_norm_le_norm`, `prod_gs_norm_le`.
4. (Hadamard's inequality; Hadamard 1893) In a real inner product space of dimension `n` with orthonormal basis `e` and vectors `v_1..v_n`: `|det_e(v)| ≤ ∏‖v_i‖`. For a real `n×n` matrix `M`: `|det M| ≤ ∏_j √(Σ_i M_{ij}²)` (columns; rows by transposition). Lean: `hadamard_det_le`, `hadamard_matrix_det_le`. Both wrap Mathlib's `Orientation.abs_volumeForm_apply_le`; the new content is the statement for `Module.Basis.det` and for matrices.
5. (2D Gauss-reduced bound and its equality case) If `0 ≤ n1sq, n2sq`, `|μ| ≤ 1/2` and `n1sq ≤ n2sq + μ²n1sq`, then `(3/4)n1sq ≤ n2sq`, `n1sq² ≤ (4/3) n1sq n2sq`, and `n1sq ≤ (2/√3)√(n1sq n2sq)`. For the hexagonal basis `b1=(1,0)`, `b2=(1/2,√3/2)`: `μ=1/2`, `n1sq=1`, `n2sq=3/4`, the hypothesis `n1sq ≤ n2sq+μ²n1sq` holds with equality, and `n1sq = (2/√3)√(n1sq n2sq)` holds with equality, so the constant `2/√3` cannot be lowered in this inequality. Lean: `gauss_2d_minkowski`, `hexagonal_attains_gauss_bound`.
6. (Swap step, division form) If `n1sq > 0`, `n2projSq < δ n1sq`, `δ<1`, then `n2projSq/n1sq < δ < 1`. This is a rearrangement only, not the potential-function termination argument. Lean: `lovasz_swap_drop`.

## Proofs

1. `‖b2*+μb1*‖² = ‖b2*‖²+μ²‖b1*‖²` by orthogonality; `μ² ≤ 1/4`; hence `δ‖b1*‖² ≤ ‖b2*‖² + ¼‖b1*‖²`.
2. Step 1 applied to `(b*_i, b*_{i+1})` gives `‖b*_i‖² ≤ α‖b*_{i+1}‖²` with `α = 1/(δ−1/4) = 4/(4δ−1) ≥ 1`; by induction `‖b*_0‖² ≤ α^j‖b*_j‖²` for `j<n`. Let `j` be the largest index with `z_j ≠ 0`. Since `b_i` for `i<j` lies in the span of `b*_0..b*_i` and `b_j = b*_j + (earlier terms)`, orthogonality gives `⟨v, b*_j⟩ = z_j‖b*_j‖²`. By Cauchy–Schwarz `|z_j|‖b*_j‖² ≤ ‖v‖‖b*_j‖`, and `|z_j| ≥ 1`, so `‖b*_j‖ ≤ ‖v‖`. Then `‖b_0‖² = ‖b*_0‖² ≤ α^j‖b*_j‖² ≤ α^{n−1}‖v‖²` (`α ≥ 1`, `j ≤ n−1`). This is the argument of LLL 1982, Prop. (1.11).
3. `‖b_i‖² = ‖b*_i‖² + ‖Σ_{k<i} μ_{ik}b*_k‖²` by orthogonality of `b*_i` to earlier `b*_k`. Product by monotonicity.
4. Mathlib's Gram–Schmidt orthonormal basis `g` of `v` has `det_g(v) = ∏⟨g_i,v_i⟩` (upper triangular), and `|⟨g_i,v_i⟩| ≤ ‖v_i‖`; `|det|` is the same for every orthonormal basis (volume form). Matrix case: columns of `M` in `EuclideanSpace ℝ (Fin n)`.
5. From `n1sq ≤ n2sq+μ²n1sq` and `μ² ≤ 1/4`: `n2sq ≥ (3/4)n1sq`; multiply by `n1sq`, take square roots (`(2/√3)²=4/3`). Hexagonal values: `μ=(1/2·1+0)/1=1/2`, `n2sq=(0)²+(√3/2)²=3/4`, `√(3/4)=√3/2`, so `(2/√3)(√3/2)=1`.
6. `div_lt_iff` and transitivity.

## Novelty and prior work

Known. Result 2 is LLL 1982 Prop. (1.11); result 4 is Hadamard 1893 (Mathlib already contains the volume-form version); results 1, 5, 6 are standard steps of LLL and of Lagrange–Gauss reduction. Nothing new is claimed. The earlier version of this entry assumed the recursion `α s_k ≤ s_{k+1}` as hypothesis and presented a Gram–Schmidt norm comparison as Hadamard's inequality; both are replaced here. Prior formalizations (GitHub and literature search by the independent reviewer, 2026-12-06; the search may be incomplete): kim-em/hex-dev (`HexLLLTheory/ShortVector.lean`, Lean 4) proves the same first-vector bound `‖b₀‖² ≤ (1/(δ−1/4))^{n−1}‖x‖²` for a verified LLL output; nsglover/Lean-4.0-LLL; arclabs561/geometry-of-numbers (exact-rational LLL in Lean); leanprover/fplll (FFI with unimodular-transform check); Isabelle/HOL: Thiemann et al., *J. Automated Reasoning* 2020, doi:10.1007/s10817-020-09552-1. The present entry is therefore a re-derivation and not a first formalization. Hadamard's inequality: J. Hadamard, Bull. Sci. Math. 17 (1893).

## Verification

Lean module `formal/Formal/Geometry/LLLLattice.lean`. Python `solved/lll_lattice.py` and `tests/test_lll_lattice.py` (exact `Fraction` arithmetic): an exact textbook LLL is run on random integer bases (n = 2,3,4) at several δ; output reducedness, equality of the lattice (unimodular change of basis) and of the Gram determinant are checked; the first-vector bound is checked against an independent brute-force shortest vector (coefficient-box enumeration from the dual-basis bound, independent of LLL); Hadamard's inequality is checked exactly on random integer matrices, with a zero gap (`hadamard_gap`) for orthogonal rows and a positive gap otherwise; the Gauss–Hermite inequality is checked exhaustively on all reduced Gram matrices with entries up to 12, with `gauss_hermite_gap = 0` exactly on the hexagonal Gram matrix `[[2,1],[1,2]]`.

## Scope and limitations

- Termination and polynomial running time of LLL, and the potential-function argument, are not formalized.
- The `2^{(n−1)/2}` factor is not claimed to be sharp for LLL; only the constant in result 5 has an equality case.
- Hermite's constant `γ₂ = 2/√3` as the supremum over all lattices (existence of a Gauss-reduced basis and `b1` being a shortest vector) is not formalized; result 5 concerns the stated inequality in terms of Gram–Schmidt data.
- Vectors live in an abstract real inner product space; integer lattices in `ℤ^n` are the special case `E = ℝ^n`. Index range `i < n` of an `ℕ`-indexed family is used.
