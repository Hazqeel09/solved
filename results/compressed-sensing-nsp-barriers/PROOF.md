# Compressed sensing: null-space property, stable (noiseless) ℓ₁ stability, RIP injectivity and the spark / measurement lower bound

## Setting

Fix a real sensing matrix `A ∈ ℝ^{m×N}` (rows indexed by a finite set `κ`, `|κ| = m`; columns by a finite set `ι`, `|ι| = N`), and `s ∈ ℕ`.

* `supp x = {i : x_i ≠ 0}`; `x` is **`s`-sparse** if `|supp x| ≤ s`; `‖x‖₁ = Σ|x_i|`; `x_S` is `x` restricted to `S ⊆ ι` and `Sᶜ = ι ∖ S`.
* **NSP of order `s`** (strict): for every `h ≠ 0` with `A h = 0` and every `S` with `|S| ≤ s`: `‖h_S‖₁ < ‖h_{Sᶜ}‖₁`.
* **`ρ`-NSP of order `s`** (`ρ ≥ 0`): for every `h` with `A h = 0` and every `|S| ≤ s`: `‖h_S‖₁ ≤ ρ ‖h_{Sᶜ}‖₁`.
* **RIP of order `k` with constant `δ`**: for every `k`-sparse `z`: `(1−δ)‖z‖₂² ≤ ‖A z‖₂² ≤ (1+δ)‖z‖₂²`.
* **ℓ₀-uniqueness at sparsity `s`**: `A x = A y` with `x, y` both `s`-sparse implies `x = y`.
* `spark(A)` is the smallest size of a linearly dependent set of columns; ℓ₀-uniqueness at `s` is equivalent to "no nonzero `2s`-sparse vector in `ker A`", i.e. `spark(A) > 2s` (Result 5).

No modelling assumptions.

## Results

1. **NSP ⇒ unique ℓ₁ recovery** (Donoho–Huo 2001; Gribonval–Nielsen 2003; Foucart–Rauhut, *A Mathematical Introduction to Compressive Sensing*, Ch. 4, the NSP characterisation of ℓ₁ recovery).
   If `A` has the NSP of order `s`, `x` is `s`-sparse and `z ≠ x` satisfies `A z = A x`, then `‖x‖₁ < ‖z‖₁`.  (`nsp_recovery`; core estimate `l1_lt_of_nsp_split`.)
2. **Unique ℓ₁ recovery ⇒ NSP** (Foucart–Rauhut Ch. 4, converse direction).
   If for every `s`-sparse `x` and every `z ≠ x` with `A z = A x` one has `‖x‖₁ < ‖z‖₁`, then `A` has the NSP of order `s`.  (`nsp_of_unique_l1`.)  With 1, the strict NSP of order `s` is *equivalent* to: every `s`-sparse vector is the unique ℓ₁-minimiser of `{z : A z = A x}`.
3. **Stable-NSP ℓ₁ stability** (named `robust` in Lean; there is no noise term, unlike Foucart–Rauhut's "robust NSP") (Cohen–Dahmen–DeVore 2009, instance optimality in ℓ₁, noiseless form; Foucart–Rauhut Ch. 4, stable null-space property).
   Let `0 ≤ ρ < 1`, `A` have the `ρ`-NSP of order `s`, `|S| ≤ s`, and let `x, x̂` satisfy `A x̂ = A x` and `‖x̂‖₁ ≤ ‖x‖₁`.  Then `‖x̂ − x‖₁ ≤ ((1+ρ)/(1−ρ)) · 2‖x_{Sᶜ}‖₁`.  (`robust_nsp_stability`.)  In particular an exactly `s`-sparse `x` (take `S = supp x`) is recovered exactly by any ℓ₁-minimiser.
4. **RIP ⇒ ℓ₀-uniqueness.** If `A` satisfies RIP of order `2s` with `δ < 1`, then `A` is injective on `2s`-sparse vectors (`rip_injective`) and hence ℓ₀-unique at sparsity `s` (`l0_unique_of_rip`).
5. **ℓ₀-uniqueness ⇔ spark `> 2s`.** `A` is ℓ₀-unique at `s` iff `A z ≠ 0` for every nonzero `2s`-sparse `z` (`l0_unique_iff_no_sparse_kernel`).
6. **Measurement lower bound.** If `A` is ℓ₀-unique at `s`, then `min(2s, N) ≤ m` (`measurements_lower_bound`); consequently, RIP of order `2s` with `δ < 1` forces `min(2s, N) ≤ m` (`measurements_lower_bound_of_rip`).
7. **ℓ₁/ℓ₂ sparsity ratio** (Cauchy–Schwarz).  For any `x` and finite `S`: `‖x_S‖₁ ≤ √|S| · ‖x_S‖₂` and `‖x_S‖₁² ≤ |S| Σ_{i∈S} x_i²` (`l1_l2_sparsity_cap`).

## Proofs

**1.** Put `h = z − x` (so `A h = 0`, `h ≠ 0`) and `S = supp x`, `|S| ≤ s`; the NSP gives `‖h_S‖₁ < ‖h_{Sᶜ}‖₁`.  Since `x` vanishes on `Sᶜ`: `‖x + h‖₁ = Σ_{S}|x_i + h_i| + ‖h_{Sᶜ}‖₁ ≥ ‖x‖₁ − ‖h_S‖₁ + ‖h_{Sᶜ}‖₁ > ‖x‖₁` by the reverse triangle inequality on `S`.  And `x + h = z`.

**2.** Let `h ≠ 0`, `A h = 0`, `|S| ≤ s`.  Put `x = h_S` (`s`-sparse) and `z = −h_{Sᶜ}`.  Then `x − z = h`, so `A z = A x` and `z ≠ x` (else `h = 0`).  The hypothesis gives `‖x‖₁ < ‖z‖₁`, i.e. `‖h_S‖₁ < ‖h_{Sᶜ}‖₁`.

**3.** Let `h = x̂ − x ∈ ker A`.  Triangle inequalities give `‖x_S‖₁ − ‖h_S‖₁ ≤ ‖x̂_S‖₁` and `‖h_{Sᶜ}‖₁ − ‖x_{Sᶜ}‖₁ ≤ ‖x̂_{Sᶜ}‖₁`.  Adding and using `‖x̂‖₁ ≤ ‖x‖₁` yields `‖h_{Sᶜ}‖₁ ≤ ‖h_S‖₁ + 2‖x_{Sᶜ}‖₁`.  The `ρ`-NSP gives `‖h_S‖₁ ≤ ρ‖h_{Sᶜ}‖₁`, hence `(1−ρ)‖h_{Sᶜ}‖₁ ≤ 2‖x_{Sᶜ}‖₁`.  Finally `‖h‖₁ = ‖h_S‖₁ + ‖h_{Sᶜ}‖₁ ≤ (1+ρ)‖h_{Sᶜ}‖₁ ≤ ((1+ρ)/(1−ρ))·2‖x_{Sᶜ}‖₁`.

**4.** Let `z ≠ 0` be `2s`-sparse.  Then `Σ z_i² > 0`, so `‖A z‖₂² ≥ (1−δ)‖z‖₂² > 0` and `A z ≠ 0`.  Result 5 gives ℓ₀-uniqueness.

**5.** (⇒) Suppose `z ≠ 0`, `|supp z| ≤ 2s`, `A z = 0`.  Choose `S₁ ⊆ supp z` with `|S₁| = min(s, |supp z|)`; set `u = z·𝟙_{S₁}`, `v = −z·𝟙_{S₁ᶜ}`.  Then `u − v = z`, `|supp u| ≤ s`, and `supp v ⊆ supp z ∖ S₁` has size `|supp z| − |S₁| ≤ s`.  `A u = A v` and `u ≠ v`, contradicting ℓ₀-uniqueness.  (⇐) If `x, y` are `s`-sparse with `A x = A y` and `x ≠ y`, then `x − y` is nonzero, `2s`-sparse (`supp(x−y) ⊆ supp x ∪ supp y`) and in `ker A`.

**6.** Let `T ⊆ ι` with `|T| = min(2s, N)` and let `E : ℝ^T → ℝ^ι` be extension by zero.  `E w` is `2s`-sparse; if `A E w = 0` then `E w = 0` by Result 5, so `w = 0`.  Thus `w ↦ A E w` is an injective linear map `ℝ^T → ℝ^κ`, and `|T| = dim ℝ^T ≤ dim ℝ^κ = m`.

**7.** Cauchy–Schwarz with the all-ones vector on `S`.

## Novelty and prior work

Known.  Results 1–3 and 5–6 are standard (Foucart–Rauhut Ch. 2 and 4, Donoho–Elad 2003 for the spark criterion, Cohen–Dahmen–DeVore 2009).  Result 4 is the elementary half of the RIP theory (Candès–Tao 2005, "Decoding by Linear Programming"; Candès 2008).  The contribution is a machine-checked formalization with an explicit sensing matrix; no new mathematics is claimed.  Search record (2026-12-06): `grep -i` over Mathlib for "restricted isometry", "null space property", "compressed sensing" finds nothing; web/arXiv/GitHub search for Lean formalizations of NSP/RIP was brief and may be incomplete.

## Verification

Lean module `formal/Formal/Geometry/SparseNSP.lean`.  `tests/test_sparse_nsp.py` uses exact `Fraction` oracles: kernel by Gaussian elimination (rank–nullity), spark by brute force over column subsets, ℓ₀-uniqueness checked independently by enumerating all `s`-sparse integer vectors and detecting measurement collisions, ℓ₁ minimisation over a one-dimensional solution set by its breakpoints (for the NSP-iff-uniqueness equivalence, including the converse witness `x = h_S`, and for the stable-NSP error bound over all minimisers), exact RIP via principal minors of the Gram matrices, Vandermonde examples attaining `m = 2s`, and degenerate cases (`s = 0`, ratio exactly `1`, RIP at `δ = 1` with a kernel).

## Scope and limitations

* **RIP ⇒ NSP is not formalized** (e.g. `δ_{2s} < √2 − 1` of Candès 2008, `4/√41` of Foucart–Rauhut Ch. 6).  Hence no ℓ₁-recovery guarantee from RIP is claimed; only ℓ₀-uniqueness follows from RIP here.
* The matrix is real and finite; noisy measurements (`‖A x − y‖₂ ≤ η`) are not treated.  Result 3 is the noiseless form.
* The stable-NSP result requires `A x̂ = A x` and `‖x̂‖₁ ≤ ‖x‖₁` as hypotheses on `x̂` (e.g. `x̂` an ℓ₁-minimiser); existence of a minimiser is not proved.
* Randomised constructions satisfying RIP/NSP (Gaussian matrices etc.) are not covered.
