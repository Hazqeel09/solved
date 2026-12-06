# Low-Rank Adapter Parameter Count, Singular-Value Tail Floor, and Task-Vector Merging Algebra

## Setting

Real numbers and real finite-dimensional inner-product spaces. A LoRA adapter (Hu et al. 2021) represents a weight update of an `m x n` matrix as `B A` with `B : m x r`, `A : r x n`. Parameter counts are `r(m+n)` versus `mn`. Singular values are Mathlib's `LinearMap.singularValues` (descending). Results 5 and 6 are elementary algebra; they say nothing about when task arithmetic or TIES merging works in practice (Ilharco et al. 2023; Yadav et al. 2023 motivate the setting only).

## Results

1. **Parameter-count threshold** (elementary). For positive integers `m, n` and any natural `r`: `r(m+n) < mn <-> r < mn/(m+n)`, and `r(m+n)/(mn) = r(1/m + 1/n)`. `Formal.Stats.LoRAMerge.lora_rank_param_budget`.
2. **A LoRA product has rank at most `r`.** `rank(B A) <= r`. `Formal.Stats.LoRAMerge.lora_product_rank_le`.
3. **Eckart-Young-Mirsky floor for LoRA products** (Eckart-Young 1936; Mirsky 1960; Mathlib-based proof in `Formal.Stats.EckartYoung`). For `A` real `m x n` and all `B' : m x r`, `A' : r x n`: `sum_{j >= r} sigma_j(A)^2 <= sum_ij (A_ij - (B'A')_ij)^2`, where `tailSq` sums over `r <= j < n`. Attainment (by a truncated SVD, a rank-`<= r` matrix) is `Formal.Stats.EckartYoung.eym_matrix`. `Formal.Stats.LoRAMerge.lora_frobenius_floor`.
4. **Tail envelope.** (a) for a sorted nonnegative sequence `sigma : Fin d -> R`, `r < d`: `sigma_r^2 <= T <= (d - r) sigma_r^2` where `T = sum_{i >= r} sigma_i^2` (`sorted_tail_sq_envelope`). (b) Both ends are attained: `sigma = 1` (upper), `sigma_i = [i <= r]` (lower) (`sorted_tail_sq_envelope_attained`). (c) The same bounds hold for the singular values of any real `m x n` matrix with `r < n` (`matrix_tail_envelope`). `Formal.Stats.LoRAMerge.sorted_tail_sq_envelope`, `Formal.Stats.LoRAMerge.sorted_tail_sq_envelope_attained`, `Formal.Stats.LoRAMerge.matrix_tail_envelope`.
5. **Task-vector interference** (elementary). For `Delta_1..Delta_K` in a real inner-product space: `||sum Delta_i||^2 = sum ||Delta_i||^2 + sum_{i != j} <Delta_i, Delta_j>`; pairwise orthogonality kills the cross term. `Formal.Stats.LoRAMerge.task_arith_interference`.
6. **Zero interference on annihilated inputs** (elementary). Linear `W, Delta_1, Delta_2` and inputs `x, y` with `Delta_2 x = 0`, `Delta_1 y = 0`: `(W + Delta_1 + Delta_2) x = (W + Delta_1) x` and `(W + Delta_1 + Delta_2) y = (W + Delta_2) y`. `Formal.Stats.LoRAMerge.ortho_task_zero_interf`.
7. **Sign-conflict averaging** (elementary). For `d1 > 0 > d2`: `(d1^2 + d2^2)/2 - ((d1+d2)/2)^2 = (d1 - d2)^2/4 > 0` and `|(d1+d2)/2| < max(|d1|, |d2|)`. `Formal.Stats.LoRAMerge.sign_conflict_ties_loss`.

## Proofs

1. Multiply by the positive `m + n`. 2. `rank(BA) <= rank B <= r` (Mathlib `Matrix.rank_mul_le_left`, `rank_le_width`). 3. By 2 and `eym_matrix`'s lower bound, which reduces to a Bessel/rearrangement argument (Horn-Johnson, *Matrix Analysis*, Thm 7.4.9.1 for Frobenius). 4. `T` contains the term `i = r`; every term is `<= sigma_r^2` by monotonicity and there are `d - r` terms; the two witnesses are evaluated directly; (c) uses `singularValues_antitone`, `_nonneg`. 5. Expand the inner product and separate `i = j`. 6. Linearity. 7. Algebra; `d1 > 0 > d2` gives `|d1 + d2| < 2 max`.

## Novelty and prior work

Known, standard linear algebra. The Eckart-Young-Mirsky theorem is cited (not re-proved here; the Lean proof lives in `Formal.Stats.EckartYoung`, owned by another entry). No novelty is claimed. The earlier claim that the tail envelope was "sharp" had no attainment proof; Result 4(b) now gives it.

## Verification

Lean: `formal/Formal/Stats/LoRAMerge.lean` (imports `Formal.Stats.EckartYoung`). Python `tests/test_lora_merge.py`: exhaustive grid of `(m, n, r)` for the parameter threshold including the equality boundary; random rational `B'A'` products against the exact diagonal tail floor and the attaining truncation (independent of the closed form: the error is computed from the matrices); attainment instances of the envelope; seeded random task-vector decompositions; invalid inputs.

## Scope and limitations

Frobenius norm only. No claim that low-rank adaptation or merging preserves downstream accuracy, and the "disjoint subspace" result is the pointwise statement `Delta_2 x = 0`, `Delta_1 y = 0`. The tail floor is for approximating a given matrix by rank-`r` products, not for fine-tuning dynamics.
