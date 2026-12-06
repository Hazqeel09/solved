# Formalization: `lora-subspace-merge-barriers`

Module: `formal/Formal/Stats/LoRAMerge.lean`, namespace `Formal.Stats.LoRAMerge`; imports `Formal.Stats.EckartYoung` (and through it `Formal.Stats.RidgeCapacity`). Lean 4.34.1, Mathlib (pinned in `formal/lake-manifest.json`).

| PROOF.md result | Lean theorem | Content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Stats.LoRAMerge.lora_rank_param_budget` | `0 < m, n`, any `r`: `r(m+n) < mn <-> (r:R) < mn/(m+n)`; ratio identity. |
| 2 | `Formal.Stats.LoRAMerge.lora_product_rank_le` | `B : m x r`, `A : r x n` real: `(B * A).rank <= r`. |
| 3 | `Formal.Stats.LoRAMerge.lora_frobenius_floor` | `tailSq (toEuclideanLin A) r <= sum_ij (A_ij - (B' * A')_ij)^2` for all `B' : m x r`, `A' : r x n`. |
| 4a | `Formal.Stats.LoRAMerge.sorted_tail_sq_envelope` | `sigma : Fin d -> R` nonneg, antitone, `r < d`: `sigma_r^2 <= T <= (d-r) sigma_r^2`. |
| 4b | `Formal.Stats.LoRAMerge.sorted_tail_sq_envelope_attained` | `r < d`: constant-1 sequence attains the upper end; `[i <= r]` attains the lower end (explicit witnesses). |
| 4c | `Formal.Stats.LoRAMerge.matrix_tail_envelope` | real `m x n` matrix, `r < n`: `sigma_r^2 <= tailSq <= (n-r) sigma_r^2`. |
| 5 | `Formal.Stats.LoRAMerge.task_arith_interference` | Decomposition of `||sum Delta_i||^2` in a real inner-product space; orthogonal case. |
| 6 | `Formal.Stats.LoRAMerge.ortho_task_zero_interf` | `Delta_2 x = 0`, `Delta_1 y = 0` give the two merge equalities. |
| 7 | `Formal.Stats.LoRAMerge.sign_conflict_ties_loss` | `0 < d1`, `d2 < 0`: identity, positivity, strict magnitude shrinkage. |

Renamed: `svd_trunc_frob_spectral` is now `sorted_tail_sq_envelope` (it is about a sorted sequence, not an SVD).

## Modelling assumptions taken as hypotheses

- Result 4a: the sequence is sorted and nonnegative (as singular values are; 4c discharges this for matrices).
- Results 5-7: no modelling assumption beyond the stated hypotheses.

## Not formalized

- The Eckart-Young-Mirsky theorem itself lives in `Formal.Stats.EckartYoung` (`eym_matrix`, `eym_min_value`) and is only cited here.
- Any statement that LoRA or merging works in practice; that every rank-`<= r` matrix factors as `B' A'` (not needed: Result 3 is stated for products).

## Trust

Kernel-checked; axiom audit in the generated `formal/FormalTests/Axioms.lean`. Depends on the status of `Formal.Stats.EckartYoung`.
