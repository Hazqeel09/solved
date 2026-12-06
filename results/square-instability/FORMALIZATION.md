# Formal statement correspondence

The main manuscript claim is that the minimum number of increasing addition–multiplication writes from 1 is eight for both 267 and 267², disproving universal one-write growth under squaring. The same file also formalizes the explicit infinite construction consequence.

| Mathematical object or step | Lean definition or theorem |
|---|---|
| Retained earlier values, newest first | `List Nat` history in `Reach` |
| A legal sum or product of any earlier pair | `Recipe` |
| Exactly k strictly increasing writes ending at n | `Reach n k [1]` |
| Minimum instruction cost | `Minimum` |
| Completeness of all-pairs next choices | `mem_options` |
| Every retained value is at most the current head | `HeadBound`, preserved by `cons_bound` |
| Valid maximum-growth pruning | `peak_mono`, `growth_mono`, `growth_steps`, `recipe_bound`, `reach_bound` |
| Complete last-step test | `oneStep_complete` |
| Every legal chain survives the bounded search | `search_complete` |
| No chain of length at most seven reaches either target | `no_seven_for_267`, `lower_267`, `no_seven_for_square`, `lower_square` |
| Explicit eight-write chains | `upper_267`, `upper_square` |
| ℓ(267)=ℓ(267²)=8 | `exact_pair` |
| Counterexample to universal one-write growth | `square_instability`, `no_universal_increment` |
| Eight-write squared construction followed by arbitrary further squares: an upper bound of `8+k` writes for `267^(2^(k+1))`, and `8+k < 8+(k+1)` (the cost of squaring the optimal 267 chain `k+1` times) | `square_extension`, `upper_ray`, `cheaper_power_family` |

`Reach` uses natural numbers, starts from `[1]`, and permits only sums or products of retained values. Strict increase is a constructor premise. Positivity follows from the initial 1 and strict increase. Repeated operands are permitted. Storage is unrestricted. There is no subtraction, division, external seed, implicit square-root operation or unit-cost exponentiation in this model.

The search's target cap loses no chain: `head_le_target` derives it from the strictly increasing path ending at the target. Duplicate removal preserves membership by `mem_unique`. The formal lower bounds use only search completeness; the upper bounds are explicit relation proofs and do not depend on a separate search-soundness argument. The closed false results are ordinary kernel reductions, not `#eval` outputs or `native_decide` certificates. The repository's axiom audit covers every theorem in the file.

The full formalization claim excludes the separate least-exception search over 2–266 and the optimality census through eight squarings. It also excludes a model with nonmonotone, negative, subtractive or division steps. No claim that the example was previously unknown is formalized or inferred.

`cheaper_power_family` states `Reach (iterSq (k+1) 267) (8+k) [1] ∧ 8+k < 8+(k+1)` for every `k : Nat`: an upper bound on the cost of the target together with an arithmetic inequality. It does not state that `8+k` is the minimum cost of the target; the finite census (k=1,…,8 in PROOF.md indexing, i.e. Lean k=0,…,7) of optimality is outside the formalization.

## Modelling assumptions taken as hypotheses

None beyond the model stated above (increasing chains of natural numbers from 1 with sums and products of retained values, unrestricted storage).

## Not formalized

See the exclusions in the paragraphs above: the Python searches and censuses, models with subtraction, division or seeds, and any novelty or priority claim.

## Trust

Kernel checking by `lake build` of the `lean/` project; the closed false searches use `decide`, not `native_decide`. Axioms of every registered theorem are audited by `python -m scripts.check_formalization` (Lean 4.8.0); only `propext`, `Classical.choice` and `Quot.sound` are permitted.
