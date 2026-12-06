# Factor recovery through guarded arithmetic paths

**Status: research proof draft; independent mathematical review pending.** The arguments are written in full
below and are not formalized. Tests compare backward intervals with exhaustive forward enumeration on small instances
(finite evidence).

## Setting

Fix a cap `C ≥ 1`. A *guarded path* is a finite sequence of instructions acting on a current value `v`, starting from
`v₀ = x_i x_j` (the product of two unknown positive integer factors). Each instruction is one of `v + k`, `v − k`, `k − v`, `k·v`, `v / k` (exact), `k / v` (exact), `v + v`, `v · v`, `v / v`, `v − v`, with side operand `k` a fixed constant
(`1 ≤ k ≤ C`); a *repeated-operand* instruction uses `v` twice. An input is *legal* if every intermediate value (including `v₀` and the output) is a positive integer `≤ C` and every division is exact. An observation `e` is a path `π_e` on an edge `ij` together with an integer output
interval `[L_e, U_e]`; the observation holds if the path is legal and its output lies in the interval. Factors have finite domains `[m_i, M_i] ⊆ [1, C]`. A *guarded system* is a graph of such observations.

## Results

**Theorem 1 (backward intervals).** For a path `π` and output interval `J ⊆ [1, C]`, define backward intervals by processing instructions in reverse order, starting from `J`, using the table below and intersecting with `[1, C]` after every step.
Then every legal input whose output lies in `J` belongs to the resulting interval `I`. If the path contains no division, `I` is exactly the set of legal inputs with output in `J`.

**Theorem 2 (reconstruction).** Let the backward intervals `I_e = [L'_e, U'_e]` of a guarded system form a connected graph in which every width `U'_e − L'_e` is less than `min(m_i, m_j)` for its edge, and which has an odd cycle (loops count) or an anchored factor. Then the following procedure decides the system: (1) compute the unique candidate factor tuple of the product system `L'_e ≤ x_i x_j ≤ U'_e` by the algorithm of
[narrow-products](../narrow-products/PROOF.md); (2) execute every original path on the candidate's factor products, checking positivity, cap and exact division at every instruction; (3) verify every output interval. It returns the unique legal assignment or proves that none exists. Its bit complexity is polynomial in the size of the encoded paths, graph and bounds.
(`solved.path_intervals`.)

## Backward inverse table

| Forward operation | Inverse interval for output in `[L, U]` |
|---|---|
| `v + k` | `[L − k, U − k]` |
| `v − k` | `[L + k, U + k]` |
| `k − v` | `[k − U, k − L]` |
| `k v` | `[⌈L/k⌉, ⌊U/k⌋]` |
| `v / k`, exact | `[kL, kU]`, with divisibility checked during replay |
| `k / v`, exact | `[⌈k/U⌉, ⌊k/L⌋]`, with divisibility checked during replay |
| `v + v` | `[⌈L/2⌉, ⌊U/2⌋]` |
| `v · v` | `[⌈√L⌉, ⌊√U⌋]` |
| `v / v` | `[1, C]` if `1 ∈ [L, U]`, otherwise empty |
| `v − v` | empty (the value 0 is not positive) |

## Proofs

**Theorem 1.** Each row follows by solving the corresponding inequality over positive integers: for instance `L ≤ k − v ≤ U ⇔ k − U ≤ v ≤ k − L`; `L ≤ kv ≤ U ⇔ ⌈L/k⌉ ≤ v ≤ ⌊U/k⌋`; `L ≤ k/v ≤ U` with `v ≥ 1` gives `k/U ≤ v ≤ k/L`; `L ≤ v·v ≤ U ⇔ ⌈√L⌉ ≤ v ≤ ⌊√U⌋`. Rows without division are equivalences, rows with exact division are implications (the converse
may fail because of divisibility). An empty interval proves that the path has no legal input. By induction over the reversed instructions, every legal input survives each step, since legality requires every intermediate to lie in `[1, C]`, which is exactly the intersection performed after each step. For division-free paths each step is an equivalence, so the final interval is exactly the set of legal inputs.
Intersecting with the cap at every step prevents an overflowing operation from being legitimized by a later cancellation: multiplying 9 by 2 and then dividing by 2 under cap 10 is illegal although the simplified expression equals 9. With division, intermediate integrality can leave holes: dividing by 2 and then multiplying by 2 from output interval `[2, 4]` yields `[2, 4]` for the input interval, but input 3 fails exact replay. ∎

**Theorem 2.** Every legal assignment of the guarded system satisfies the relaxed product system by Theorem 1. By the uniqueness theorem of [narrow-products](../narrow-products/PROOF.md) the relaxed system has at most one assignment, so the original system has at most one. If the product algorithm reports infeasibility, so is the guarded system; otherwise its unique candidate is the only possible legal assignment, and steps (2)-(3) test it exactly. Hence a failed replay proves infeasibility and a successful replay returns the unique legal assignment. For a system without an odd cycle or anchor, an unanchored bipartite component is enumerated over explicit palettes if given (see [product-palettes](../product-palettes/PROOF.md)) and the same guards are applied to each candidate.
Complexity: each backward pass costs `O(|π_e|)` operations on integers at most `C` in size (intervals are clipped to `[1, C]` at every step), including integer square roots; repeated squaring in a path could produce an expanded polynomial of exponential degree in the path length, but the algorithm never expands it, it keeps the program representation. The product reconstruction is polynomial by narrow-products, and replay is `O(Σ|π_e|)`. ∎

## Novelty and prior work

Novelty: **mixed**. Backward propagation of interval constraints through arithmetic operations is a standard technique of interval constraint programming (the HC4-revise algorithm; Benhamou, Goualard, Granvilliers and Puget, *Revising hull and box consistency*, ICLP 1999, DOI 10.7551/mitpress/4304.003.0024) and of backward abstract interpretation; backward analysis is also used in program synthesis,
for example Lee, Lee and Yi, *Inductive Program Synthesis by Meta-Analysis-Guided Hole Filling* (Proc. ACM Program. Lang. 2026, DOI 10.1145/3776694), cited as related work (not re-read in full for this entry). The exact positive-integer inverse table with cap and divisibility guards, and the combination with the narrow-product uniqueness theorem
and exact replay, are written here. Search record (2026-12-06): web search for "backward interval propagation exact integer arithmetic factor recovery" and the CP/interval-analysis literature: no earlier treatment of this exact combined statement was found; the search may be incomplete.

## Verification

`tests/test_path_intervals.py`: backward intervals are compared with every input in 1,600 small random path problems (division-free preimages agree exactly; all legal inputs survive the division relaxations); 180 complete factor-assignment checks cover scaled and shifted triangles; repeated squaring, large caps, empty preimages, intermediate overflow and one-shot path iterators are tested explicitly.
Finite evidence only.

## Scope and limitations

* Positive exact arithmetic with a cap; a model with other operations is not covered.
* Uniqueness needs the narrow-width hypothesis on the *backward* intervals; wider systems are not claimed to be uniquely recoverable.
* Numerical recovery only: no minimum-cost program for constructing the recovered values is claimed.
