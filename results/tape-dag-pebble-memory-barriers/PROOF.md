# Register need of binary expression trees (Ershov / Sethi-Ullman / Strahler number), with elementary memory-accounting lemmas

## Setting

* `BTree`: binary trees, `leaf` or `node l r`.
* **Label (Ershov / Strahler number).** `label leaf = 1`; `label (node l r) = label l + 1` if `label l = label r`, and `max (label l) (label r)` otherwise.
* **Pebble game (the register model).** A configuration is a set of nodes holding a pebble (register). One move is one of:
  place a pebble on a leaf; place a pebble on an internal node both of whose children hold pebbles, optionally removing the pebble of one of those children in the same move (the operation overwrites an operand register); remove one pebble; do nothing. Recomputation is allowed: a node may be pebbled again after its pebble was removed. A *run* starts from the empty configuration; its *cost* is the largest number of pebbles in any of its configurations. A run *pebbles the root* if the root holds a pebble at its end.
* This is the black pebble game with sliding on a tree, the standard model of register allocation for expression trees in which every leaf operand must first be loaded into a register (so a leaf costs one register). It is not the Sethi-Ullman variant in which the right operand may be used directly from memory.
* Elementary lemmas (Results 4-6) are stated for arbitrary reals, finite sets and natural numbers as written below.

## Results

1. (Ershov 1958; Sethi-Ullman 1970; Flajolet-Raoult-Vuillemin 1979.) **Upper bound.** For every binary tree `T` there is a run that pebbles the root, ends with only the root pebbled, and never holds more than `label T` pebbles. Lean: `BTree.reach_single`, `BTree.reachB_run`, first component of `BTree.pebble_number_eq_label`.
2. (Standard restriction-to-subtree argument; see Novelty.) **Lower bound, recomputation allowed.** Every run that pebbles the root passes through a configuration with at least `label T` pebbles. Hence the minimum cost of pebbling the root is exactly `label T`. Lean: `BTree.peak_lower`, `BTree.pebble_number_eq_label` (both components).
3. **Corollaries.** The complete binary tree of height `h` has `label = h + 1`, so its minimum cost is `h + 1`; a left comb with `k + 2` leaves has `label = 2` and minimum cost `2`. Lean: `BTree.label_complete`, `BTree.complete_tree_pebble_number`, `BTree.label_comb`, `BTree.comb_pebble_number`.
4. (Elementary.) If a schedule holds all values of a set `S` simultaneously, each value occupying at least `wmin`, and the total is at most `Mpeak`, then `|S| wmin <= Mpeak`. Lean: `cut_live_mem_floor`.
5. (Elementary.) Composition of functions is associative, if `g' (f x) = g (f x)` then `h (g' (f x)) = h (g (f x))`, and real costs add associatively. Lean: `splice_congruence`. (Previously presented as "cut/glue semantic invariance"; it is only this.)
6. (Elementary.) AM-GM for the two-level checkpoint cost model: for `T > 0`, `M > 0`: `2 sqrt(T) <= M + T / M`, with equality at `M = sqrt(T)` and strict inequality for `M != sqrt(T)`. Lean: `checkpoint_cost_amgm`. This is the "square-root checkpointing" cost model (Chen-Xu-Zhang-Guestrin 2016), **not** Griewank's binomial reversal schedule (see Scope).
7. (Elementary.) `L0 + nAlloc + nCopy - nDisc <= L0` iff `nAlloc + nCopy <= nDisc` over the integers. Lean: `copy_discard_slots`.

## Proofs

Notation: `a = label l`, `b = label r`, `k = label (node l r)`; `size C` is the number of pebbles of `C`.

**Result 1 (upper bound), by induction on the tree.** A leaf: place a pebble (cost `1`). For `node l r` with `b <= a`: (i) pebble `l` with at most `a <= k` pebbles, ending with only `l`'s root pebbled (induction); (ii) holding that one pebble, pebble `r` with at most `b` additional pebbles, so at most `b + 1 <= k` in total (`b + 1 <= a` if `b < a`, and `b + 1 = k` if `a = b`); (iii) place the root by sliding from `l`'s root (2 pebbles `<= k`, as `k >= 2`); (iv) remove `r`'s root, leaving only the root. If `b > a` swap the roles of `l` and `r`. Intermediate lifting lemmas (`reachB_left`, `reachB_right`) show that a run in a subtree, with the other components frozen, is a run of the whole tree whose size is the sum.

**Result 2 (lower bound), by induction on the tree, over arbitrary runs.** Claim `P(T)`: in every run `s_0 = empty, ..., s_n` whose last configuration pebbles the root, some `s_i` has `size >= label T`. Leaf: the last configuration holds the leaf. Node `T = node l r`: let `m + 1` be the first index at which the root holds a pebble (so the root is unpebbled at `m`; only a root-placing or root-removing move changes the root's status, and removal cannot occur between the first placement and `m + 1`, since `m + 1` is the first index with the root pebbled; so the step `m -> m + 1` is a placement). That move needs both children pebbled in `s_m`. Restricting the run to `l` (resp. `r`) gives a run of `l` (resp. `r`): moves elsewhere become "do nothing", the slide from a child becomes the removal of that child's pebble, and sizes do not increase.
 * If `a != b`, `label T = max a b`: apply the induction hypothesis to the restricted run of the subtree with the larger label; its peak is at most `size` of the whole configuration.
 * If `a = b`, `label T = a + 1`. Let `sL` (resp. `sR`) be the last time `<= m` at which the left (resp. right) subtree is empty (exists: time 0). Say `sL <= sR` (the other case is symmetric). From time `sR`, the restriction to `r` is a run from the empty configuration that pebbles `r`'s root at time `m`; by induction it reaches `a` pebbles in `r` at some `i` with `sR <= i <= m`. Since `a >= 1`, `i != sR` (the right subtree is empty at `sR`), so `i > sR >= sL`, hence by maximality of `sL` the left subtree is nonempty at `i`. Therefore `size s_i >= a + 1`.
 This combinatorial step is the lemma `combine_peaks`.

**Result 3.** `label (complete (h + 1)) = label (complete h) + 1` since both children are equal; the comb has `label 2` by induction: `label(comb 1) = 1 + 1 = 2`, and `label (node t leaf)` with `label t = 2 != 1` is `max 2 1 = 2`.

**Results 4-7.** (4) sum of `|S|` terms each `>= wmin`. (5) `rfl`, `congrArg`, `ring`. (6) `M + T/M - 2 sqrt(T) = (M - sqrt(T))^2 / M`. (7) `omega`.

## Novelty and prior work

Known. Results 1-3: Ershov (1958, "On programming of arithmetic operations", Comm. ACM 1(8)); Sethi and Ullman (1970, "The generation of optimal code for arithmetic expressions", J. ACM 17(4)); Flajolet, Raoult and Vuillemin (1979, "The number of registers required for evaluating arithmetic expressions", Theoret. Comput. Sci. 9) who identify the register number with the Strahler-type number; the pebble-game formulation is Paterson-Hewitt (1970). The lower bound for runs *with recomputation* proved here follows the standard argument that a run restricted to a subtree is a run of the subtree; it is stated for this sliding model and has not been compared line by line with the literature. Results 4-7 are elementary.

Search record (2026-12-06): grep of the pinned Mathlib tree for "pebbl", "Strahler", "Ershov", "Sethi" found nothing relevant. A GitHub code search for Lean files found a Horton-Strahler number of tree-like resolution derivations in `cslib-community/cslib-frontier` (a different statement: proof-space bounds) and no Lean formalization of the Sethi-Ullman / Ershov register-need theorem; the search may be incomplete (GitHub rate limit reached).

## Verification

Lean module `formal/Formal/Geometry/TapePebble.lean` (self-contained, imports only Mathlib). Python (`solved/tape_pebble.py`, `tests/test_tape_pebble.py`) solves the pebble game exactly by breadth-first search over all configurations (bitmasks) and compares the least cost with the label recursion on **every** binary tree with up to 8 leaves (429 trees with 8 leaves; 1 + 1 + 2 + 5 + 14 + 42 + 132 + 429 trees in total), on complete trees up to height 3, on left combs up to 9 leaves, and on random trees with 9-11 leaves. It also checks that `label - 1` pebbles do not suffice for the complete tree of height 3. The elementary lemmas are checked with exact rational/integer arithmetic.

## Scope and limitations

* The model is the black pebble game with sliding. Models without sliding (the result is held in a fresh register) have a different minimum cost and are not covered. The Sethi-Ullman variant that reads the right operand from memory is not covered.
* Only trees (no shared subexpressions). Pebbling DAGs is NP-hard in general (Sethi 1975) and not treated.
* **Griewank's binomial checkpointing is not formalized.** The optimal number of reversible steps with `s` checkpoints and `t` recomputation sweeps is `binomial(s + t, s)` (Griewank 1992; Griewank-Walther 2000, Algorithm 799 `revolve`); that is a different, harder theorem than Result 6, which is only the AM-GM step for a two-level cost.
* Results 4, 5 and 7 are one-line arithmetic and are listed for completeness; nothing about tapes, digests or automatic differentiation is proved beyond them.
