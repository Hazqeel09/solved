# Exact register requirements for a fixed one-shot DAG

**Status: research proof draft; independent mathematical review pending.** The dynamic
program is exact for the model below and exponential in the number of rules. Tests compare it
with a slot-by-slot machine simulation on small DAGs; those tests are finite evidence, and
the correctness argument is the proof below.

## Setting

A *problem* consists of
* distinct seed labels `S = (s₁,…,s_k)`;
* a set `R` of *rules*, one per distinct result label `v ∉ S`, each with two operand labels
  `a_v, b_v ∈ S ∪ R` (the operands may coincide); the dependency relation `v ← a_v, b_v` must be acyclic;
* a set `K ⊆ S ∪ R` of *pinned* labels.

A *machine* with `m` registers holds at most one value per register. Initially the seeds occupy `k`
distinct registers (`m ≥ k` is needed). One step *executes* a rule `v`: both operands must currently be held,
and `v` is written into a register that is empty or whose current value is discarded;
the discarded value may be one of the operands (reads precede the overwrite). Every rule is
executed exactly once (**no rematerialization**: a discarded value is never recomputed), in any order
compatible with availability. At the end every pinned label must be held. Placement of values in
registers is free. (Arithmetic meaning is irrelevant; only the dependency structure matters.)
`reg(S,R,K)` is the least `m` for which a successful execution exists.

*Modelling assumptions taken as part of the model:* one-shot execution, destructive overwrite
with read-before-write, free placement, pinned values must survive to the end, unused seeds
occupy their initial registers until overwritten.

## Results

1. **Local requirement.** Let `I` be the set of labels already computed (seeds plus executed
   rules) and, for `I`, let `L(I)` (*live set*) be the labels in `I` that are pinned or are an
   operand of a rule not yet executed. Executing an enabled rule `v` (operands in `I`, `v ∉ I`)
   can be done with `m` registers, keeping all of `L(I)` that is still live afterwards, if and
   only if `|L(I)| ≤ m` and `1 + |L(I ∪ {v}) \ {v}| ≤ m`.
2. **Dynamic program.** `reg(S,R,K) = max(k, P(S))`, where for `|I| = |S| + |R|`
   `P(I) = |K|`, and otherwise
   `P(I) = min over enabled v of max(|L(I)|, 1 + |L(I ∪ {v}) \ {v}|, P(I ∪ {v}))`
   (`implementation: solved/registers.py, minimum_registers`). There are at most `2^{|R|}` states
   (executed sets), and the work is `O(2^{|R|} · |R|²)` set operations. No better bound is claimed.

## Proofs

**Result 1.** Any register machine that has executed exactly the rules in `I∖S` and is able to
finish the remaining rules must still hold every label of `L(I)`: a pinned label is needed at the end and an
operand of an unexecuted rule is needed when that rule runs; with no rematerialization a
discarded such label could never return. Labels outside `L(I)` are dead and may be discarded
freely. So at the moment before executing `v` at least `|L(I)|` registers are occupied by needed
values. The step writes `v` into a register that is empty or whose content is dead after the step;
the values that must survive the step are exactly `L(I ∪ {v}) \ {v}` (the labels live after the
step other than `v` itself), and `v` itself needs one register. Hence `1 + |L(I ∪ {v}) \ {v}| ≤ m`
is necessary. Conversely, if both inequalities hold, the machine keeps the live values in place
and writes `v` into a register holding a value outside `L(I ∪ {v}) \ {v}` (an operand that dies at this
step, or a dead value), or an empty one; one exists because at most `|L(I∪{v}) \ {v}| ≤ m − 1` registers hold
surviving values. Reading precedes the overwrite, so overwriting a consumed operand is legal. ∎

**Result 2.** A successful execution is an ordering of the rules in which each rule is enabled when
executed; by Result 1 it fits in `m` registers exactly when every step satisfies the two inequalities,
the pinned labels fit at the end (`|K| ≤ m`), and `m ≥ k` for the initial placement of the seeds.
The state after any prefix of the ordering is determined by the executed set `I` alone (live sets and register
needs depend only on `I`), which gives the stated recursion by minimizing, over all enabled choices, the
maximum requirement along the way. The peak of an execution is the maximum over its steps;
taking `P(I)` as the minimum peak over completions from `I` is the standard principle of
optimality for a minimax over paths in a DAG of states. Cyclic dependencies leave a state without
enabled rules and raise `ValueError`. Distinctness of labels and unknown pinned labels are also
rejected. ∎

## Worked examples and the recomputation caveat

* Seeds `2,3`, rules `5 ← (2,3)`, `6 ← (2,3)`, nothing pinned: `reg = 3` (both results must be written while
  both seeds are still needed for the second rule).
* In the *unrestricted* instruction model with recomputation and subtraction, two registers suffice
  to visit both targets: write `5 = 2+3` over 2, recompute `2 = 5−3` over 5, write `6 = 2×3`. So a one-shot
  rejection cannot eliminate a program that permits recomputation. The test
  `test_recomputation_model_is_strictly_stronger` replays that arithmetic.
* A fixed output-register assignment for the pinned values would need additional constraints and is not modelled.

## Novelty and prior work

Novelty: **known**. The model is the no-recomputation ("one-shot") register-allocation / pebbling
problem for DAGs, and the exhaustive dynamic program over executed sets is an elementary exact method for it (no specific source for this program is claimed; the model and its hardness are Sethi 1975); the entry is a
careful instance, with exit pins and destructive overwrite, and claims nothing new.

* Sethi and Ullman, *The Generation of Optimal Code for Arithmetic Expressions*, J. ACM 17 (1970)
  715-728 (DOI 10.1145/321607.321620): optimal register use for expression *trees*, a polynomial
  algorithm; DAGs with shared subexpressions are harder.
* Sethi, *Complete Register Allocation Problems*, SIAM J. Comput. 4 (1975) 226-232
  (DOI 10.1137/0204020): register allocation for straight-line code on DAGs without recomputation is NP-complete.
* Aho, Johnson and Ullman, *Code Generation for Expressions with Common Subexpressions*,
  J. ACM 24 (1977) 146-160 (DOI 10.1145/321992.322001), and Bruno and Sethi, *Code Generation for a
  One-Register Machine*, J. ACM 23 (1976) 502-510 (DOI 10.1145/321958.321971).
* Gilbert, Lengauer and Tarjan, *The Pebbling Problem is Complete in Polynomial Space*,
  SIAM J. Comput. 9 (1980) 513-524 (DOI 10.1137/0209038): with recomputation the pebbling problem is PSPACE-complete.
* The recent *The DAG Visit Approach for Pebbling and I/O Lower Bounds*
  (FSTTCS 2022, DOI 10.4230/LIPIcs.FSTTCS.2022.7) studies visit-order lower bounds; its model is different.

These titles and DOIs were checked against Crossref/DataCite on 2026-12-06. The statements about
NP-completeness and PSPACE-completeness are quoted from the papers' titles and well-known
results and are not used in any proof here.

## Verification

`tests/test_registers.py` compares `minimum_registers` with `possible`, an independent
simulation of the actual machine with explicit slot contents, which tries every execution order and every
destination register, on: all 3-rule DAGs over two seeds with three pin sets; all 4-rule DAGs over
two seeds without pins (2700 DAGs); 250 random DAGs (fixed seed) with 1-3 seeds, up to 5 rules,
repeated operands and random pins; the boundary cases of no rules, only seeds, unused seeds, and pinned
seeds; and input validation (duplicate labels, a result named as a seed, an unknown pinned label, a rule
with three operands, a cyclic rule set). Both the minimum and its tightness (`m−1` registers
is infeasible in the simulation) are checked.

## Scope and limitations

* Exponential in the number of rules; intended for small instances.
* Recomputation is excluded by definition; no claim is made for models that allow it.
* Arithmetic validity of the DAG is separate; names only identify dependencies.
