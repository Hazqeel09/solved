# Exact synthesis by target saturation and helper branching

**Status: research proof draft; independent mathematical review pending.** The argument below
is written in full. `tests/test_helper_search.py` compares the implementation with an
independent exhaustive search on small instances; that is finite evidence, separate from the proof.

## Setting

* A finite set `S` of positive integer *seeds*, a finite set `T` of positive integer *targets*, a cap `C ≥ 1`,
  and a *helper budget* `h ≥ 0`. All of `S ∪ T` lie in `[1, C]`.
* A *program* is a sequence of writes. Each write is `x ∘ y` with `∘ ∈ {+, −, ×, ÷}` and `x, y`
  earlier values or seeds (`x = y` allowed), the result must be a positive integer `≤ C`, and
  division must be exact. The same value is never written twice. **Storage is unrestricted**:
  every value stays available. (A bounded number of registers is a different problem; see the last section.)
* A *helper* is a written value outside `S ∪ T`. The *cost* is the number of writes. The program is
  *target-covering* if every target is a seed or is written.
* `q = |S ∪ T| + h`; `w` is the bit length of `C`.

*Saturation* of an available set `A` repeatedly adds every target missing from `A` that is the result of one legal
write from `A`, until nothing is added.

## Results

**Theorem 1 (completeness, soundness).** A target-covering program with at most `h` helpers exists
if and only if the following search succeeds: start from `A = saturation(S)`; at each of at most `h` layers
branch only on a value that is a *new non-target* result of one legal write from `A`, add it, and saturate
again; stop as soon as every target is in `A`. Searching layers in increasing order yields a program of minimum
cost `|T ∖ S| + (minimum number of helpers)` (`solved.helper_search.synthesize`).

**Theorem 2 (cost).** With `q` as above, the number of helper branches at each layer is at most `2q(q+1)`, so
at most `[2q(q+1)]^h` helper sets are explored, each with `O(|T|)` saturation rounds of finite pair enumeration
over at most `q` values; the work is `[2q(q+1)]^h` times a polynomial in `q` and `w`. For fixed `h` this is
polynomial. The bound is exponential in `h` and depends on `|T|` through `q`; it does **not** show fixed-parameter
tractability in `h` alone.

## Proofs

**Theorem 1.** *Soundness.* Every write the search emits is a legal operation on available values, with an explicit check
of positivity, the cap and exact division. Targets are written only by saturation, helpers only by branching, and
the search stops only when `T ⊆ A`.

*Normal form.* With unrestricted storage a program that writes a value twice is shortened by deleting the later write,
and a write of a seed is useless. So an optimal program writes each value of `(T ∖ S) ∪ (helpers)` exactly once; its cost is
`|T ∖ S|` plus its number of helpers. Computing a target as early as possible cannot invalidate any later operation, because
values are never removed.

*Completeness.* Let `P` be a program without repeated writes and with `j ≤ h` helpers `x₁, …, x_j` in order of appearance.
Claim: after the search has chosen `x₁, …, x_i` and saturated, the available set `A_i` contains every value that `P` writes before `x_{i+1}`
(with `x_{j+1}` the end of `P`). For `i = 0` and `i` general, induct along `P`: a target `t` written by `P` before `x_{i+1}` has operands that
`P` wrote or had earlier, hence in `A_i` by the inductive hypothesis (earlier targets) or because they are seeds or among `x₁..x_i`; so
`t` is the result of one legal write from `A_i` and saturation adds it. Then `x_{i+1}` itself is the result of a legal write from
`A_i` (its operands are among those values), it is not in `A_i` (no repeats) and is not a target, so the search branches on it. After the last
helper, every remaining target is written by `P` from earlier values, so saturation completes `T`. Hence the search with budget `h`
succeeds whenever a program with at most `h` helpers exists. Histories that reach the same helper *set* have the same saturated available set
(saturation is the least fixed point of a monotone operator), so merging them loses nothing; the retained witness is a valid construction.
The final-helper restriction used by the implementation is proved in [final-helper](../final-helper/PROOF.md). ∎

**Theorem 2.** At most `q` values are available. Two operands (unordered, repetition allowed) give `q(q+1)/2` pairs; each pair gives at
most four distinct positive results (`a+b`, `|a−b|`, `ab`, exact quotient), so there are at most `2q(q+1)` candidates per layer. Saturation
performs at most `|T|` rounds, each a pair enumeration. No integer in `[1, C]` is enumerated: the search branches on generated values only. ∎

## Worked examples (checked by the tests)

* `S = {1}`, `T = {15, 17}`, cap 256: no program with one helper, and a program with three helpers and five writes, e.g. `2 = 1+1`, `4 = 2·2`, `16 = 4·4`, `15 = 16−1`, `17 = 16+1`.
* `S = {2, 3}`, `T = {5, 6}`: zero helpers and two writes.

## Novelty and prior work

Novelty: **mixed**. The target-saturation principle (compute missing targets as soon as they are obtainable, and branch only on
non-target intermediates) is taken from the multiple-constant-multiplication (MCM) literature: Cantaloube and coauthors,
*Solving the Multiple Constant Multiplication Problem with Constraint Programming* (CP 2026, DOI 10.4230/LIPIcs.CP.2026.11),
organize their search around non-target intermediates (their Property 4.5) and propose generalizing it to straight-line programs.
The adaptation to positive integer arithmetic with `+ − × ÷`, arbitrary seeds, several targets and a polynomial bound for fixed
helper budget is written here in full; it is a straightforward adaptation, and no claim of priority is made.
Other related work, checked by title and DOI on 2026-12-06: Dempster and Macleod, *Constant integer multiplication using minimum adders*
(IEE Proc. Circuits Devices Syst. 141 (1994), DOI 10.1049/ip-cds:19941191); Voronenko and Püschel, *Multiplierless multiple constant multiplication*
(ACM Trans. Algorithms 3 (2007), DOI 10.1145/1240233.1240234); and, for the NP-hardness of multi-target addition chains,
Downey, Leong and Sethi, *Computing Sequences with Addition Chains* (SIAM J. Comput. 10 (1981), DOI 10.1137/0210047).
Search record (2026-12-06): web search for "target saturation" with "helper"/"non-target intermediates" and straight-line program synthesis found only the
CP 2026 paper; no earlier treatment for the general arithmetic setting was found; the search may be incomplete.

## Verification

`tests/test_helper_search.py` compares `synthesize` with a breadth-first search over all value sets (every instruction, every retained set)
on 180 random instances (fixed seed) with caps 3-12, up to 4 targets, helper budgets 0-2, including subtraction, exact division, duplicate seeds and infeasible
cases; every emitted tape is replayed. A second test checks the final-helper menu against every forward final helper on 200 random instances and the equality of costs with and without terminal pruning. Finite evidence only.

## Scope and limitations

* Unrestricted retention. With two registers, producing 5 overwrites a needed seed and producing 6 first does the same, so two instructions cannot visit both
  targets `5, 6` from seeds `2, 3`; three suffice by writing 5, restoring `2 = 5 − 3` and multiplying `2 × 3`. Target saturation preserves the optimum only under unlimited retention.
  A register-bounded execution needs a separate scheduling argument (see [one-shot-registers](../one-shot-registers/PROOF.md) for a fixed one-shot DAG).
* No formalization is claimed. The same argument holds for any fixed finite collection of deterministic bounded-arity operations whose feasibility is testable and whose values can be retained freely.
