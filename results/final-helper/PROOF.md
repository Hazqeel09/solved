# A complete finite menu for the final helper

**Status: research proof draft; independent mathematical review pending.** The argument is
written in full below; the tests are finite evidence against an exhaustive forward search.

## Setting

As in [target-saturation](../target-saturation/PROOF.md): positive integers in `[1, C]`, operations `+ − × ÷` (exact division,
positive results, cap `C`), **unrestricted retention**, targets `T`, a bank `K` of available values that is *saturated* (no missing target
is the result of one legal write from `K`). Assume `K ≠ ∅` and some target is missing, `T ∖ K ≠ ∅`.
Exactly one helper `x ∉ K ∪ T` remains to be written, after which further target writes complete `T`.

*Menu.* `Menu(K, T)` is the set of values `x ∉ K` such that `1 ≤ x ≤ C`, `x` is the result of one legal write from `K`, and
either
* there are `t ∈ T ∖ K` and `k ∈ K` with `t = x ∘ k` or `t = k ∘ x` for some `∘ ∈ {+, −, ×, ÷}` (six inverse forms
  `t−k, t+k, k−t, tk, t/k` (when `k | t`), `k/t` (when `t | k`)), or
* `x = t/2` for some even `t ∈ T ∖ K`, or `x = √t` for some perfect square `t ∈ T ∖ K`.

## Results

**Theorem.** If some continuation (further writes, with exactly one more helper `x`) completes `T`, then there is a continuation of
no greater cost whose helper lies in `Menu(K, T)`. The menu has at most `(6|K| + 2)·|T ∖ K|` candidates before deduplication
(implemented by `solved.helper_search.terminal_menu`; the search verifies each candidate by saturation, so the menu is a necessary condition
only).

## Proof

Because `K` is saturated, no missing target can be written from `K` alone, and exactly one helper remains, so the next write of the
continuation is `x` itself (only `x` is writable and it is the only non-target write left). Hence `x` is the result of one legal write from `K`.
Let `t ∈ T ∖ K` be the first target written after `x`. Before that write the available values are `K ∪ {x}`, so `t = u ∘ v` with `u, v ∈ K ∪ {x}`. Since `K` alone
does not give `t`, at least one operand is `x`.

* If exactly one operand is `x` and the other is `k ∈ K`, then `t = x ∘ k` or `t = k ∘ x`. Solving for `x` gives one of `t − k` (from `x + k = t`),
  `t + k` (from `x − k = t`), `k − t` (from `k − x = t`), `t / k` (from `x·k = t`, needs `k | t`), `t·k` (from `x / k = t`) and `k / t` (from `k / x = t`, needs `t | k`):
  six forms per pair `(t, k)`. So `x` is in the menu.
* If both operands are `x`: `t = x + x` gives `x = t/2`; `t = x·x` gives `x = √t`; `t = x − x = 0` is not positive, hence illegal; `t = x / x = 1` is excluded because
  `1 = k / k` for any `k ∈ K` is already writable from `K`, so a missing target equal to 1 contradicts saturation.

So `x` is in the list. The list has `6|K|` inverse forms per missing target plus two self-operand forms, so at most `(6|K| + 2)|T ∖ K|`
entries. Conversely each menu candidate is, by definition, one legal write from `K`, and the subsequent saturation checks whether it completes `T`. Combining this lemma with arbitrary
earlier helper branching preserves the completeness theorem of target-saturation. The restriction to one helper is only used at the last layer: with
more helpers remaining, the menu is not claimed to hold. ∎

## Remark on "equally short"

The theorem says that a successful continuation *already* has its helper in the menu, so no replacement is needed: the proof does not change
any write. Hence the cost is unchanged.

## Novelty and prior work

Novelty: **mixed**. It adapts the "last non-target intermediate" reasoning of the multiple-constant-multiplication search in Cantaloube
and coauthors (CP 2026, DOI 10.4230/LIPIcs.CP.2026.11) to a four-operation integer model. Search record (2026-12-06; web search, the CP 2026 proceedings page, Crossref): no other treatment of a finite inverse menu for the last helper of an arithmetic straight-line program was found; the search may be incomplete,
and the inversion argument is elementary.

## Verification

`tests/test_helper_search.py::test_terminal_menu_against_all_forward_final_helpers` tests, on 200 random instances with a fixed seed, that every forward
helper that completes `T` after saturation lies in `terminal_menu`, and that synthesis with and without terminal pruning agrees for helper budgets 0-2.
Two hand cases (`4` for target `16` from `{1,2}`, `4` for target `8`) are asserted. Finite evidence only.

## Scope and limitations

* Unrestricted retention; a fixed storage bound requires a separate scheduling argument.
* The menu is exact only for the last helper, not for earlier ones.
* No formalization is claimed.
