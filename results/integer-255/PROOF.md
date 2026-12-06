# Exact computation costs for the integer 255

**Status: finite verification.** Every claim below concerns the single integer 255 and is
certified by an exact exhaustive search over integers. Nothing here is a statement about
all n, and no formalization is claimed.

## Setting

A *program* starts with the single retained value 1. A *write* appends one new integer
to the retained list. It is the sum or product of two retained values (the same value may be
used twice) or, in the signed model only, the difference `a - b` of two retained values.
All retained values are reusable. Values are arbitrary integers: there is no magnitude cap,
no ordering requirement, and zero and negative values are allowed (they are reachable only
through subtraction). The cost of a program is its number of writes.

* `c₊ₓ(n)` is the least cost of a program using only `+` and `×` that contains `n`.
* `c±ₓ(n)` is the least cost when `-` is also allowed.

`c₊ₓ(n)` is the length of a shortest addition–multiplication chain of Bahig (2008).
`c±ₓ(n)` is the cost function of straight-line programs over `{+,-,×}` starting from 1 that
underlies the Shub–Smale τ-function (the version with seed set `{1}`); see the prior work
section.

## Results

1. `c₊ₓ(255) = 6`. (Finite verification; the value also appears in OEIS A230697.)
2. `c±ₓ(255) = 5`. (Finite verification; the value also appears in OEIS A173419.)

Consequently, for this one integer, allowing subtraction saves exactly one write.

## Proofs and certificates

**Upper bounds (explicit witnesses).**
Signed: `1 → 2=1+1 → 4=2·2 → 16=4·4 → 256=16·16 → 255=256-1`, five writes.
Unsigned: `1 → 2=1+1 → 3=1+2 → 5=2+3 → 15=3·5 → 17=2+15 → 255=15·17`, six writes.
`checks.classical.replay` re-executes both, checking that each operand is retained and each
value is correct.

**Lower bound for the signed model, by hand.** Let `M_k` be the largest absolute value
retained after `k` writes. Every write has absolute value at most `max(2M, M²)` where `M` is the current
maximum, so `M_0=1, M_1≤2, M_2≤4, M_3≤16`. A fourth write that is a sum or difference has
absolute value at most 32 < 255. A fourth write that is a product `ab` with `|a|,|b|≤16` would
need `|ab|=255=3·5·17`; the unordered factor pairs of 255 are `(1,255),(3,85),(5,51),(15,17)`
and each has a factor larger than 16. Hence no program with at most four writes computes 255
(0 to 3 writes are covered by the same bound), and `c±ₓ(255) ≥ 5`. Since `c₊ₓ ≥ c±ₓ`, this also
gives `c₊ₓ(255) ≥ 5`.

**Lower bound for the unsigned model (exhaustive search).** The step from 5 to 6 is not
proved by hand. `checks.classical.exhaustive_reach(255, w)` explores every program of at most
`w` writes: from a retained set `V` and `k` writes left it tries every value of `V∪{v}` for
each `v` that is a sum or product of two members of `V` (not already in `V`), with no pruning
other than remembering failed `(V, k)` states. It is correct to forget the order of writes
and to skip a write that repeats a retained value, because the set of reachable retained sets
does not depend on order and a repeated write only adds cost. The stored certificate
`checks/expected/classical.json` (key `integer_255`) records for each model the minimum, the
witness, and the number of states expanded for every budget below the minimum: the search
finds no program computing 255 with budgets 0..5 (`+,×`) or 0..4 (`+,-,×`) and does find one at
the minimum budget. `python -m scripts.check_certificates` regenerates and compares it exactly.

**Independent oracles.** `tests/test_classical.py` (class `Integer255Tests`) checks:

* a different algorithm (breadth-first over all reachable value *sets*, one write per level,
  no failure memo) gives the same costs for 255 and for every integer in `[-8, 70)` within
  budget 5 (`+,×`) and 4 (`+,-,×`);
* the exhaustive search and the breadth-first tables agree with the published OEIS values
  A230697 (`+,×`, Altman/Bahig chains) and A173419 (`+,-,×`) for every `n ≤ 120`, which are
  transcribed into the test;
* the older iterative-deepening search `shortest_chain` agrees with the exhaustive search for
  `n ≤ 60`, and with the classical addition-chain lengths of OEIS A003313 for `n ≤ 100`;
* boundary behaviour (budget 0, the targets `0`, `-1`, `1`, negative targets, non-integer or
  negative budgets raise `ValueError`).

## Novelty and prior work

The values `c₊ₓ(255)=6` and `c±ₓ(255)=5` are not new: they are entries of the published OEIS
tables A230697 (shortest addition–multiplication chain, Bahig 2008) and A173419 (shortest
`+,-,×` computation from 1, the function studied by Shub–Smale, de Melo–Svaiter, Moreira and
Koiran), and 255 is a standard example for subtraction helping because `255 = 2^8 - 1`.
Novelty: **known**. What this entry adds is only a re-runnable exact certificate with an
independent oracle. Related literature, checked by title and DOI on 2026-12-06:

* Shub and Smale, *On the intractability of Hilbert's Nullstellensatz and an algebraic version
  of "NP≠P?"*, Duke Math. J. 81 (1995) 47-54, introduce the τ-function and the τ-conjecture.
* de Melo and Svaiter, *The cost of computing integers*, Proc. AMS 124 (1996) 1377-1378, count
  programs to bound τ from below for most n (primary text not re-read; the content is as summarized by OEIS A173419 and search summaries).
* Moreira, *On asymptotic estimates for arithmetic cost functions*, Proc. AMS 125 (1997)
  347-353, sharpens these estimates (as summarized in OEIS A173419; the full text was not
  re-read for this entry).
* Koiran, *Valiant's model and the cost of computing integers*, computational complexity 13 (2004/05) 131-146 (DOI 10.1007/s00037-004-0186-2), studies τ in Valiant's model (not re-read).
* Bahig, *On a generalization of addition chains: Addition-multiplication chains*, Discrete
  Math. 308 (2008) 611-616, introduces the unsigned model.

## Scope and limitations

* Only 255 is covered; no pattern in `2^k - 1` is asserted. The relevant general facts
  (Mersenne-type numbers) are in the [subtraction-gap](../subtraction-gap/PROOF.md) entry.
* The `+,-,×` model has no division. Models with division, or with extra seeds (for example the seed set {1, 2}), can give smaller costs and are not covered.
* The search is exhaustive only at the stated budgets; it proves a lower bound by exhaustion
  of a finite tree, not by a general theorem.
