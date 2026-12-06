# An elementary eventually-periodic case of essential components

**Status: research proof draft; independent mathematical review pending.** The argument is
elementary and written in full below. It is supported by an exact finite check over all small
eventually periodic sets, which is evidence about the code, not part of the proof.
It does **not** address Erdős problem 1146 or any aperiodic set.

## Setting

Let `A ⊆ {1,2,3,…}` and write `A(n) = |A ∩ [1,n]|`. The Schnirelmann density is
`σ(A) = inf_{n ≥ 1} A(n)/n`, so `σ(A) ≤ A(n)/n` for every `n` and `σ(A) ≤ liminf A(n)/n`.
Put `A₀ = A ∪ {0}`. For a set `H ⊆ ℕ` containing `0`, the sumset `A₀ + H` is counted on
`[1,n]`. A set `H` is called an *essential component* (Khintchine; see Erdős) if `σ(A₀+H) > σ(A)`
for every `A` with `0 < σ(A) < 1`. (On [erdosproblems.com/1146](https://www.erdosproblems.com/1146) the component is called `A`, the tested set `B`, and the density is the Schnirelmann density `d_s`;
the page does not say how `0` is adjoined, and this entry uses the usual convention `A₀ = A ∪ {0}`. Ge and Lê, *Essential components in vector spaces over finite fields*, use a different density, the lower asymptotic density.)

`A` is *eventually periodic* if there are `N ≥ 0` and `q ≥ 1` with `n ∈ A ⇔ n+q ∈ A` for all
`n > N`.

## Results

**Theorem.** Let `A` be eventually periodic with `0 < σ(A) < 1`. Then
`σ(A₀ + {0,1}) > σ(A)`. Consequently, for every `H ⊇ {0,1}` we have `σ(A₀ + H) > σ(A)`.

In particular the set `{0} ∪ {2^a 3^b : a,b ≥ 0}` of Erdős problem 1146 contains `{0,1}`,
so it raises the Schnirelmann density of every eventually periodic `A` of intermediate density.
This is a necessary-condition check for that problem, not progress on it: the problem concerns
arbitrary `A`.

## Proof

Write `X = A₀ + {0,1} = A₀ ∪ (A₀ + 1)` and `σ = σ(A)`, `d = lim A(n)/n` (this limit exists,
and equals the mean of `A` over one period, since `A` is eventually periodic).

*Step 1: every prefix ratio strictly exceeds `σ`.* Fix `n ≥ 1`. If `A ⊇ [1,n]`, then
`X(n) = n`, so `X(n)/n = 1 > σ`. Otherwise let `m ≤ n` be the least element of `[1,n]` not in `A`.
Then `m-1 ∈ A₀` (it is `0` if `m=1`, otherwise an element of `A`), so `m ∈ A₀ + 1 ⊆ X`, whereas
`m ∉ A`. As `X ⊇ A`, we get `X(n) ≥ A(n) + 1`, hence `X(n)/n ≥ A(n)/n + 1/n > σ`.

*Step 2: the limiting density strictly exceeds `σ`.* Let `P ⊆ ℤ/q` be the set of residues of
elements of `A` beyond `N`, so `d = |P|/q`. Beyond `N+1`, `X` is the union of `A` and `A+1`, a
union of residue classes with residue set `P ∪ (P+1)`, so the density of `X` is
`d' = |P ∪ (P+1)|/q`.
Since `σ(A) ≤ liminf A(n)/n = d`, three cases cover all possibilities:

* If `P` is neither empty nor all of `ℤ/q`, then `P+1 ⊄ P` (otherwise `P` is closed under
  `+1` and equals `ℤ/q` or `∅`), so `|P ∪ (P+1)| > |P|` and `d' > d ≥ σ`.
* If `P = ℤ/q` then `d = 1`, `d' = 1 > σ` since `σ < 1`.
* If `P = ∅` then `A(n)/n → 0`, so `σ = 0`, contradicting `σ > 0`.

In every case `lim X(n)/n = d' > σ`.

*Step 3: the infimum.* By Step 2 there is `n₀` with `X(n)/n > (σ + d')/2` for `n ≥ n₀`. For
`n < n₀` Step 1 gives finitely many ratios, each `> σ`. So
`σ(X) = min(min_{n<n₀} X(n)/n, inf_{n≥n₀} X(n)/n) > σ`.

*Step 4: larger components.* If `H ⊇ {0,1}` then `A₀ + H ⊇ A₀ + {0,1}`, and `σ` is monotone under
inclusion, so `σ(A₀ + H) ≥ σ(A₀ + {0,1}) > σ(A)`. ∎

**Remark (why not arbitrary `A`).** Step 1 holds for every `A`. Step 3 needs the limit `d' > σ`
from Step 2, which uses periodicity. For arbitrary `A` a gain of `X(n) − A(n) ≥ 1` per prefix
only gives `X(n)/n ≥ A(n)/n + 1/n`, and `1/n → 0`, so no strict gap of the infimum follows.
No argument for arbitrary `A` is given here.

## Novelty and prior work

Novelty: **mixed**. The definitions and the theory of essential components are classical
(Khintchine; Erdős; Linnik's sparse examples; Ruzsa's size bounds; the fact that every
additive basis, and every set of positive Schnirelmann density, is an essential component —
see Erdős and additive bases, Ruzsa/Erdős surveys). The eventually periodic lemma above is an
elementary argument. Search record (2026-12-06; web search plus the Erdős Problems page
and OEIS-style literature pages; arXiv listing search by keywords "Schnirelmann density",
"essential component", "periodic"): no earlier treatment of `σ(A₀+{0,1}) > σ(A)` for eventually
periodic `A` was found; the search may be incomplete, and the argument is elementary enough that
it may be folklore. Erdős problem 1146 asks whether `{2^m 3^n : m, n ≥ 0}` (here with `0` adjoined) is an essential component;
the page (read 2026-12-06) poses the question without a stated solution and quotes Ruzsa (1999) that he has no plausible guess; the page's solved/open status flag could not be read from the saved page text. The reduction of the problem to a statement about
binary-digit changes mentioned in those pages is not used here.

## Verification

`checks/classical.py` computes, with exact `Fraction`s, `σ` for an eventually periodic set (the
infimum is attained among the first `N+q+1` prefix ratios or equals the limit, because along
each residue class beyond the preperiod the ratio is monotone in the number of periods). Tests
in `tests/test_classical.py`:

* the exact value agrees with a brute-force minimum over the first 119 prefix ratios and the
  limit, for every preperiod of length ≤ 3 and period of length ≤ 4 (both for `A` and for `X`);
* for every preperiod of length ≤ 3 and period of length ≤ 5 (finite evidence only) with
  `0 < σ(A) < 1`, `σ(X) > σ(A)` (more than 400 sets); and `σ(X) ≥ σ(A)` always;
* boundary cases: `A = ∅` (`σ = 0`, and `σ(X) = 0`), `A` = all positive integers (`σ = 1`), and a
  set missing `1` (`σ = 0` although its density may be 1) lie outside the hypothesis
  `0 < σ(A) < 1` and are handled as stated in the test.
* the older periodic-only function `expanded_lower_bound` is also still tested.

These finite checks do not replace the proof.

## Scope and limitations

* Only eventually periodic `A` is covered; no claim about arbitrary `A`, lacunary `A`, or the
  essentiality of `{0} ∪ {2^a 3^b}` is made.
* The statement concerns Schnirelmann density with the convention `A₀ = A ∪ {0}`.
* No formalization is claimed.
