# e-LOND on a reused panel: validity under adaptive queries with one-bit feedback

**Status: proof draft; independent review pending. Corrected 2026-12-07: the continuum worst case of plain e-LOND is now a theorem with kernel-checked certificates (section "Continuum worst case"). Lean formalization (finite probability
spaces, and arbitrary probability spaces with conditional-expectation hypotheses and sample-dependent activity rules) of Theorems 1, 2, D, Corollary 1, Result 4 and the general form of Result 3; see
`FORMALIZATION.md` for what is and is not covered.** Theorems 1 and 2 are
written proofs. The negative results (Results 3 and 4) are exact finite computations with
explicit analysts; they say nothing about any particular real-world analyst. The continuum
limit of Result 3 is treated in the section "Continuum worst case" below.

## Setting

A panel `S` is an i.i.d. sample. An analyst makes queries `t = 1, 2, ...` against it. Query `t`
is a candidate (a pair of procedures) chosen from what the analyst has seen; the only feedback
from the panel is one bit per query: commit (1) or no commit (0). Fix the analyst's internal
randomness and any side information independent of `S`, so the analyst is deterministic. Then
the candidate at query `t` is a function of the transcript `u in {0,1}^(t-1)` of earlier bits.

* **E-variable.** For each transcript `u` there is a nonnegative function `e_u(S)`. Node `u` is
  *null* if the candidate is not better than its baseline in the population; for a null node
  `E[e_u(S)] <= 1`. Nullness is a property of the population and of `u`, not of `S`.
* **Controller (e-LOND, Xu and Ramdas).** With a fixed `gamma_t >= 0`, `sum gamma_t <= 1`, and
  `R` the number of commits so far, the level is `a_t = min(1, alpha (R + 1) gamma_t)`. Query `t`
  commits iff `e_u(S) >= 1 / a_t` (and `a_t > 0`).
* **Error.** `V` is the number of commits at null nodes, `R_T` the number of commits at the end;
  `FDR = E[V / max(R_T, 1)]`.

The e-LOND theorem needs `E[e_t | F_(t-1)] <= 1`, where `F_(t-1)` contains the earlier bits. If
the panel is reused, the bits depend on `S` and this conditional statement fails. The results
below need only the unconditional `E[e_u(S)] <= 1` for each fixed node `u`.

## Results

1. **Theorem 1 (transcript-discounted levels, one panel).** Let `g` be a nonnegative function on
   `{0,1}^(<K)` (finite horizon) or on all finite bit strings with `sum_u g(u) <= 1`. Use level
   `a_u = min(1, alpha (r(u) + 1) g(u))` at node `u`, where `r(u)` is the number of ones in `u`.
   Then for every analyst and every valid family of e-variables, `FDR <= alpha sum_u g(u) <= alpha`,
   also at any stopping time of the transcript.
2. **Corollary 1 (one panel, plain levels, first commit).** If the analyst stops querying this
   panel at its first commit, the nodes reached are `0^d` only. With `g(0^d) = gamma_(d+1)` the
   levels are exactly e-LOND levels and `FDR <= alpha sum gamma <= alpha`, for any number of
   queries on that panel.
3. **Result 3 (plain reuse of one panel fails; finite verification).** For `alpha = 1/10`,
   `gamma_t = 1/(t(t+1))`, a panel of `2^8` equally likely outcomes and `K = 7` queries, the exact
   supremum of the FDR over all analysts and all valid e-variables is `3313/26880 > 1/10`. It is
   below `alpha` for `K <= 6`. An optimal analyst is given explicitly (115 nodes) and replayed on
   every outcome. Exact worst cases at `n = 8`: `K = 1..8` give
   `3/64, 1/16, 9/128, 19/256, 79/1024, 231/2560, 3313/26880, 4177/21504`.
4. **Result 4 (retiring each panel at its first commit is not enough once panels are refreshed;
   finite verification).** Let each panel be retired at its first commit and replaced by a fresh
   independent panel, with plain e-LOND levels and the global commit count `R`. For
   `alpha = 1/10`, `gamma_t = 1/(t(t+1))`, panels of `2^10` outcomes and `K = 12` queries in
   total, an explicit analyst has `FDR = 1.0405 alpha`; for `K = 24` it has `1.30 alpha`
   (`2^10` outcomes) and `1.51 alpha` (`2^14` outcomes). The mechanism is below.
5. **Theorem 2 (several panels, per-panel budgets).** Panels `S^1, S^2, ...` are independent. The
   analyst may move to the next panel at any time as a function of the transcript. At a query on
   panel `j` whose within-panel transcript is `u`, with `R` commits so far, use level
   `min(1, alpha (R + 1) G_j h(u))`, where `h >= 0` has `sum_u h(u) <= 1` over all finite bit
   strings and `G_j >= 0` is determined by the history before panel `j` with `sum_j G_j <= 1` on
   every path (for example `G_j = c_j` fixed with `sum c_j <= 1`). Then `FDR <= alpha`.
   Taking `G_j = 1/(j(j+1))` and `h(u) = gamma_(|u|+1) w(r(u)) / C(|u|, r(u))` with
   `w(r) = 1/((r+1)(r+2))` allows unboundedly many queries and panels with no commit cap. Taking
   `h(0^d) = gamma_(d+1)` and `h(u) = 0` otherwise gives the rule "retire at the first commit".
6. **Theorem D (epoch-budgeted count code; the instance of Theorem 2 recommended for use).**
   Panel epoch `j` has budget `G_j = 1/(j(j+1))`. At the query with 1-based index `s` on the
   current panel, `r` commits on this panel, and `R` online rejections in the whole run, use
   level `a = min(1, alpha (R+1) G_j gamma_s w(r) / C(s-1, r))` with `w(r) = 1/((r+1)(r+2))`.
   Then `FDR <= alpha` for every adaptive analyst, any number of queries and any number of
   panel refreshes. This is Theorem 2 with `h(u) = gamma_(|u|+1) w(r(u)) / C(|u|, r(u))`. If
   the feedback has `B` symbols instead of two, replace `C(s-1, r)` by `C(s-1, r) (B-1)^r`
   (the tree then has `C(s-1, r)(B-1)^r` transcripts with `r` non-zero symbols).
   The FDR in Theorems 1, 2 and D is over *online rejections*. If a downstream rule commits
   only a subset of the online rejections, the guarantee is about the rejections, and it does
   not transfer to the ratio over commits unless commit equals rejection.
7. **Exact tree weights.** For the weight `w(r) / C(d, r)` the sum over all transcripts of length
   `d` is `sum_(r<=d) w(r) = 1 - 1/(d+2)`, so the total over depths is at most `sum_t gamma_t`.
   The weight "unit" (plain levels) has tree sum growing like `2^(t-1) gamma_t`.

## Proofs

**Theorem D, check of the proof.** The sum condition of Theorem 2 holds: over the transcripts of
length `d` the weight `w(r)/C(d, r)` sums to `sum_(r<=d) w(r) = 1 - 1/(d+2) <= 1`, so
`sum_u h(u) <= sum_d gamma_(d+1) <= 1`, and `sum_j G_j = 1`. For the `B`-symbol version the number
of transcripts of length `d` with `r` non-zero symbols is `C(d, r)(B-1)^r`, and the same sums
apply. The requirement that each node's e-variable be the final (terminal) e-process value at
that node, not a running maximum, is part of the setting: only a terminal e-process value has
mean at most 1 under the null.

**Theorem 1.** Condition on the analyst's randomness; the analyst is then deterministic. Let `u_t`
be the realised transcript before query `t`, `C_t` the event that query `t` commits at a null
node, `R_T` the final number of commits. Then `V / max(R_T, 1) = sum_t 1{C_t} / max(R_T, 1)`.
On `C_t` at least `r(u_t) + 1` commits have occurred, so `R_T >= r(u_t) + 1`. For `a > 0`,
`1{e >= 1/a} <= a e`, and `a_u <= alpha (r+1) g(u)`, hence
`1{C_t} <= alpha (r(u_t)+1) g(u_t) e_(u_t)(S) 1{u_t null}`. Dividing by `R_T`:
`1{C_t} / R_T <= alpha g(u_t) e_(u_t)(S) 1{u_t null}`. The realised nodes `u_1, u_2, ...` are
distinct and all terms are nonnegative, so
`V / max(R_T,1) <= alpha sum_(all u) g(u) e_u(S) 1{u null}`. The right side is a fixed function
of `S`; its expectation is at most `alpha sum_u g(u)` because `E[e_u] <= 1` at each null node.
Averaging over the analyst's randomness keeps the bound. At a stopping time the realised path
is shorter and the same bound holds. QED.

The factor `r(u)+1` in the level cancels the `R_T` in the denominator exactly as in the e-LOND
proof; what changes is that the Markov step is applied to a fixed node, and the sum over nodes
replaces a martingale argument. The cost of reuse is `sum_u g(u)` over the *tree*, not over the
path.

**Corollary 1.** Under the stopping rule only `u = 0^d` is reached, so `g` may be set to zero
elsewhere and Theorem 1 applies with `sum_u g = sum gamma`. QED.

**Theorem 2.** Fix the analyst's randomness `omega`. Let `H_j = (omega, S^1, ..., S^(j-1))`. Whether
panel `j` is ever used, the value `G_j`, the starting global commit count `R_j`, and every
candidate and baseline used on panel `j` are functions of `H_j` and the within-panel transcript.
Hence `S^j` is independent of them. For a commit at a null node `u` on panel `j` the number of
commits so far is `R_j + r(u)`, so as in Theorem 1
`1{C} / R_T <= alpha G_j h(u) e_(j,u)(S^j) 1{null}`, where `e_(j,u)` is a function of `S^j` given
`H_j`. Summing over the queries made and then over all `u`,
`V / max(R_T,1) <= alpha sum_j 1{panel j used} G_j sum_u h(u) e_(j,u)(S^j) 1{null}`. Conditioning
on `H_j` and using `E[e_(j,u)(S^j) | H_j] <= 1` at null nodes gives at most
`alpha 1{panel j used} G_j sum_u h(u) <= alpha 1{panel j used} G_j`. Take expectations and sum
over `j`: `FDR <= alpha E[sum_j G_j 1{panel j used}] <= alpha`. QED.

**Remark (other level rules).** The proofs use only that the level has the form
`alpha (R+1) phi`, with `phi` a function of the transcript, and that `sum` of `phi` over the whole
transcript tree is at most 1. Spending rules in which `phi` depends on the history (e-GAI style)
fit if the dependence is on the transcript; the tree sum, not the path sum, must be controlled.

**Result 3, model.** The panel has `N = 2^n` equally likely outcomes. A valid e-variable at a
null node commits on `A = {e >= 1/a}`; Markov gives `|A| / N <= a`, so `|A| <= floor(a N)`.
Conversely `e = N/|A|` on `A` (zero elsewhere) is valid with mean 1 and commits exactly on `A`.
The controller sees an e-variable only through its commit set, so the worst case over valid
e-variables equals the worst case over commit sets with this cap (any set at a non-null node).
Outcomes in one cell of the transcript partition are exchangeable, so the state is
`(t, R, V, cell size)`; `solved/elond_reuse.py` solves this dynamic program with integers and
`Fraction`. It was cross-checked against an exhaustive search over all analysts for `N = 4`,
`K = 2` (two levels), and the optimal analyst for `n = 8, K = 7` was extracted and replayed on
all 256 outcomes with a separate e-LOND simulation (value `3313/26880`; every null node
satisfies `|A| <= a N`).

**Result 4, mechanism.** Panel `j` is first queried at time `j`, after `j - 1` commits. The first
candidate is genuinely better and commits on all but `m_j` outcomes. If it does not commit, the
analyst knows the outcome lies in `m_j` left-over points. At each later time `t` it proposes a
null candidate committing on a block `B_(j,t)` of the left-over points of size
`floor(alpha j gamma_t N)` (the level at `R = j-1`), and stops after a null commit (then
`R = j`, `V = 1`). The blocks are disjoint, so `m_j` is their total. The mass cap is relative to
the whole panel, not to the cell, and the left-over cell is small. Then
`FDR = sum_j rho_j (m_j / N) / j` with `rho_j = prod_(i<j) (1 - m_i / N)`. This closed form
equals an enumeration over every outcome of every panel, with levels taken from the simulated
controller, for small `n, K` (for example `23/128` at `n = 3, K = 4, alpha = 3/4`; test
`test_closed_form_matches_enumeration_of_all_outcomes`). With the per-panel budget of Theorem 2
(`G_j = 1/(j(j+1))`, `h(0^d) = gamma_(d+1)`) the same analyst has `FDR = 0.41 alpha` at
`n = 14, K = 24`.

## Precisions added 2026-12-07 (found while formalizing in Lean)

* Theorem 2 (and Theorem D) need the panel laws to be probability measures (total mass 1); the
  bound `E[sum_j G_j] <= 1` uses it. Theorem 1 needs only `p >= 0` and the null mean bound.
* Result 4: the block size `|B_(j,t)|` is `min(floor(alpha j gamma_t N), N - sum of earlier blocks)`
  (blocks must fit in the left-over cell; `solved/elond_reuse.py` caps them this way). The closed
  form `FDR = sum_j rho_j (m_j / N) / j` holds for any block sizes with `|B| <= floor(level N)`
  and total at most `N`, and is proved in Lean for all `N, K`.
* Theorem 2 is proved in Lean with level factor any `phi <= G h`, so any smaller level also works.
* The `B`-symbol statement of Theorem D holds as stated and is proved in Lean (`formal/Formal/Stats/ELONDReuse/BSymbol.lean`): a symbol `0` is no commit, every non-zero symbol is a commit, `r` is the number of non-zero symbols, the analyst may choose the non-zero symbol as a function of the current sample, and `B >= 2`.

## Verification

* `solved/elond_reuse.py` (exact `int` and `Fraction`): `worst_case_fdr`, `extract_attack`,
  `replay_attack`, `tree_weight_sum`, `universal_weight`, `capped_weight`,
  `fresh_panel_attack_fdr`, `fresh_panel_bruteforce_fdr`.
* `tests/test_elond_reuse.py` (about 3 s): `K = 1` is a single Markov bound; the dynamic program
  equals an exhaustive search over all analysts on tiny panels; the `3313/26880` attack replays
  exactly; monotone in `K`; the one-panel first-commit rule stays below `alpha sum gamma`
  (Corollary 1) for several `(n, K, alpha)`; Theorem 1 bounds for the discount weights hold
  and plain levels violate the same bound (`671/1280 > 3/7` at `alpha = 1/2, n = 6, K = 6`);
  tree-weight identities; closed form versus full enumeration for the fresh-panel analyst;
  the per-panel budget restores `FDR <= alpha`; alpha boundaries, `bool` and `float` rejection,
  bad sizes, impossible weights.
* `checks/elond_reuse.py` with `checks/expected/elond-reuse.json`: the numbers quoted above
  (about 6 s). Registration in `scripts/check_certificates.py` is a separate shared-file edit.
* Finite computation only. Resolution matters: the worst case is for the stated `N`, and no monotonicity in `n` is
  proved. No claim is made about the
  continuum limit (see the section "Continuum worst case" for that), about real e-values (for example betting e-values), or about whether any
  analyst, human or automated, attains these values.

## Continuum worst case of plain e-LOND on a reused panel (corrected 2026-12-07)

This section replaces the float64 table of 2026-12-06, which rested on an unrecorded workspace.
Every number below is an exact rational produced by `solved/elond_continuum.py`
(`checks/elond_continuum.py`, `checks/expected/elond-continuum.json`), and the decisive cases are
kernel-checked in Lean (`formal/Formal/Stats/ELONDReuse/Continuum*.lean`).

**(a) The continuum problem.** Fix `alpha in (0, 1)`, `gamma_t >= 0` and a horizon `K`. An atomless
probability space `(Omega, mu)`; a deterministic adaptive analyst (as in Setting: the candidate at
query `t` depends on the transcript `u` of earlier bits); measurable e-variables `e_u >= 0` with
`E[e_u] <= 1` at null nodes and arbitrary at the others; plain e-LOND levels
`a(t, r) = min(1, alpha (r + 1) gamma_(t+1))` for the query made after `t` earlier queries and `r`
commits; `W_K = sup FDR`, the supremum of `E[V / max(R_K, 1)]` over all analysts and e-variables.
By Theorem 1's reduction the analyst's own randomness only averages.

**Mass-flow form.** A cell of mass `x` at the node `(t, r, v)` (`v` null commits) commits a part `c`
that continues at `(t+1, r+1, v+1)` (null node, `0 <= c <= min(x, a(t, r))`) or at `(t+1, r+1, v)`
(any node, `0 <= c <= x`); the rest continues at `(t+1, r, v)`; at depth `K` the cell pays
`x v / max(r, 1)`. Let `Wc_K` be the supremum of the payoff of the root cell of mass 1 (Lean:
`Continuum.Ach`, `Continuum.contValue`).

**Theorem C1 (reduction).** (i) On every probability space, `FDR <= Wc_K` for every analyst (Lean:
`Continuum.fdr_le_contValue`, formalized for arbitrary probability spaces with measurable
`e_u >= 0`, `int e_u <= 1` at null nodes). (ii) On an atomless space `W_K = Wc_K`.
*Proof.* (i) Induction on the number of queries left, over measurable cells `S`: the commit set of the
node inside `S` is `S cap {e_u >= 1/a}`, measurable; at a null node Markov gives
`mu{e_u >= 1/a} <= a`, so the committed mass is at most `a`, the committed part and the rest go
to the two subtrees, and the total payoff is the sum. (The Lean proof is the measure-theoretic
version of `worst_case_le`.) (ii) `Wc_K` is a supremum of payoffs of explicit mass trees; on an
atomless space every tree of masses is realized by measurable sets (Sierpinski's theorem: a set of
mass `x` contains a measurable subset of every mass in `[0, x]`; built top-down along the tree), with
`e = 1_A / mu(A)` on a null commit set `A` (mean 1) and `e = 1/a` on a non-null commit set. Both parts
are formalized in Lean. Atomless is taken in the measure-theoretic sense (`Continuum.Atomless`: every
measurable set of positive measure has a measurable subset of strictly intermediate measure; Mathlib's
`NoAtoms` only excludes point masses and is not enough). Sierpinski's theorem is proved in Lean
(`Continuum.exists_subset_real`, then `Continuum.exists_partition`: an atomless probability space splits
into `N` measurable sets of mass `1/N`), explicit analysts on such a partition attain the grid values
(`Continuum.gg_attained`, `exists_analyst_of_partition`), and `ContinuumCert.fdr_sup_eq_contValue`
states: on an atomless probability space every analyst has FDR at most `contValue`, and for every
`eps > 0` some analyst has FDR at least `contValue - eps`. So `W_K = Wc_K` as a supremum (attainment is
not claimed).

**Theorem C2 (sandwich, rate and refinement).** For every `N`, with `N` atoms of mass `1/N`, let `floor_N` be the exact
worst case for `N` equally likely outcomes (null caps `floor(a N)`), i.e. the Result 3 dynamic
program, and `ceil_N` the same dynamic program with null caps `ceil(a N)`. Then
`floor_N <= Wc_K <= ceil_N`.
*Proof.* Lower bound: a grid strategy with caps `floor(a N)/N <= a` is a feasible mass tree (Lean:
`Continuum.pol_lower`, for an explicit policy tree). Upper bound by shifted rounding: take any
mass tree with value `y` and caps `a`; lay the leaves out in depth-first order so that every cell
is an interval `[s, s + x)` of `[0, 1)`, and for a shift `theta` round every interval endpoint `z`
to the lattice point `floor(z N + theta)`. The rounded cells are unions of atoms, the commit
sizes `k = floor(zN + wN + theta) - floor(zN + theta) < wN + 1` are integers at most `ceil(a N)` for a
commit of mass `w <= a`, rounded cells nest exactly (the rounded size of a cell is the sum of the
rounded sizes of its two parts), so the rounded tree is a feasible grid strategy for `ceil_N` and its
value is at most `ceil_N`. Averaging over the shifts `theta = j/M`, `j < M`, Hermite's identity
`sum_j floor(x + j/M) = floor(M x)` gives that the total rounded size of an interval of mass `w` is
at least `M w N - 1`; each of the at most `2^K` leaves loses at most one atom per `M` shifts, so
`M L N y <= M L N ceil_N + L 2^K` and `y <= ceil_N + 2^K / (M N)` for every `M`, hence `y <= ceil_N`
(Lean: `Continuum.round_step`, `Continuum.ceil_bound`; no linear programming and no total
unimodularity is used, although the same statement also follows from the integrality of tree flows).
QED.

**Consequences, proved or tested.** Refinement: `floor_N <= floor_(kN)` (a grid strategy is a
grid strategy on `kN` atoms, since `floor(a k N) >= k floor(a N)`) and `ceil_(kN) <= ceil_N` (a
grid strategy for `kN` is a mass tree with caps at most `ceil(a N)/N`, and the rounding bound applies);
both are proved in Lean (`Continuum.floor_mono`, `Continuum.ceil_anti`, via `GG_ach` and
`ceil_bound`) and also tested exactly in `tests/test_elond_continuum.py`. Horizon: `Wc_K` is nondecreasing in `K` (an analyst may waste the last query; Lean:
`Continuum.contValue_mono`). Only `alpha N` enters the caps while no level is truncated at 1: the grid
values for `(alpha, N)` and `(2 alpha, N / 2)` give the same atom counts (tested), which is why
the table for `alpha = 0.05` at `N` resembles that for `alpha = 0.1` at `N / 2`.
**Convergence (Lean: `Continuum.floor_conv`).** For every `N`, `floor_N <= Wc_K <= floor_N + (2^K - 1)/N`
for the floor-cap grid value, with all levels nonnegative. *Proof.* The lower side is `GG_ach`
(every grid strategy is a mass tree). For the upper side take a mass tree of value `y` for the levels
`a` and lower every level by `delta = 1/N` (`ach_levels`): at a node whose commit `c` exceeds the new
cap, shrink `c` to the cap (the committed subtree loses at most `delta` of mass, `ach_restrict`, a loss
of at most the mass removed because a unit of mass pays at most 1) and give the removed mass to the
non-committing child as idle mass (`ach_extend`, never decreases the payoff); the loss per node is at
most `delta`, and induction on the queries left gives a total loss of at most `(2^m - 1) delta`. The
levels `floor(a N)/N` are at least `a - 1/N`, so the lowered tree is a mass tree whose caps are
multiples of `1/N`, and `ceil_bound` bounds its value by the floor-cap grid value. Hence
`floor_N -> Wc_K` at rate `O(2^K / N)`; the bound `2^K` is crude (numerically the gaps are far smaller).
The corresponding statement for `ceil_N` (`ceil_N <= Wc_K + (2^K - 1)/N`) follows from the same lemma
with the roles of the two level functions exchanged; it is not formalized. Observed gaps
(`ceil_N - floor_N`, arah, `K = 6`): `1.125 / 1.411` at `N = 1024`, `1.224 / 1.295` at `N = 4096`.

**Certified numbers.** Worst-case FDR over `alpha`, `lower / upper` (the floor and ceil grid values
for `N = 1024`, exact fractions in `checks/expected/elond-continuum.json`; the irrational
`gamma_t = 0.382793 / t^1.5` is bracketed by rationals `gamma_lo <= gamma <= gamma_hi`
differing by less than `1e-13`, `gamma_lo` for the floor bound and `gamma_hi` for the ceil bound, which
moves both bounds in the safe direction). Because `lower <= Wc_K <= upper` by Theorem C2, every
interval below contains the continuum value.

| K | arah: `alpha = 1/20`, `gamma_t = 0.382793 / t^1.5` | `alpha = 1/10`, `gamma_t = 1/(t(t+1))` | `alpha = 1/20`, `gamma_t = 1/(t(t+1))` |
|---|---|---|---|
| 1 | 0.371 / 0.391 | 0.498 / 0.508 | 0.488 / 0.508 |
| 2 | 0.488 / 0.527 | 0.664 / 0.684 | 0.645 / 0.684 |
| 3 | 0.547 / 0.606 | 0.742 / 0.772 | 0.723 / 0.781 |
| 4 | 0.599 / 0.680 | 0.791 / 0.830 | 0.762 / 0.840 |
| 5 | 0.732 / 0.897 | 0.886 / 0.946 | 0.850 / 0.979 |
| 6 | 1.125 / 1.411 | 1.128 / 1.269 | 1.082 / 1.363 |
| 7 | 1.828 / 2.329 | 1.655 / 1.902 | 1.494 / 1.982 |
| 8 | 2.882 / 3.754 | 2.526 / 2.962 | 2.217 / 3.079 |
| 9 | 4.604 / 6.152 | 3.928 / 4.424 | 3.528 / 5.092 |
| 10 | 7.361 / 8.861 | 4.991 / 5.419 | 5.570 / 7.950 |

(Entries are `W_K / alpha`; the first two columns are the settings of the 2026-12-06 table. At
`N = 4096` the arah column reads `0.815 / 0.857` for `K = 5` and `1.224 / 1.295` for `K = 6`
(`167/4096 <= W_5 <= 5263/122880`, `3007/49152 <= W_6 <= 663/10240`), agreeing with the earlier float64
values.)

**Which entries are kernel-checked.** In Lean: for each of the three settings the upper bound at `K = 5`
(`ceil_1024`) and the lower bound at `K = 6` (`floor_1024`), and by `contValue_mono` every `K <= 5`
is below `alpha` and every `K >= 6` above `alpha`. All other table entries (`K = 1..4`, `K = 7..10` and
the numbers themselves for `K != 5, 6`) are Python-certified only, and are implied as bounds by
monotonicity in `K`, not needed for the threshold.

**Theorem C3 (threshold `K* = 5`).** (a) With `alpha = 1/20` and `gamma_t = 0.382793 / t^1.5`:
`Wc_K <= 459/10240 < alpha` for `K <= 5` and `Wc_K >= 9/160 > alpha` for `K >= 6`. (b) With
`alpha = 1/10` and `gamma_t = 1/(t(t+1))`: `Wc_K <= 581/6144 < alpha` for `K <= 5` and
`Wc_K >= 2311/20480 > alpha` for `K >= 6`. (c) The same threshold holds for `alpha = 1/20` and
`gamma_t = 1/(t(t+1))`: `Wc_K <= 3007/61440 < alpha` for `K <= 5`, `Wc_K >= 277/5120 > alpha` for
`K >= 6` (Lean: `harm5_threshold`). So plain e-LOND on a
reused atomless panel keeps `FDR < alpha` for every analyst when `K <= 5`, and for `K >= 6` some analyst
(explicit grid policy, replayed) exceeds `alpha`; Lean: on every atomless probability space some analyst
with valid e-variables has FDR `>= 9/160 > 1/20` (arah, `K = 6`), `>= 2311/20480 > 1/10`,
`>= 277/5120 > 1/20` (`arah_exceeds_K6_atomless`, `harm_exceeds_K6_atomless`,
`harm5_exceeds_K6_atomless`; for `K >= 6` queries use the same analyst, which stops querying, or
`fdr_sup_eq_contValue` with `contValue_mono`).
*Proof.* Theorem C2 with the exact bounds `ceil_1024` (`K = 5`) and `floor_1024` (`K = 6`) of the
table, and monotonicity in `K`. Lean: `Continuum.ContinuumCert.arah_threshold`, `harm_threshold`
(`arah_upper_K5`, `arah_lower_K6`, `harm_upper_K5`, `harm_lower_K6`, with
`arah_fdr_le`, `harm_fdr_le` for the FDR of every analyst on every probability space with `K <= 5`);
the packed value tables and the policy trees are untrusted witnesses checked by `decide +kernel`;
`arah_cert_rejects_lowered_top` shows that a lowered top value is rejected. The bounds on the
caps use `gamma_t = 0.382793 / (t sqrt t)` exactly (squared comparisons of integers), not float64.

**(d) Structure of the optimum.** No closed form and no structure theorem were found, and none is
claimed (a proof that the optimum is "non-null commits first, then null commits at the cap" was
attempted only numerically and is false as stated: in the extracted policy some null nodes commit
fewer atoms than the cap because the cell is smaller than the cap, or commit a few atoms less than the
cap with a cell larger than the cap). In the extracted
optimal grid strategy the attack is: the first queries are *non-null* candidates that commit on small
disjoint cells (tens of atoms at `N = 1024`, larger than the null cap at that node), which raises `R`
and hence the later levels `alpha (R + 1) gamma_t` of a small left-over cell; inside such a cell the
later queries are *null* candidates that commit on exactly the cap (`k = cap` at almost every node),
so that every unit of mass carries a false commit `V / R` close to its share. The values depend on
`alpha` and `N` only through `alpha N` (scaling test above). These are observations (from the arah setting, `K = 5`, `N = 1024`) from `extract_policy` (replayed exactly by `replay_policy`), not theorems.

## Further results reported in the research notes (not proved here)

* *A.* Among allocations `g(t, r)` that are symmetric over transcripts with the same commit count
  (`g = Gamma(t, r) / C(t-1, r)`), the count-symmetric form loses nothing in a Pareto sense.
* *B.* A minimax choice over classes with a commit cap has level `alpha (r+1) gamma_t / Z`,
  `Z = sum gamma_t C(t-1, r)`, with excess `ln Z` nats.
* *C.* A Bayes-optimal allocation follows from the KKT conditions; the weights `w(r)` above are
  within 9% of it in simulation.

These are listed so a reviewer knows they exist. No proof of A to C is part of this entry and
nothing here depends on them.

## Power cost

At a node the required log e-value rises from `ln(1/(alpha (R+1) gamma_t))` by
`ln(1/g(u)) - ln(1/gamma_t)` nats. For the universal weight with a single panel (`G = 1`) the
all-no path costs `ln 2 = 0.69` nats at every depth; a path with `r` commits among `d` earlier
queries costs `ln C(d, r) + ln((r+1)(r+2))`, for example `4.93` nats at `d = 23, r = 1`. A
per-panel budget `G_j = 1/P` for `P` planned panels costs a further `ln P`. This is arithmetic on
the thresholds, not a power simulation.

## Novelty and prior work

Novelty: **mixed**.

* *Known:* e-LOND and its proof under arbitrary dependence (Xu and Ramdas, arXiv 2311.06412);
  the idea that reuse of a holdout can be paid for by the description length of the transcript
  (Dwork, Feldman, Hardt, Pitassi, Reingold, Roth, arXiv 1506.02629 and 1411.2664) and that
  max-information bounds correct p-values of adaptively chosen hypotheses (Rogers, Roth, Smith,
  Thakkar, arXiv 1604.03924). The same count-code weights `1/((p+1)(p+2))` over promotion
  histories, with a union bound, appear in REUSE (arXiv 2609.33180) for family-wise error;
  so the count code is known in that form (read from the research notes; this entry's search did
  not read the paper's proofs). Theorem 1 is a short argument combining the e-LOND proof with a
  union over transcripts and is of the same type; no depth is claimed for it.
* *No earlier treatment found; the search may be incomplete:* the e-LOND / FDR version (Theorems 1,
  2 and D) with per-panel epoch budgets, and
  Results 3 and 4 with exact values. Result 4 corrects a tempting claim, that retiring a panel
  at its first commit makes plain e-LOND valid for any number of queries across refreshed
  panels; that holds only for a single panel (Corollary 1).

Dated search record (2026-12-06; web search and arXiv listings; abstracts and search summaries,
not full texts, except as noted):

* "e-values adaptive data analysis reused holdout online FDR e-LOND": hits are Xu and Ramdas
  (arXiv 2311.06412), the e-GAI paper (arXiv 2506.01452), the online e-BH paper (arXiv 2407.20683)
  and a 2026 preprint on online e-closure (arXiv 2603.24792); none treats a reused panel or an
  adaptive analyst with feedback. Xu and Ramdas note that adaptive data analysis is a different
  setting from online multiple testing.
* "Thresholdout e-values max-information anytime-valid holdout": only the original Thresholdout
  and Ladder literature (arXiv 1506.02629, 1502.04585) and later work on it (arXiv 1706.02733,
  1905.12580); no e-value version.
* "e-values adaptive data analysis max-information description length": the max-information
  papers (arXiv 1604.03924, 1411.2664), maximal leakage (arXiv 1903.01777), and e-value
  post-selection confidence intervals (arXiv 2203.12572); none gives a max-information or
  description-length bound for e-values or e-LOND.
* "REUSE reusing benchmarks FWER": found arXiv 2609.33180 ("Which Self-Improvements Should We Trust? Reliable Self-Improvement When Agents Reuse Their Benchmarks"); abstract-level only.
* Continuum update, searches of 2026-12-07 (web search, result titles and abstracts only):
  "worst-case FDR online multiple testing adaptive reuse holdout e-LOND adaptive analyst",
  "Xu Ramdas Online multiple testing with e-values e-LOND arbitrary dependence" and
  "adaptive data analysis lower bound reuse holdout e-values false discovery rate dynamic
  programming worst case". They returned the sources already listed: Xu and Ramdas, "Online
  multiple testing with e-values" (arXiv 2311.06412, AISTATS 2024, PMLR 238); Dwork, Feldman,
  Hardt, Pitassi, Reingold, Roth, "Generalization in Adaptive Data Analysis and Holdout Reuse"
  (arXiv 1506.02629); the online e-BH paper, Fischer, Xu, Ramdas, "An online generalization of the
  (e-)Benjamini-Hochberg procedure" (arXiv 2407.20683). Nothing found on an exact or
  dynamic-programming worst case of e-LOND (or any online FDR procedure) under adaptive reuse of one
  panel, nor on a continuum limit of such a program; that search is limited to the three queries
  and to abstracts. Tools used and not new: Sierpinski's theorem on the range of an atomless measure
  (W. Sierpinski, "Sur les fonctions d'ensemble additives et continues", Fundamenta Mathematicae 3,
  1922, cited from memory, not re-read) and Hermite's identity for floor sums (in Mathlib as
  `Int.sum_floor_add_div`). The shifted-rounding argument is standard for flow-type problems with
  integral data; no claim of novelty is made for it.
* Not done: Google Scholar citation crawl, full reading of the 2026 preprint, GitHub code
  search. "No earlier treatment found" is therefore weak evidence.

## Scope and limitations

* The setting is one-bit feedback to an analyst whose candidates may depend on earlier bits but
  not on `S` otherwise. Feedback with more than two symbols needs the code to count symbols; the
  tree sum over `B^(t-1)` transcripts replaces the one over `2^(t-1)`.
* Nodes must be valid fixed e-variables: the candidate and baseline at a node may depend on the
  transcript and on data independent of the panel, not on the panel itself.
* The theorems give upper bounds that need not be tight; the discounts are not claimed optimal.
* Results 3 and 4 are exact for the stated finite panels only; the continuum statements are
  Theorems C1 to C3 above (C1(ii), the convergence of the floor grid bounds and refinement monotonicity are formalized; the
  ceil-side convergence rate, the table entries other than K = 5, 6 and the structure (d) are not).

AI assistance: the argument, code, tests and this write-up were produced with Anthropic Claude.
The literature status was checked on 2026-12-06 and is subject to the limits of that search.
