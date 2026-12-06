# Singleton, binary Plotkin, Hamming and Gilbert-Varshamov bounds for block codes

## Setting

- Alphabet `A` with `q = |A|` symbols (Lean: `Fin q` for Results 3 and 4, an arbitrary finite
  type for Result 1, `Bool` for Result 2). A code is a finite set `C` of words in `A^n`.
- `dist(u, v) = #{i : u_i != v_i}` is the Hamming distance; `C` has minimum distance `>= d` if
  `dist(u, v) >= d` for all distinct `u, v` in `C`.
- Ball of radius `r` about `u`: `B_r(u) = {v in Fin q ^ n : dist(u, v) <= r}`. Its volume is
  `V_q(n, r) = sum_{i=0}^{r} C(n, i) (q-1)^i`, with `C(n, i) = 0` for `i > n` and `q - 1`
  natural-number subtraction (all ball statements assume `u` exists, so `q >= 1`).
- No modelling assumptions: everything below is finite combinatorics.

## Results

1. **Singleton bound** (Singleton 1964). If `1 <= d <= n` and `C` has minimum distance `>= d`,
   then `|C| <= q^(n-d+1)`. Lean: `Formal.Stats.CodingBounds.singleton_bound`.
2. **Binary Plotkin bound** (Plotkin 1960; MacWilliams and Sloane 1977, Ch. 2, classical
   form). If `C` is a binary code with minimum distance `>= d` and `n < 2d`, then
   `(2d - n) |C| <= 2d`, i.e. `|C| <= 2d/(2d - n)`. This is the classical form; the refinement
   with integer parts is not claimed. Lean: `Formal.Stats.CodingBounds.plotkin_binary_bound`.
3. **Volume of a Hamming ball.** For every `u` in `Fin q ^ n` and `r`, `|B_r(u)| = V_q(n, r)`.
   Lean: `Formal.Stats.CodingBounds.card_hammingBall`.
4. **Hamming (sphere-packing) bound** (Hamming 1950). If `C` in `Fin q ^ n` has minimum
   distance `>= d` and `2t < d`, then `|C| * V_q(n, t) <= q^n`.
   Lean: `Formal.Stats.CodingBounds.hamming_bound`.
5. **Gilbert-Varshamov bound** (Gilbert 1952; the Lean statement is Gilbert's non-linear form; Varshamov's 1957 linear-code
   version is not formalized and no source for it is recorded here). For `d >= 1` there is a code
   `C` in `Fin q ^ n` with minimum distance `>= d` and `q^n <= |C| * V_q(n, d-1)`.
   Lean: `Formal.Stats.CodingBounds.gilbert_varshamov`.
6. **Unique decoding radius.** If `dist` is a symmetric function obeying the triangle
   inequality, `d <= dist(c1, c2)` and `2t < d`, no `y` has `dist(y, c1) <= t` and
   `dist(y, c2) <= t`. Lean: `Formal.Stats.CodingBounds.unique_decode_radius` (abstract metric) and
   `Formal.Stats.CodingBounds.hamming_unique_decode` (Hamming distance).

Supporting lemmas (Lean): `hammingDist_comm`, `hammingDist_triangle`, `card_diff_fiber`
(words whose set of differing coordinates is exactly `S` number `(q-1)^|S|`),
`disjoint_sets_pack` and `covering_sets_bound` (abstract packing and covering counts for
arbitrary sets `B u`, which are *not* Hamming balls until instantiated by Results 4 and 5).

## Proofs

1. Let `k = n - d + 1` and project each word to its first `k` coordinates. If two distinct
   codewords had the same projection they would differ only among the last `d - 1`
   coordinates, so `dist <= d - 1 < d`. Hence the projection is injective on `C` and
   `|C| <= |A^k| = q^k`.
2. Let `S = sum_{u,v in C} dist(u, v)`. Each ordered pair of distinct codewords contributes
   `>= d`, so `S >= |C|(|C|-1) d`. For a fixed coordinate `i`, let `a` and `b` be the numbers of
   codewords with a 0, respectively a 1, there; then `a + b = |C|` and the coordinate contributes
   `2ab <= |C|^2 / 2` to `S`. Summing over the `n` coordinates, `S <= n |C|^2 / 2`. Therefore
   `|C|(|C|-1) d <= n|C|^2/2`; for `|C| >= 1` divide by `|C|` to get `(|C|-1) d <= n|C|/2`,
   i.e. `(2d - n)|C| <= 2d`; `|C| = 0` is trivial.
3. Fix `S` subset of `{1..n}`. A word `v` has differing set `S` from `u` iff `v_j != u_j` for
   `j in S` (`q-1` choices each) and `v_j = u_j` for `j not in S`; so there are `(q-1)^|S|`
   such words. Partition `B_r(u)` by the differing set `S` (`|S| <= r`) and group sets by size:
   there are `C(n, i)` sets of size `i`, giving `sum_{i<=r} C(n,i)(q-1)^i`.
4. Hamming distance is symmetric and obeys the triangle inequality (the differing set of
   `u, w` lies in the union of those of `u, v` and `v, w`). If `w` were in `B_t(u) and B_t(v)`
   for distinct codewords `u, v`, then `d <= dist(u,v) <= dist(u,w) + dist(w,v) <= 2t < d`.
   So the balls are pairwise disjoint, each has `V_q(n,t)` words (Result 3), and they fit
   in `q^n` words: `|C| V_q(n,t) <= q^n` (`disjoint_sets_pack`).
5. Among the finitely many sets of words with pairwise distances `>= d` (the empty set
   qualifies), take one, `C`, of maximum cardinality. If some word `x` were at distance `>= d`
   from every codeword, `C ∪ {x}` would qualify and be larger (`x ∉ C` since
   `dist(x,x) = 0 < d`). So every `x` lies in some `B_{d-1}(c)`; the `|C|` balls cover `q^n`
   words, each of size `V_q(n,d-1)` (Result 3), so `q^n <= |C| V_q(n,d-1)`
   (`covering_sets_bound`).
6. `dist(c1,c2) <= dist(c1,y) + dist(y,c2) <= 2t < d`, a contradiction.

Textbook proofs: MacWilliams and Sloane, *The Theory of Error-Correcting Codes* (1977), Ch. 1
(Hamming, Singleton, Gilbert-Varshamov) and Ch. 2 (Plotkin); Huffman and Pless, *Fundamentals of
Error-Correcting Codes* (2003) (section numbers not checked).

## Novelty and prior work

Known, with no new mathematics: all six results are textbook theorems (Hamming 1950, Gilbert
1952, Varshamov 1957, Plotkin 1960, Singleton 1964) and this entry is a Lean formalization with
exact-arithmetic tests. The new part is only the explicit Lean development of Hamming balls and
their volume. No novelty is claimed. Literature search (2026-12-06): Crossref titles of the four
primary papers with DOIs (Hamming 1950, Gilbert 1952, Plotkin 1960, Singleton 1964) verified; Varshamov 1957 has no DOI and is cited, not recorded as a source. A grep of the pinned Mathlib for `Singleton`, `Plotkin`, `Gilbert`, `sphere packing`
and `Hamming bound` found only `Mathlib/InformationTheory/Hamming.lean` (the Hamming norm on
`Pi` types), with no ball volume or coding bound, and the repository's `formal/Formal` has no
earlier Hamming-ball development. No external GitHub tracker search was performed, so the
search may be incomplete.

## Verification

- Lean: `formal/Formal/Stats/CodingBounds.lean` (kernel-checked, standard axioms only).
- Python (`tests/test_coding_bounds.py`, independent oracles): ball volumes against enumeration
  of all balls, for every centre and radius; the exact maximum code size `A_q(n, d)` by brute-force
  maximum clique for `q^n <= 64`, compared with all four bounds; the lexicographic greedy code
  is maximal and meets Gilbert-Varshamov; packing balls pairwise disjoint; unique decoding on all
  received words; tightness cases (perfect `[7,4,3]` Hamming code attains Result 4, the `[7,3,4]`
  simplex code attains Result 2, repetition and full-space codes attain Result 1); slack cases.

## Scope and limitations

- Bounds only; no explicit construction of good codes (Result 5 is an existence statement), and no
  asymptotic (rate) versions. Tightness is shown by examples in the tests, not claimed in general.
- The Plotkin bound is the classical one for `q = 2`; no `q`-ary or refined integer-part version.
- Hamming balls are formalized over `Fin q ^ n`; Result 1 holds for any finite alphabet.
