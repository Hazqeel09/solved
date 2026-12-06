# Formalization: coding-singleton-plotkin-hamming

- Lean module: [`formal/Formal/Stats/CodingBounds.lean`](../../formal/Formal/Stats/CodingBounds.lean),
  namespace `Formal.Stats.CodingBounds`.
- Toolchain: Lean 4.34.1 with Mathlib (pinned in `formal/lake-manifest.json`).
- Status: `complete` for Results 1-6 of PROOF.md.

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.CodingBounds.singleton_bound` | finite alphabet `Alph`, `C : Finset (Fin n -> Alph)`, `1 <= d <= n`, pairwise `hammingDist >= d` on distinct words: `C.card <= card(Alph)^(n-d+1)` (in `Nat` and `Real`) |
| 2 | `Formal.Stats.CodingBounds.plotkin_binary_bound` | `C : Finset (Fin n -> Bool)`, `(n:Real) < 2 d`, pairwise `hammingDist >= d`: `(2d - n) * C.card <= 2d` and `C.card <= 2d/(2d - n)` |
| 3 | `Formal.Stats.CodingBounds.card_hammingBall` | `(hammingBall u r).card = ballVol q n r = sum_{i<r+1} choose n i * (q-1)^i` for every `u : Fin n -> Fin q` |
| 4 | `Formal.Stats.CodingBounds.hamming_bound` | `C : Finset (Fin n -> Fin q)`, `2t < d`, pairwise `hammingDist >= d`: `C.card * ballVol q n t <= q^n` |
| 5 | `Formal.Stats.CodingBounds.gilbert_varshamov` | `1 <= d`: exists `C : Finset (Fin n -> Fin q)` with pairwise `hammingDist >= d` and `q^n <= C.card * ballVol q n (d-1)` |
| 6 | `Formal.Stats.CodingBounds.unique_decode_radius` | any `dist : alpha -> alpha -> Real` symmetric with triangle inequality, `d <= dist c1 c2`, `2t < d`, `dist y c1 <= t`, `dist y c2 <= t` yields `False` |
| 6 | `Formal.Stats.CodingBounds.hamming_unique_decode` | same for `hammingDist` on `Fin n -> A`, natural-number radii |

Supporting lemmas: `hammingDist_comm`, `hammingDist_triangle`, `card_diff_fiber`,
`disjoint_sets_pack`, `covering_sets_bound` (the last two are about arbitrary sets `B u`).

## Modelling assumptions taken as hypotheses

None. Every statement is a finite combinatorial fact. Parameter ranges (`1 <= d <= n`, `n < 2d`,
`2t < d`, `1 <= d`) are hypotheses of the respective theorems.

## Not formalized

- Asymptotic and `q`-ary Plotkin, Elias-Bassalygo, linear programming bounds.
- Varshamov's linear-code form of the Gilbert-Varshamov bound (the Lean statement is Gilbert's non-linear form).
- Existence of codes attaining a bound (perfect codes, MDS codes); the tests exhibit them
  numerically for small parameters only.

## Trust

Kernel-checked Lean. The axiom audit is the generated file
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean); a local `#print axioms`
on `hamming_bound` and `gilbert_varshamov` showed `propext`, `Classical.choice`, `Quot.sound`.
