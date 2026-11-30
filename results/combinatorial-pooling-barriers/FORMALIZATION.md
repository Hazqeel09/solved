# Formalization Notes: `combinatorial-pooling-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/GroupTesting.lean`](../../formal/Formal/Stats/GroupTesting.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.GroupTesting.info_counting_lower_bound` | Exact combinatorial cardinality bound `C(n, d) ≤ 2^T` and Shannon bit lower bound `log₂ C(n, d) ≤ T` for any injective zero-error binary encoding. |
| `Formal.Stats.GroupTesting.dorfman_cutoff_threshold` | Exact integer power law `k^3 ≤ 3^k` (`k ≥ 2`), universal Dorfman impossibility wall `(1 - p)^3 ≤ 1/3 ⇒ ∀ k ≥ 2, E(k, p) ≥ 1`, and strict `k = 3` optimality below the wall. |
| `Formal.Stats.GroupTesting.ungar_golden_ratio_wall` | Exact 2-item adaptive golden-ratio phase transition `1 + 3p - p² < 2 ↔ p < (3 - √5)/2`, exact cube identity `(1 - p_U)^3 = √5 - 2 < 1/3`, and explicit separation witness at `p = 1/3`. |
| `Formal.Stats.GroupTesting.disjunct_exact_decoding` | Formal `d`-disjunct pooling matrices, exact one-round zero-error Boolean OR-decoding for all `|S| ≤ d`, and induced Shannon test-count lower bound. |
| `Formal.Stats.GroupTesting.dilution_constrained_pooling` | Exact assay-dilution pool-size feasibility, Dorfman cost lower floor `1/k_max + p`, and strict speedup ceiling `< min(k_max, 1/p)`. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.GroupTesting FormalTests.Axioms
python3 -m scripts.verify combinatorial-pooling-barriers
python3 -m unittest tests/test_combinatorial_pooling.py -v
```
