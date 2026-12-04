# Statement Correspondence — `coding-singleton-plotkin-hamming`

Formalized in [CodingBounds.lean](../../formal/Formal/Stats/CodingBounds.lean) under namespace `Formal.Stats.CodingBounds`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Singleton bound) | `Formal.Stats.CodingBounds.singleton_bound` | Prefix-truncation injectivity proving $|C| \le q^{n - d + 1}$. |
| Theorem 2 (Plotkin bound) | `Formal.Stats.CodingBounds.plotkin_binary_bound` | Double-counting proof of $|C| \le 2d/(2d - n)$ for $2d > n$. |
| Theorem 3 (Hamming packing) | `Formal.Stats.CodingBounds.hamming_sphere_pack` | Disjoint-ball volume packing bound $|C| V \le Q$. |
| Theorem 4 (Gilbert-Varshamov) | `Formal.Stats.CodingBounds.gilbert_varshamov_lb` | Maximal-code covering lower bound $Q \le |C| V$. |
| Theorem 5 (Unique decoding) | `Formal.Stats.CodingBounds.unique_decode_radius` | Triangle-inequality impossibility of ambiguous $t$-ball decoding for $2t < d$. |
