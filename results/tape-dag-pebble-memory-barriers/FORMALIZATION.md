# Statement Correspondence — `tape-dag-pebble-memory-barriers`

Formalized in [TapePebble.lean](../../formal/Formal/Geometry/TapePebble.lean) under namespace `Formal.Geometry.TapePebble`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Strahler binary tree) | `Formal.Geometry.TapePebble.strahler_binary_tree` | Exact Sethi-Ullman register count $S(h) = h + 1$. |
| Theorem 2 (Cut live memory floor) | `Formal.Geometry.TapePebble.cut_live_mem_floor` | Peak live memory floor $|S| w_{\min} \le M_{\mathrm{peak}}$. |
| Theorem 3 (Cut/glue invariance) | `Formal.Geometry.TapePebble.cut_glue_invariance` | Associative cut/glue composition and digest-preserving splicing. |
| Theorem 4 (Griewank $\sqrt{T}$ trade) | `Formal.Geometry.TapePebble.griewank_sqrt_trade` | Exact $M + T/M \ge 2\sqrt{T}$ with unique minimizer $M = \sqrt{T}$. |
| Theorem 5 (Copy-discard slots) | `Formal.Geometry.TapePebble.copy_discard_slots` | Exact affine slot conservation and copy-free simplification. |
