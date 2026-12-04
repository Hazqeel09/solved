# Statement Correspondence — `lll-lattice-reduction-barriers`

Formalized in [LLLLattice.lean](../../formal/Formal/Geometry/LLLLattice.lean) under namespace `Formal.Geometry.LLLLattice`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (2D Lovász bound) | `Formal.Geometry.LLLLattice.lovasz_2d_bound` | Exact $(\delta - 1/4)\|b_1^*\|^2 \le \|b_2^*\|^2$ bound. |
| Theorem 2 (LLL approx factor) | `Formal.Geometry.LLLLattice.lll_approx_factor` | Inductive $(1/\alpha)^j$ Gram-Schmidt ratio chain. |
| Theorem 3 (Hadamard volume) | `Formal.Geometry.LLLLattice.hadamard_gs_vol` | Product inequality $\prod \|b_i^*\|^2 \le \prod \|b_i\|^2$. |
| Theorem 4 (2D Hermite bound) | `Formal.Geometry.LLLLattice.gauss_2d_minkowski` | Sharp $2/\sqrt{3}$ Hermite-Minkowski constant bound. |
| Theorem 5 (Lovász swap drop) | `Formal.Geometry.LLLLattice.lovasz_swap_drop` | Strict $< \delta < 1$ potential contraction per swap. |
