# Statement Correspondence — `quantum-heisenberg-fidelity-barriers`

Formalized in [QuantumBounds.lean](../../formal/Formal/Physics/QuantumBounds.lean) under namespace `Formal.Physics.QuantumBounds`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Schrödinger-Robertson) | `Formal.Physics.QuantumBounds.schrodinger_robertson` | Exact complex covariance-plus-commutator uncertainty bound. |
| Theorem 2 (Fuchs-van de Graaf) | `Formal.Physics.QuantumBounds.fuchs_van_de_graaf` | Complete two-sided $1 - \sqrt{F} \le \mathrm{TV} \le \sqrt{1 - F}$ sandwich. |
| Theorem 3 (Heisenberg vs. SQL) | `Formal.Physics.QuantumBounds.heisenberg_vs_sql` | Strict $1/N < 1/\sqrt{N}$ metrology advantage with $\sqrt{N}$ ratio. |
| Theorem 4 (No-cloning overlap) | `Formal.Physics.QuantumBounds.no_cloning_overlap` | Exact $c = c^2 \iff c \in \{0, 1\}$ unitary cloning obstruction. |
| Theorem 5 (Depolarizing channel) | `Formal.Physics.QuantumBounds.depolar_fidelity` | Strict depolarizing fidelity contraction into $(1/d, F_{\mathrm{in}})$. |
