# Formalization: `quantum-heisenberg-fidelity-barriers`

Module: [QuantumBounds.lean](../../formal/Formal/Physics/QuantumBounds.lean), namespace `Formal.Physics.QuantumBounds`. Toolchain Lean 4 / Mathlib as pinned in `formal/`.

| PROOF.md result | Lean theorem | Exact content |
|---|---|---|
| 1 | `Formal.Physics.QuantumBounds.schrodinger_uncertainty` | `E` complex inner product space, `A B : E ->l[C] E` symmetric, `‖psi‖ = 1`: `‖<A psi, B psi> - (<A><B> : C)‖^2 <= variance A psi * variance B psi`. |
| 2 | `Formal.Physics.QuantumBounds.robertson_uncertainty` | same hypotheses: `‖<psi, (A*B - B*A) psi>‖^2 / 4 <= variance A psi * variance B psi`. |
| 2 (matrix) | `Formal.Physics.QuantumBounds.robertson_matrix` | `A B : Matrix n n C` Hermitian, `psi : EuclideanSpace C n` unit: the Robertson bound for `toEuclideanLin A`, `toEuclideanLin B` with commutator `toEuclideanLin A (toEuclideanLin B psi) - toEuclideanLin B (toEuclideanLin A psi)`. |
| 3 | `Formal.Physics.QuantumBounds.no_cloning` | `E` has orthonormal `x, y`; `‖e‖ = 1`: no linear `U : E (x) A -> E (x) (E (x) B)` with `<U a, U b> = <a, b>` for all `a, b` and `chi : E -> B` with `U (psi (x) e) = psi (x) (psi (x) chi psi)` for all unit `psi`. Helper: `cloner_overlap`. |
| 4 | `Formal.Physics.QuantumBounds.variance_le_quarter_range` | `p >= 0`, `sum p = 1`, `m <= d i <= M`: `lawVar p d <= (M-m)^2/4`. |
| 5 | `Formal.Physics.QuantumBounds.qfi_le_sq` | `p >= 0`, `sum p = 1` on `Fin N -> Bool`: `qfi N p <= N^2`, where `qfi := 4 * lawVar p (jz N)`. |
| 5 | `Formal.Physics.QuantumBounds.ghz_qfi_attains` | `N >= 1`: `ghz N >= 0`, sums to 1, `qfi N (ghz N) = N^2`. |
| 6 | `Formal.Physics.QuantumBounds.fuchs_van_de_graaf_classical` | probability vectors `p, q`: `1 - sF <= TV`, `TV^2 <= 1 - sF^2`, `TV <= sqrt (1 - sF^2)`. |
| 7 | `Formal.Physics.QuantumBounds.affine_fidelity_contraction` | `0<p<1`, `2<=d`, `1/d < Fin`: `1/d < (1-p) Fin + p/d` and `(1-p) Fin + p/d < Fin`. |

## Modelling assumptions taken as hypotheses

* `no_cloning` takes inner-product preservation of `U` as a hypothesis (the meaning of a linear isometry); linearity of `U` is not used. The ancilla `e` is a unit vector; the output junk state `chi psi` is arbitrary.
* `qfi` is *defined* as `4 * variance of J_z` (pure-state QFI of `exp(-i phi J_z)`); the generator is diagonal in the computational basis and the state enters through its basis distribution.
* `expect`/`variance` use `Re <psi, T psi>`; for symmetric `T` this is the expectation value.

## Not formalized

Quantum Cramer-Rao inequality; `F_Q = 4 Var` for pure states; the SQL bound `F_Q = N` for product states; non-diagonal generators; quantum (noncommuting) Fuchs-van de Graaf; the identification of Result 7 with a depolarizing-channel fidelity. Removed misnamed theorems: `schrodinger_robertson`, `heisenberg_vs_sql`, `no_cloning_overlap`, `depolar_fidelity` (renamed `affine_fidelity_contraction`), `fuchs_van_de_graaf` (renamed `fuchs_van_de_graaf_classical`).

## Trust

Kernel-checked; no `sorry`, `axiom` or `native_decide`. Axioms are audited in the generated `formal/FormalTests/Axioms.lean` (integrator regenerates it).
