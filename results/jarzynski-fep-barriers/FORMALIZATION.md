# Formal statement correspondence

All seven theorems of [PROOF.md](PROOF.md) are formalized in the Lean 4.34.1 / Mathlib project
`formal/` in
[`formal/Formal/Physics/JarzynskiBounds.lean`](../../formal/Formal/Physics/JarzynskiBounds.lean),
reusing `finKL`, `finTV`, `iidLaw`, `finKL_nonneg`, `finTV_eq_one_sub_sum_min` from
[`formal/Formal/Stats/Divergence.lean`](../../formal/Formal/Stats/Divergence.lean) and
`finMean`, `finVar`, `finChi2`, `gibbsTilt`, `gibbs_fluctuation_dissipation` from
[`formal/Formal/Stats/GoodhartBounds.lean`](../../formal/Formal/Stats/GoodhartBounds.lean).

| Mathematical object or theorem | Lean definition or theorem |
|---|---|
| Partition function, Helmholtz free energy, Boltzmann PMF, Fermi function, BAR overlap, Bhattacharyya affinity, bridge variance factor, finite-`N` Jarzynski bias | `Solved.Physics.Jarzynski.partFn`, `helmholtzF`, `boltzPMF`, `fermiFn`, `barOverlap`, `bhattAffinity`, `bridgeVarFactor`, `jarzBias` |
| Theorem 1: Zwanzig FEP equality, forward/reverse KL dissipated work, two-sided bracket, & Jeffreys hysteresis | `Solved.Physics.Jarzynski.zwanzig_fep_identity` |
| Theorem 2: Crooks fluctuation ratio & general Bennett bridge identity | `Solved.Physics.Jarzynski.crooks_bridge_identity` |
| Theorem 3: strict monotonicity & unique root `C = ΔF` of the BAR Fermi residual | `Solved.Physics.Jarzynski.bar_root_unique` |
| Theorem 4: minimax variance optimality of Bennett's bridge weight `p / (p + q)` | `Solved.Physics.Jarzynski.bar_bridge_optimal` |
| Theorem 5: overlap sandwich `1 - TV ≤ O_BAR ≤ B ≤ 1` & bidirectional BAR dominance over `min(χ²(q‖p), χ²(p‖q))` | `Solved.Physics.Jarzynski.bar_overlap_dominates_fep` |
| Theorem 6(1): exact non-negativity of the `N`-sample Jarzynski free-energy bias | `Solved.Physics.Jarzynski.jarzynski_bias_nonneg` |
| Theorem 6(2): exact 1-sample Jarzynski bias = dissipated work `KL(p ‖ q)` | `Solved.Physics.Jarzynski.jarzynski_bias_one_sample` |
| Theorem 6(3): exact non-asymptotic leave-one-out monotone decay `Bias(N + 1) ≤ Bias(N)` | `Solved.Physics.Jarzynski.jarzynski_bias_monotone` |
| Theorem 7: exact Thermodynamic Integration, Helmholtz concavity, quadratic window KL bound, & equal-spacing `1/M²` staging collapse | `Solved.Physics.Jarzynski.alchemical_ti_and_staging` |

Every registered theorem is checked by `#guard_msgs` in
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) to depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit`, or
`native_decide`.

**Outside this formalization.** Continuous phase-space integrals beyond finite state spaces and the decimal table entries (verified in Python) sit outside the Lean proof.
