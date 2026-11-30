# Formalization Notes: `optimal-transport-barriers`

## Lean Module

- **Source:** [`formal/Formal/Physics/OptTransport.lean`](../../formal/Formal/Physics/OptTransport.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Physics.OptTransport.kantorovich_weak_duality` | Kantorovich weak duality `∑ a_i u_i + ∑ b_j v_j ≤ ∑ π_{ij} C_{ij}` and exact complementary slackness equivalence. |
| `Formal.Physics.OptTransport.sinkhorn_entropic_sandwich` | Sharp two-sided Sinkhorn entropic bias sandwich `⟨C, π⟩ ≤ F_ε(π) ≤ ⟨C, π⟩ + ε min(H(a), H(b))` via mutual information. |
| `Formal.Physics.OptTransport.sinkhorn_gibbs_optimality` | Exact Gibbs-kernel optimality and Bregman–KL excess `F_ε(π) - F_ε(π*) = ε D_KL(π ‖ π*) ≥ 0`. |
| `Formal.Physics.OptTransport.wasserstein_tv_sandwich` | Metric sandwich `d_min * TV(a, b) ≤ W₁(a, b) ≤ D_max * TV(a, b)` with constructive maximal-overlap coupling witness. |
| `Formal.Physics.OptTransport.score_mode_blindness` | Exact score-difference cancellation and non-asymptotic `exp(-μ²/2)` Gaussian envelope on the Fisher integrand for separated 1D Gaussian mixtures. |

## Reproducibility

```sh
cd formal && lake build Formal.Physics.OptTransport FormalTests.Axioms
python3 -m scripts.verify optimal-transport-barriers
python3 -m unittest tests/test_optimal_transport.py -v
```
