# Formalization: federated-drift-compression-barriers

- Lean module: [`formal/Formal/Stats/FedCompress.lean`](../../formal/Formal/Stats/FedCompress.lean),
  namespace `Formal.Stats.FedCompress`.
- Toolchain: Lean 4.34.1 with Mathlib (pinned in `formal/lake-manifest.json`).
- Status: `complete` for Results 1-5 of PROOF.md.

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.FedCompress.topk_contraction` | finite nonempty `ι`, `S : Finset ι`, `∀ i ∈ S, ∀ j ∈ Sᶜ, x j^2 <= x i^2`: `∑_{j ∈ Sᶜ} x j^2 <= (1 - |S|/|ι|) ∑ x i^2` |
| 2 | `Formal.Stats.FedCompress.parallel_compression_variance` | finite `Ω` with weights `p`, `Y : ι → Ω → E`, `m : ι → E`, `0 <= omega`, `∑ p ‖Y i - m i‖^2 <= omega ‖m i‖^2`, `‖m i‖^2 <= G2`, pairwise zero covariance: `∑ p ‖(1/M)∑Y - (1/M)∑m‖^2 = (1/M^2) ∑_i ∑ p ‖Y i - m i‖^2` and `<= (omega/M) G2` (`M = |ι|`) |
| 3 | `Formal.Stats.FedCompress.client_drift_decomp` | `g : ι → E`, `ḡ = (1/M)∑ g`: `∑‖g i‖^2 = M‖ḡ‖^2 + ∑‖g i - ḡ‖^2` and `M‖ḡ‖^2 <= ∑‖g i‖^2` |
| 4 | `Formal.Stats.FedCompress.error_feedback_residual_bound` | `0 < delta <= 1`, `∀ v, ‖v - C v‖^2 <= (1-delta)‖v‖^2`, `e (t+1) = (e t + g t) - C (e t + g t)`, `‖g t‖ <= G`, `‖e 0‖ <= √(1-delta) G/(1 - √(1-delta))`: the same bound for every `‖e t‖` |
| 5 | `Formal.Stats.FedCompress.comm_comp_amgm` | `tComm, c, H > 0`: `2√(c tComm) <= tComm/H + c H`; equality at `√(tComm/c)`; equality implies `H = √(tComm/c)` |

## Modelling assumptions taken as hypotheses

- Result 2: the `omega`-compressor variance bound, the bound `‖m i‖^2 <= G2`, and pairwise
  uncorrelated fluctuations (weaker than independence; independence is not formalized).
- Result 4: `delta`-contractivity of `C` as a hypothesis (Top-k satisfies it with `delta = k/d` by
  `topk_contraction`, but the compressor `Top-k : E → E` is not constructed in Lean), the EF
  recursion as the definition of the residual, and the gradient norm bound.
- Result 5: the cost expression `tComm/H + c H` is a stylized model.

## Not formalized

- Convergence rates of compressed or federated SGD; stochastic gradients; the `1/delta^2`
  second-moment EF bound; independence of the clients' randomness; construction of Top-k and
  rand-k as functions with proofs of their contraction/unbiasedness (rand-k is checked by exact
  enumeration in the Python tests only).

## Trust

Kernel-checked Lean. The axiom audit is the generated file
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean); a local `#print axioms`
on `parallel_compression_variance` and `error_feedback_residual_bound` showed `propext`,
`Classical.choice`, `Quot.sound`.
