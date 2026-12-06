# Statement correspondence: `addition-chain-slp-barriers`

Module: `formal/Formal/Stats/AdditionChain.lean`, namespace `Formal.Stats.AdditionChain`, Lean 4 with Mathlib (toolchain pinned in `formal/lean-toolchain`). Definition: `IsChainTo a L := a 0 = 1 ∧ ∀ k < L, ∃ i ≤ k, ∃ j ≤ k, a (k+1) = a i + a j`.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.AdditionChain.chain_doubling_cap` | `IsChainTo a L` ⟹ `∀ k ≤ L, a k ≤ 2^k`. |
| 2 | `Formal.Stats.AdditionChain.chain_log2_floor` | `IsChainTo a L`, `1 ≤ N`, `a L = N` ⟹ `N ≤ 2^L ∧ Nat.clog 2 N ≤ L ∧ Real.log N / Real.log 2 ≤ L`. |
| 3 | `Formal.Stats.AdditionChain.non_pow2_extra_step` | `IsChainTo a L`, `2^m < N`, `a L = N` ⟹ `m+1 ≤ L`. |
| 4 | `Formal.Stats.AdditionChain.binary_method_chain_length` | `1 ≤ N` ⟹ `∃ a L, IsChainTo a L ∧ a L = N ∧ L+1 ≤ Nat.log 2 N + (Nat.digits 2 N).sum`. |
| 4 (helper) | `Formal.Stats.AdditionChain.chain_append` | Extension of a chain by one entry `a i + a j`, agreeing on the old part. |
| 5 | `Formal.Stats.AdditionChain.slp_degree_doubling` | `d 0 = 1` and `∀ k<L, ∃ i,j ≤ k, d (k+1) ≤ d i + d j` ⟹ `∀ k ≤ L, d k ≤ 2^k`. |

## Modelling assumptions taken as hypotheses

None. In result 5 the degree recursion is a hypothesis about the sequence `d`; no straight-line-program model is formalized.

## Not formalized

Sharper lower bounds (Schönhage 1975), optimality statements for the binary method, star chains and the Scholz–Brauer conjecture (see the repository's original addition-chain entries and `lean/*.lean`), and any formal model of straight-line programs.

## Trust

Kernel-checked by Lean. The axiom audit is `formal/FormalTests/Axioms.lean`, which is generated from the catalogue.
