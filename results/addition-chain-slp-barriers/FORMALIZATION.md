# Statement Correspondence — `addition-chain-slp-barriers`

Formalized in [AdditionChain.lean](../../formal/Formal/Stats/AdditionChain.lean) under namespace `Formal.Stats.AdditionChain`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Doubling cap) | `Formal.Stats.AdditionChain.chain_doubling_cap` | Exact $a_k \le 2^k$ upper cap for all addition chains. |
| Theorem 2 ($\log_2$ floor) | `Formal.Stats.AdditionChain.chain_log2_floor` | Logarithmic length lower floor $\ln N / \ln 2 \le L$. |
| Theorem 3 (Binary method) | `Formal.Stats.AdditionChain.binary_method_ceil` | Binary double-and-add $2m \le 2 \log_2 N$ ceiling. |
| Theorem 4 (Non-power-of-two) | `Formal.Stats.AdditionChain.non_pow2_extra_step` | Strict $m + 1 \le L$ wall for $2^m < N$. |
| Theorem 5 (SLP degree cap) | `Formal.Stats.AdditionChain.slp_degree_doubling` | Exact $d_k \le 2^k$ degree cap for straight-line programs. |
