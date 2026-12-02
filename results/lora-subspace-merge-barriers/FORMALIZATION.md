# Statement Correspondence — `lora-subspace-merge-barriers`

Formalized in [LoRAMerge.lean](../../formal/Formal/Stats/LoRAMerge.lean) under namespace `Formal.Stats.LoRAMerge`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) with only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (LoRA compression threshold) | `Formal.Stats.LoRAMerge.lora_rank_param_budget` | Exact strict compression equivalence $r(m + n) < m n \iff r < m n / (m + n)$ and ratio identity $r(1/m + 1/n)$. |
| Theorem 2 (Task-vector interference) | `Formal.Stats.LoRAMerge.task_arith_interference` | Exact inner-product squared-norm decomposition and Pythagorean additivity under pairwise orthogonality. |
| Theorem 3 (Zero-interference merge) | `Formal.Stats.LoRAMerge.ortho_task_zero_interf` | Exact simultaneous preservation of $(W + \Delta_1) x$ and $(W + \Delta_2) y$ for disjoint-subspace adapters. |
| Theorem 4 (SVD truncation envelope) | `Formal.Stats.LoRAMerge.svd_trunc_frob_spectral` | Exact spectral-vs-Frobenius tail sandwich $\sigma_r^2 \le \sum_{i \ge r} \sigma_i^2 \le (d - r)\sigma_r^2$. |
| Theorem 5 (Sign-conflict loss) | `Formal.Stats.LoRAMerge.sign_conflict_ties_loss` | Exact cancellation energy loss $(\delta_1 - \delta_2)^2 / 4 > 0$ and strict magnitude attenuation $|(\delta_1 + \delta_2)/2| < \max(|\delta_1|, |\delta_2|)$. |
