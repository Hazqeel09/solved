# Statement Correspondence — `fano-lecam-minimax-barriers`

Formalized in [FanoLeCam.lean](../../formal/Formal/Stats/FanoLeCam.lean) under namespace `Formal.Stats.FanoLeCam`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Le Cam two-point) | `Formal.Stats.FanoLeCam.lecam_two_point_lb` | Exact finite-space $(\Delta/2)(1 - \mathrm{TV}(p, q))$ minimax floor. |
| Theorem 2 (Le Cam + Pinsker) | `Formal.Stats.FanoLeCam.lecam_pinsker_kl` | KL minimax floor $(\Delta/2)(1 - \sqrt{\mathrm{KL}/2}) > 0$ for $\mathrm{KL} < 2$. |
| Theorem 3 (Fano error floor) | `Formal.Stats.FanoLeCam.fano_sym_error_lb` | Symmetric $M$-hypothesis Fano lower bound $1 - (I + \ln 2)/\ln M$. |
| Theorem 4 (Assouad hypercube) | `Formal.Stats.FanoLeCam.assouad_hypercube_lb` | Additive $d$-coordinate Hamming separation floor $dc$. |
| Theorem 5 (KL sample wall) | `Formal.Stats.FanoLeCam.kl_tensor_sample_wall` | Exact $c_0/(\kappa \Delta^2)$ minimax sample wall. |
