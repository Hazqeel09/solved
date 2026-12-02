# Formalization Notes: `distillation-corpus-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/DistillCorpus.lean`](../../formal/Formal/Stats/DistillCorpus.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.DistillCorpus.kd_kl_risk_decomp` | Exact cross-entropy and KL risk decomposition between target, teacher, and student distributions. |
| `Formal.Stats.DistillCorpus.finite_corpus_gen_floor` | Irreducible corpus-coverage floor $(1 - p_{\mathrm{seen}}) R_{\mathrm{ood}} \le R_{\mathrm{tot}}$ independent of model width. |
| `Formal.Stats.DistillCorpus.retrieval_var_reduction` | Optimal retrieval-augmented blend weight and exact minimum MSE $\le \min(\sigma_0^2, \sigma_r^2)$. |
| `Formal.Stats.DistillCorpus.temp_softmax_entropy` | Exact order preservation and strict pairwise logit-gap contraction under positive temperature scaling. |
| `Formal.Stats.DistillCorpus.rate_distort_compress` | Pigeonhole rate-distortion floor forcing error $\ge \delta / 2$ whenever $K < M$. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.DistillCorpus FormalTests.Axioms
python3 -m scripts.verify distillation-corpus-barriers
python3 -m unittest tests/test_distill_corpus.py -v
```
