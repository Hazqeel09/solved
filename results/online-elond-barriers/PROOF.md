# Online e-LOND: FDR control under arbitrary dependence

(The Amdahl, Roofline and successive-halving results formerly in this entry are now the entry `parallel-compute-elementary-bounds`.)

## Setting

A stream of $T$ hypotheses on a finite probability space $(\Omega, p)$ (weights $p_\omega \ge 0$); null set $H_0$; weights $\gamma_t \ge 0$ with $\sum_t\gamma_t \le 1$; arbitrary (possibly dependent) nonnegative e-values $E_t$ with $\sum_\omega p_\omega E_t(\omega) \le 1$ for $t \in H_0$; level $\alpha > 0$. A rejection rule is any rule such that "reject at $t$" implies $1 \le \alpha\gamma_t(R_{t-1}+1)E_t$, where $R_{t-1}$ is the number of earlier rejections. The e-LOND rule rejects exactly when the inequality holds; the Lean statement covers every rule that rejects only when it holds. $\mathrm{FDR} = \sum_\omega p_\omega\,|R\cap H_0|/\max(|R|,1)$. No modelling assumptions beyond this.

## Results

1. (Xu & Ramdas 2024, arXiv:2311.06412, the e-LOND guarantee; the Lean statement is on a finite space and slightly more general in the rule.) Under the Setting, $\mathrm{FDR} \le \alpha\sum_{t\in H_0}\gamma_t \le \alpha$. The proof goes through the pathwise inequality $\mathrm{FDP}(\omega)\le\alpha\sum_{t\in H_0}\gamma_tE_t(\omega)$ (a step inside the Lean proof, also tested exactly). Lean: `Formal.Stats.OnlineELOND.elond_online_fdr_control`.
2. (Elementary threshold comparison.) For $\alpha,\gamma > 0$ and $R \in \mathbb{N}$: $1/(\alpha\gamma(R+1)) \le 1/(\alpha\gamma)$, strictly if $R \ge 1$; so the e-LOND threshold on $E_t$ is never above the online Bonferroni one. Lean: `elond_dominates_bonferroni`. This compares thresholds only; no power statement is made.

## Proofs

1. If $R(\omega) = \emptyset$ the proportion is 0. Otherwise each rejected null $t$ has $\{s < t: \text{rejected}\}\cup\{t\} \subseteq R$, so $R_{t-1}+1 \le |R|$ and $1/|R| \le 1/(R_{t-1}+1) \le \alpha\gamma_tE_t$. Summing over $R\cap H_0$ and enlarging to $H_0$ (terms are $\ge 0$) gives the pathwise bound. Taking expectations over the finite space gives $\alpha\sum_{H_0}\gamma_t$. No independence is used.
2. $R+1 \ge 1$ (and $> 1$ if $R \ge 1$).

## Novelty and prior work

**Known.** Result 1 is Xu & Ramdas (2024); Result 2 is elementary. The contribution is a machine-checked finite-space formalization. No claim of new mathematics. No literature search for novelty was run.

## Verification

- Lean: `formal/Formal/Stats/OnlineELOND.lean`, see FORMALIZATION.md.
- Python (`solved/online_elond.py`, `tests/test_online_elond.py`, exact `Fraction`): exact enumeration of the whole finite probability space (120 seeded random spaces, dependent nulls rescaled to mean $\le 1$): pathwise FDP $\le \alpha\sum_{H_0}\gamma_tE_t$ on every outcome and exact FDR $\le \alpha\sum_{H_0}\gamma_t$; a perfectly comonotone adversarial case; a horizon-one example where FDR equals $\alpha$ exactly (shows the bound cannot be improved in general; a test-level observation, not a Lean theorem); a case where e-LOND rejects and online Bonferroni does not; invalid-input checks.

## Scope and limitations

- Finite probability space; the bound is pathwise, so adaptivity of $E_t$ is not used. Power is not claimed beyond the threshold comparison. The "reject iff" e-LOND rule is covered as a special case, not formalized separately.

## References

- Z. Xu, A. Ramdas, "Online multiple testing with e-values", AISTATS 2024, arXiv:2311.06412.
