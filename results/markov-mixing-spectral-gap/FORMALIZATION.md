# Statement Correspondence — `markov-mixing-spectral-gap`

Formalized in [MarkovMixing.lean](../../formal/Formal/Stats/MarkovMixing.lean) under namespace `Formal.Stats.MarkovMixing`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Spectral contraction) | `Formal.Stats.MarkovMixing.l2_spectral_contract` | Geometric $\lambda^t$ and exponential $e^{-t(1-\lambda)}$ decay. |
| Theorem 2 (TV-to-$L^2$ bridge) | `Formal.Stats.MarkovMixing.tv_l2_cauchy_schwarz` | Exact Cauchy-Schwarz $(2\,\mathrm{TV})^2 \le \chi^2(\mu\|\pi)$. |
| Theorem 3 (Mixing-time ceiling) | `Formal.Stats.MarkovMixing.mixing_time_ceiling` | Exact iff mixing horizon $\ln(1/(2\varepsilon\sqrt{\pi_{\min}}))/\gamma$. |
| Theorem 4 (2-state lazy gap) | `Formal.Stats.MarkovMixing.two_state_lazy_gap` | Exact eigenvalue $1 - 2p$ and gap $2p$ for lazy symmetric 2-state chain. |
| Theorem 5 (Cheeger relaxation) | `Formal.Stats.MarkovMixing.cheeger_relax_bound` | Exact two-sided sandwich $1/(2\Phi) \le t_{\mathrm{rel}} \le 2/\Phi^2$. |
