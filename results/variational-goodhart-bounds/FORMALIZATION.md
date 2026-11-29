# Formal statement correspondence

All five theorems of [PROOF.md](PROOF.md) are formalized in the Lean 4.34.1 / Mathlib project
`formal/` in
[`formal/Formal/Stats/GoodhartBounds.lean`](../../formal/Formal/Stats/GoodhartBounds.lean),
reusing `finKL`, `binKL`, `finKL_nonneg`, `binKL_le_finKL`, and `two_mul_sq_le_binKL` from
[`formal/Formal/Stats/Divergence.lean`](../../formal/Formal/Stats/Divergence.lean).

| Mathematical object or theorem | Lean definition or theorem |
|---|---|
| Finite mean, covariance, variance, CGF $\Lambda_g(\beta)$, Gibbs tilt $P_\beta$, $\chi^2$, Rényi-2, Kish $\mathrm{ESS}_{\mathrm{rel}}$, Rényi-$r$ | `Solved.Stats.Goodhart.finMean`, `finCov`, `finVar`, `finCGF`, `gibbsTilt`, `finChi2`, `finRenyi2`, `finRelESS`, `finRenyi` |
| Theorem 1(1): exact Gibbs–Donsker–Varadhan free-energy identity & uniqueness ($Q = P_\beta$) | `Solved.Stats.Goodhart.gibbs_variational_identity`, `donsker_varadhan_bound` |
| Theorem 1(2): exact Gibbs fluctuation–dissipation & covariance derivatives | `Solved.Stats.Goodhart.gibbs_fluctuation_dissipation` |
| Theorem 2(1): exact Sanov / Bernoulli-KL bounded-error Goodhart bound & Pinsker corollary | `Solved.Stats.Goodhart.bounded_goodhart_sanov_bound` |
| Theorem 2(2): exact non-asymptotic sub-Gaussian Goodhart gap $\sigma\sqrt{2 D_{\mathrm{KL}}}$ | `Solved.Stats.Goodhart.subgaussian_goodhart_gap` |
| Theorem 2(3): exact divergence hierarchy $0 \le D_{\mathrm{KL}} \le D_2 = \ln(1 + \chi^2) \le \chi^2$ | `Solved.Stats.Goodhart.kl_le_renyi2_le_chi2` |
| Theorem 2(4): heavy-tail-safe $\chi^2$ / Kish-ESS Goodhart rescue & exact attainment witness | `Solved.Stats.Goodhart.chi2_ess_goodhart_rescue` |
| Theorem 2(5): general $L^s$ / Rényi-$r$ Hölder Goodhart rescue | `Solved.Stats.Goodhart.renyi_lq_goodhart_rescue` |
| Theorem 2(6): non-asymptotic Catastrophic Goodhart impossibility theorem under KL | `Solved.Stats.Goodhart.kl_catastrophic_goodhart` |
| Theorem 3: non-Gaussian finite-space Goodhart phase-transition theorem ($\mathrm{Cov}_{P_{\beta^*}} = 0$) | `Solved.Stats.Goodhart.goodhart_phase_transition` |
| Theorem 4(1): multi-proxy convex consensus Goodhart certificate | `Solved.Stats.Goodhart.consensus_goodhart_bound` |
| Theorem 4(2): equicorrelated uniform optimality & irreducible echo-chamber floor $\rho\sigma^2$ | `Solved.Stats.Goodhart.equicorrelated_consensus_floor` |
| Theorem 5(1): exact KL & $\chi^2$ bounds for $\alpha$-bounded tilts with simultaneous attainment | `Solved.Stats.Goodhart.cvar_top_alpha_div_bounds` |
| Theorem 5(2): CVaR / top-$\alpha$ Goodhart bounds & Rockafellar–Uryasev–Chernoff ceiling | `Solved.Stats.Goodhart.cvar_goodhart_and_chernoff` |

Every registered theorem is checked by `#guard_msgs` in
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) to depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit`, or
`native_decide`.

**Outside this formalization.** Continuous-space extensions beyond finite probability spaces and the decimal table values (verified in Python) sit outside the Lean proof.
