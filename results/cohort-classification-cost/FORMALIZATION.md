# Formal statement correspondence

All four theorems of [PROOF.md](PROOF.md) are formalized in the Lean 4.34.1 / Mathlib project
`formal/` in
[`formal/Formal/Stats/ThresholdScreening.lean`](../../formal/Formal/Stats/ThresholdScreening.lean)
(building on [`formal/Formal/Stats/Divergence.lean`](../../formal/Formal/Stats/Divergence.lean)).

| Mathematical object or theorem | Lean definition or theorem |
|---|---|
| Finite-horizon adaptive sequential screening protocol with optional stopping | `Solved.Stats.Screening.AdaptiveProtocol`, `ValidProtocol` |
| Expected arm pulls $\mathbb{E}_\nu^\pi[N_a]$, decision probability $\mathbb{E}_\nu^\pi[\mathrm{dec}]$, and trajectory KL | `expectedPulls`, `expectedDecision`, `protocolKL` |
| Theorem 1a: exact adaptive KL decomposition $\mathrm{KL}(\mathbb{P}_\nu^\pi \| \mathbb{P}_{\nu'}^\pi) = \sum_a \mathbb{E}_\nu^\pi[N_a]\,\mathrm{KL}(\nu_a \| \nu'_a)$ | `Solved.Stats.Screening.protocolKL_eq_sum_expectedPulls` |
| Theorem 1b: Kaufmann–Cappé–Garivier adaptive transportation lemma | `Solved.Stats.Screening.adaptive_transportation_lemma` |
| Symmetric binary KL $\mathrm{symKL}(\varepsilon) = (1 - 2\varepsilon)\ln((1 - \varepsilon)/\varepsilon)$ and monotonicity of $\mathrm{kl}(a \| b)$ | `symKL`, `Solved.Stats.Screening.symKL_le_binKL_of_errors` |
| Theorem 2: adaptive single-arm screening lower bound $\mathrm{symKL}(\delta) \le \mathbb{E}_\nu^\pi[N_i]\,\mathrm{KL}(\nu_i \| \nu'_i)$ | `Solved.Stats.Screening.adaptive_arm_pulls_lower` |
| Theorem 3.1: antitone monotonicity and convexity of $\mathrm{symKL}$ on $(0, \tfrac{1}{2}]$ via $\mathrm{symKL}''(\varepsilon) = 1/(\varepsilon(1-\varepsilon))^2$ | `Solved.Stats.Screening.symKL_antitone_and_convex` |
| Theorem 3.2: product-separable simultaneous-FWER lower bound $(N/d)\,\mathrm{symKL}(1 - (1-\delta)^{1/N}) \le \sum_i m_i$ | `Solved.Stats.Screening.product_separable_fwer_lower` |
| Theorem 4.1: matching one-sided sub-Gaussian sufficient equal allocation $n \ge (8\sigma^2/\Delta^2)\ln(N/\delta)$ | `Solved.Stats.Screening.sufficient_equal_allocation` |
| Theorem 4.2: sharp comparison bounds $\delta/N \le 1 - (1-\delta)^{1/N} \le -\ln(1-\delta)/N$ and $\mathrm{symKL}(\varepsilon^\ast) < \ln(N/\delta)$ | `Solved.Stats.Screening.symKL_star_lt_log_ratio` |

Every registered theorem is checked by `#guard_msgs` in
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) to depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit`, or
`native_decide`.

**Outside this formalization.** Continuous-outcome Gaussian density KL evaluation
$\mathrm{KL}(\mathcal{N}(\mu_1, \sigma^2) \| \mathcal{N}(\mu_2, \sigma^2)) = (\mu_1 - \mu_2)^2/(2\sigma^2)$
and the Gaussian Chernoff tail $\mathbb{P}(\bar{X} - \mu \ge t) \le e^{-nt^2/(2\sigma^2)}$ are
passed as hypotheses to Theorems 2–4; Theorem 1 is proved for arbitrary finite-outcome adaptive
protocols. Decimal table values are verified in Python.
