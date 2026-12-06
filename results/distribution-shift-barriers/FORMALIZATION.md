# Formalization: distribution-shift-barriers

- Lean module: [`formal/Formal/Stats/DistributionShift.lean`](../../formal/Formal/Stats/DistributionShift.lean),
  namespace `Solved.Stats.Shift` (imports `Formal.Stats.Divergence` and `Formal.Stats.GoodhartBounds`).
- Toolchain: Lean 4.34.1 with Mathlib (pinned in `formal/lake-manifest.json`).
- Status: `complete` for Results 1-9 of PROOF.md.

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Solved.Stats.Shift.tv_risk_shift_envelope` | `p, q` sum to 1, `a <= b`: the TV bound for all `l in [a,b]`, and the two-level loss attains equality |
| 2 | `Solved.Stats.Shift.iw_variance_explosion` | `p > 0`, `q >= 0`: unbiasedness, second moment, variance decomposition, lower bounds for `0 <= c <= l`, `Var_p(w) = chi2` |
| 3(a)-(c) | `Solved.Stats.Shift.tv_domain_adapt_bound` | `p, q >= 0` sum 1; hypotheses valued in `[0,1]` for (a), (b); (c) for every real `h`, with the attaining `hOpt`. Renamed from `ben_david_domain_adapt_bound` |
| 3(d) | `Solved.Stats.Shift.covariate_shift_tv_attained` | new; exist `h, f` in `[0,1]` with `absRisk q h f = absRisk p h f + finTV p q` |
| 4 | `Solved.Stats.Shift.ben_david_hdh_bound` | new; `H : Finset (α -> Bool)` nonempty, `p, q >= 0`, `fP, fQ : α -> Bool`, `h, hs in H`: `disagree q h fQ <= disagree p h fP + halfDHH H hne p q + (disagree p hs fP + disagree q hs fQ)`; `halfDHH` is the max over pairs in `H x H` of `abs(disagree q g g' - disagree p g g')` |
| 5 | `Solved.Stats.Shift.wasserstein1_risk_shift` | coupling bound for `L`-Lipschitz loss; explicit coupling with 0-1 cost `TV` |
| 6 | `Solved.Stats.Shift.multi_target_bayes_conflict` | Pythagorean identity, mixture and max floors, shared-marginal pairwise formula |
| 7 | `Solved.Stats.Shift.active_anchoring_chi2_collapse` | cap, equality iff disjoint supports (`lam < 1`), contraction, `(1-lam) chi2` bound |
| 8 | `Solved.Stats.Shift.clipped_iw_bias_variance_tradeoff` | `p > 0`, `0 <= l <= B`, `M > 0`: bias bounds and variance cap |
| 9 | `Solved.Stats.Shift.shift_envelope_hierarchy` | `p > 0`: the TV/Pinsker chain and the variance/Popoviciu chain |

Definitions: `absRisk`, `disagree`, `halfDHH`, `mixDist`, `pooledMarginal`, `consensusTarget`,
`multiTargetConflict`. Supporting theorems used from other modules: `finKL`, `finTV`,
`two_mul_finTV_sq_le_finKL`, `chi2_ess_goodhart_rescue`, `popoviciu_var_bound`.

## Modelling assumptions taken as hypotheses

- Result 4: labelling functions `fP`, `fQ` are deterministic `Bool`-valued functions; the class
  `H` is a finite nonempty `Finset`.
- All distributions are finite probability vectors given as hypotheses (nonnegativity and sum 1);
  positivity of `p` is a hypothesis in Results 2, 7(d), 8, 9.

## Not formalized

- The empirical (sample-based) version of the Ben-David bound and any VC/Rademacher term.
- Randomized labels; tightness of `d_HΔH`.
- The MSE-optimal clipping threshold `M*(n)` and any n-sample MSE ceiling (Python only,
  heuristic, no proof).
- Optimality statements about Result 8 (no attainment proved).

## Trust

Kernel-checked Lean. Axiom audit: generated file
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
