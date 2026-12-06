# Zero partial correlation along a linear Markov chain, 2x2 precision inverse, and MSA reweighting arithmetic

## Setting

Direct-coupling analysis (DCA) of multiple sequence alignments (Weigt et al. 2009; Morcos et al. 2011; Ekeberg et al. 2013) separates direct couplings from indirect correlations using the inverse of a covariance matrix or a Potts model, after reweighting similar sequences.

**Second-moment model.** Centered square-integrable random variables are vectors in a real inner product space `E`; covariance is the inner product and "uncorrelated" is orthogonality. For `x, y, z in E`:

- residual `resid x z = x - (<x,z>/<z,z>) z` (orthogonal projection removed);
- partial covariance `partialCov x y z = <resid x z, resid y z>`;
- correlation `corr x y = <x,y>/(||x|| ||y||)`;
- partial correlation `partialCorr x y z = corr (resid x z) (resid y z)`.

**Linear chain** `X1 -> X2 -> X3`: `x3 = b x2 + e3`, where the innovation `e3` is uncorrelated with `x1` and with `x2` (`<x1,e3> = <x2,e3> = 0`); `x2 = a x1 + e2` with `<x1,e2> = 0`. No Gaussianity is used by the Lean statements.

Other objects: cluster sizes `1 <= m_i <= M` for `N_eff = sum 1/m_i`; correlation matrix `[[1,r],[r,1]]`, `r^2 < 1`. **Given formulas (not derived here):** the large-sample variance `(1-r^2)^2/N` of a sample correlation, and an **ad hoc counting model** for contact PPV (`T` true contacts, `F0` background false positives, `Ftr` transitive false positives; not from the literature).

## Results

1. (elementary; the reweighting `1/m_i` is the DCA convention) `|I|/M <= sum 1/m_i <= |I|`, with equality `|I|/M` when all `m_i = M` and `|I|` when all `m_i = 1`. `neff_cluster_bounds`.
2. (Anderson 2003, sect. 2.5) For `<z,z> != 0`: `partialCov x y z = <x,y> - <x,z><z,y>/<z,z>`. `partialCov_formula`.
3. **Linear chain.** If `x2 != 0`, `x3 = b x2 + e3` and `e3` is orthogonal to `x2`, then `partialCov x1 x3 x2 = <x1,e3>` exactly (`partialCov_chain`); so if also `e3` is orthogonal to `x1` then `partialCov x1 x3 x2 = 0` and `partialCorr x1 x3 x2 = 0` (`markov_partial_zero`). **What this adds:** the hypothesis `<x1,e3> = 0` is equivalent to the conclusion `partialCov = 0`, so the theorem restates the linear-innovation (wide-sense Markov) assumption in terms of residuals; it does not derive zero partial correlation from a weaker Markov property, which is false in general: for `X2` uniform on `{-1,0,1}` and `X1 = X3 = X2^2` (a Markov chain) the partial covariance is `2/9`. Convention: if a residual is `0` the partial correlation is undefined and Lean's `corr` returns `0` (`0/0 = 0`); the covariance statement is unaffected.
4. Under the same hypotheses with `x1, x2, x3 != 0`: `corr x1 x3 = corr x1 x2 * corr x2 x3`; and if `b != 0`, `<x1,x2> != 0` then `corr x1 x3 != 0`. `markov_corr_factor`. Also `<x1,x2> = a <x1,x1>` for `x2 = a x1 + e2`, `e2 ⟂ x1`. `chain_cov12`.
5. For `r^2 < 1`, `Sigma = [[1,r],[r,1]]` and `Theta = (1-r^2)^{-1} [[1,-r],[-r,1]]`: `Sigma Theta = Theta Sigma = 1`, `Sigma^{-1} = Theta`, `Theta_11 = (Sigma_11 - Sigma_12 Sigma_22^{-1} Sigma_21)^{-1}` (Schur complement), `Theta_12/Theta_11 = -r`, `Theta_11 >= 1`. `schur_precision_id`.
6. Arithmetic on the given variance formula: `v(r,N) > 0`, `v` strictly decreasing in `N`, and `v(r,N) <= eps <=> (1-r^2)^2/eps <= N`. `asym_corr_variance_props`.
7. Arithmetic in the ad hoc PPV model: `T/(T+F0+Ftr) < T/(T+F0)` and the ratio equals `1 + Ftr/(T+F0)`. `transitive_ppv_drop`.

Lean names are in `Formal.Stats.MSACovariation`.

## Proofs

1. Termwise `1/M <= 1/m_i <= 1` for `1 <= m_i <= M`; sum over `|I|` terms.
2. Expand `<x - (<x,z>/<z,z>)z, y - (<y,z>/<z,z>)z>` bilinearly.
3. `<x1,x3> = b<x1,x2>` (since `<x1,e3>=0`), `<x2,x3> = b<x2,x2>` (since `<x2,e3>=0`). By 2: `partialCov = b<x1,x2> - <x1,x2> b <x2,x2>/<x2,x2> = 0`. The partial correlation is `0/(...)=0`.
4. `corr x1 x3 = b<x1,x2>/(||x1|| ||x3||)` and `corr x1 x2 corr x2 x3 = <x1,x2> b||x2||^2/(||x1|| ||x2||^2 ||x3||)`; they coincide.
5. Direct matrix multiplication; Mathlib's `Matrix.inv_eq_right_inv`; `1 - r^2 in (0,1]`.
6, 7. Clearing positive denominators.

## Novelty and prior work

Known. The vanishing partial correlation along a *linear* (or Gaussian) Markov chain, the partial covariance formula and the inverse of a 2x2 correlation matrix are textbook (Anderson 2003; for the Gaussian case, a zero precision entry is equivalent to conditional independence, Lauritzen 1996: **cited, not formalized**). DCA uses precision/coupling matrices for exactly this reason (Weigt et al. 2009; Morcos et al. 2011; Ekeberg et al. 2013; Baldassi et al. 2014 for Gaussian modelling). The leading large-sample variance `(1-r^2)^2/N` of a sample correlation is due to Pearson & Filon 1898 (exact distribution: Fisher 1915; see Anderson 2003, ch. 4). Results 1, 6, 7 are elementary arithmetic; 7 is only a toy model. Nothing here is claimed as new.

Search record (2026-12-06): repository grep for partial correlation (this module only); Mathlib has no partial-correlation development found by grep; web search for Lean formalizations of these items found nothing. The search may be incomplete.

## Verification

`formal/Formal/Stats/MSACovariation.lean`. `tests/test_msa_covariation.py` builds the chain covariance from the structural equations (`L D L^T`) in exact rationals, inverts it by Gauss–Jordan and checks that the `(1,3)` precision entry and the partial covariance vanish, that the correlation factorization holds, and that a non-chain covariance gives nonzero values; reweighting is computed from random sequences; the 2x2 precision is compared with the general inverse; the PPV model is checked by counting a ranked list; a seeded Monte Carlo run is a non-certificate sanity check of the variance formula.

## Scope and limitations

- Zero partial correlation is a second-moment statement; the equivalence with conditional independence needs Gaussianity (not formalized).
- Converse: for the linear structure of Result 3, `partialCov = 0` holds iff `<x1,e3> = 0` (`partialCov_chain`), so the equivalence is trivial; zero partial correlation does not imply a Markov chain in general, and not every Markov chain has zero partial correlation (counterexample in Result 3).
- The variance formula is asymptotic and given; the PPV model is ad hoc; no statement about real alignments or contact-prediction accuracy is made.
