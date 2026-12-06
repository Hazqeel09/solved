# Combination pharmacology and resistance bounds: Bliss versus Loewe, escape probabilities, sharp-peak quasispecies, log-sum-exp potency, Hill windows

**Status:** `proof-draft`, independent review pending. Most results are elementary or classical; the contribution
is the explicit machine-checked statements. No therapeutic or clinical claim is made.

## Setting

- Hill curve `E(d; h) = d^h/(1 + d^h)` for normalized dose `d = dose/IC50 > 0`, `h > 0`. For two drugs with the same slope and unit IC50:
  Bliss effect `E_Bliss(a,b) = 1 - 1/((1+a^h)(1+b^h))`, Loewe effect `E_Loewe(a,b) = 1 - 1/(1+(a+b)^h)` (the solution `E` of the isobole equation
  `a/D(E) + b/D(E) = 1`, `D(E) = (E/(1-E))^{1/h}`).
- Population of `N` independent lineages. Per-lineage escape probability under `k` orthogonal drugs: `p_orth = mu^k`, `mu in (0,1)`. With a
  shared cross-resistance mutation class of probability `rho mu`, `rho in (0,1]`: `p_cross = 1 - (1 - rho mu)(1 - mu^k)`. `P_esc(N,p) = 1 - (1-p)^N`.
- **Sharp-peak quasispecies (modelling assumption).** Master sequence of length `L` with fitness `sigma > 1`, all other sequences fitness 1, per-site copying
  fidelity `q in (0,1)`, `Q = q^L`. The master fraction `x in [0,1]` obeys the replicator equation with back-mutation into the master neglected:
  `dx/dt = x (sigma Q - phi(x))`, `phi(x) = 1 + (sigma - 1) x` the mean fitness. This is the standard sharp-peak approximation behind Eigen's error threshold (Eigen 1971; Eigen and Schuster 1977; section numbers not checked).
  With back-mutation (the full model) the master fraction is positive for every `q`, so there is no sharp threshold at finite `L`.
- Variant potency: weights `w_j > 0`, `sum w_j = 1`, scores `s_j`, `beta > 0`, `S_beta(s) = -beta^{-1} ln sum_j w_j exp(-beta s_j)`.
- Therapeutic window: efficacy `E_eff(C) = (C/IC50_eff)^{h_eff}/(1 + (C/IC50_eff)^{h_eff})`, toxicity likewise with `IC50_tox, h_tox`; `eps, delta in (0,1)`.

## Results

1. (elementary) For `a, b, h > 0`: `E_Bliss - E_Loewe = (a^h + b^h + (ab)^h - (a+b)^h)/((1+a^h)(1+b^h)(1+(a+b)^h))`; for `0 < h <= 1`, `E_Bliss > E_Loewe` everywhere; for `h > 1`, along each ray
   `(lambda, lambda t)`, `lambda* = ((1+t)^h - 1 - t^h)^{1/h}/t` separates `E_Bliss < E_Loewe` (`lambda < lambda*`) from `E_Bliss > E_Loewe` (`lambda > lambda*`); at `h = 2` equality holds iff `ab = 2`.
   Lean: `Formal.Biophysics.DrugResist.bliss_loewe_hill_phase_diag`.
2. (union bound and independence) For `N, k >= 1`, `mu in (0,1)`, `rho in (0,1]`: `P_esc(N, mu^k) <= N mu^k`; `P_esc(N, p_cross) >= 1 - (1 - rho mu)^N >= 1 - exp(-N rho mu)`; `p_cross/p_orth >= rho/mu^{k-1}`.
   Lean: `Formal.Biophysics.DrugResist.cross_resistance_collapse`.
3. (Eigen 1971, derived from the replicator equation in the setting above) For `sigma > 1`, `q in (0,1)`, `L >= 1`, `Q = q^L`, `f(x) = x(sigma Q - 1 - (sigma-1)x)`:
   (i) `sigma Q > 1` iff `L < ln sigma / ln(1/q)`. (ii) If `sigma Q > 1`: `x* = (sigma Q - 1)/(sigma - 1) in (0,1)`; on `[0,1]` the zeros of `f` are exactly `0` and `x*`; `f > 0` on `(0, x*)`, `f < 0` on `(x*, 1]`;
   `f'(x*) = -(sigma Q - 1) < 0` and `f'(0) = sigma Q - 1 > 0`. (iii) If `sigma Q <= 1`: `0` is the only zero of `f` in `[0,1]` and `f < 0` on `(0,1]`.
   Lean: `Formal.Biophysics.DrugResist.eigen_error_threshold`. Together with the one-dimensional sign pattern, this gives that `x*` is the stable root when it exists and that the master fraction decays otherwise.
   Global convergence of trajectories is not formalized.
4. (Gibbs variational principle; Donsker and Varadhan 1975) With `s_{j*} = min_j s_j`: `s_{j*} <= S_beta(s) <= sum_j w_j s_j`; `S_beta(s) <= s_{j*} + beta^{-1} ln(1/w_{j*})`; for every positive probability vector `q`,
   `S_beta(s) <= sum_j q_j s_j + beta^{-1} KL(q || w)`, with equality for `q*_j = w_j exp(-beta s_j)/sum_k w_k exp(-beta s_k)`.
   Lean: `Formal.Biophysics.DrugResist.broad_spectrum_lse_duality`.
5. (uniqueness of the minimizer in 4) For positive probability `q`, equality `S_beta(s) = sum_j q_j s_j + beta^{-1} KL(q || w)` holds iff `q = q*`.
   Lean: `Formal.Biophysics.DrugResist.broad_spectrum_lse_minimizer_unique`.
6. (elementary) A concentration `C > 0` with `E_eff(C) >= 1 - eps` and `E_tox(C) <= delta` exists iff `IC50_tox/IC50_eff >= ((1-eps)/eps)^{1/h_eff} ((1-delta)/delta)^{1/h_tox}`.
   Lean: `Formal.Biophysics.DrugResist.therapeutic_window_hill_law`.

## Proofs

1. `E_Bliss - E_Loewe` is `1/(1+(a+b)^h) - 1/((1+a^h)(1+b^h))`; combine fractions. For `h <= 1`, `(a+b)^h <= a^h + b^h` (subadditivity of `x^h`) gives positivity of the numerator `a^h + b^h + (ab)^h - (a+b)^h`; for `h > 1`, along `(lambda, lambda t)` the numerator equals
   `lambda^h(1 + t^h - (1+t)^h) + lambda^{2h} t^h`, which changes sign exactly at `lambda*`. At `h = 2` the numerator is `a^2 + b^2 + a^2 b^2 - (a+b)^2 = ab(ab - 2)`.
2. Union bound; `1 - (1-p)^N` is increasing in `p` and `p_cross >= rho mu`; `1 - x <= e^{-x}`; `p_cross = rho mu + mu^k(1 - rho mu) >= rho mu`.
3. `f(x) = (sigma - 1) x (x* - x)` after expanding. (i): take logarithms of `sigma q^L > 1`. Fixed points and signs are read off the factorization; the derivatives are computed from `f`.
4. Gibbs gap identity: with `Z = sum w_j e^{-beta s_j}`, `sum_j q_j s_j + beta^{-1} KL(q||w) - S_beta(s) = beta^{-1} KL(q||q*)` (expand `ln(q/q*) = ln(q/w) + beta s + ln Z`). `KL >= 0` gives the variational inequality; `q = w` gives `S <= sum w s`.
   `Z <= e^{-beta s_{j*}}` gives `s_{j*} <= S`; the single term `w_{j*} e^{-beta s_{j*}} <= Z` gives the last bound.
5. By the gap identity equality means `KL(q||q*) = 0`; with positive probability vectors this forces `q = q*` (termwise `q ln(q/p) - q + p >= 0` with equality iff `q = p`).
6. `E_eff >= 1-eps` iff `C >= IC50_eff ((1-eps)/eps)^{1/h_eff}`; `E_tox <= delta` iff `C <= IC50_tox (delta/(1-delta))^{1/h_tox}`; the interval is nonempty iff the stated inequality holds.

## Novelty and prior work

- Bliss 1939 (Ann. Appl. Biol. 26, 585-615) and Loewe 1953 (Arzneimittelforschung 3, 285-290, PubMed 13081480) (null models; page-level citations not checked); the comparison of Bliss and Loewe for Hill curves with equal slopes is standard in the synergy literature (e.g. the MuSyC framework of Meyer et al. 2019 discusses the two null models). Result 1 is an elementary computation.
- Result 3: Eigen's error threshold (Eigen 1971) in the sharp-peak approximation is classical; the new content of this entry is only the Lean derivation from the replicator equation (replacing an earlier definition-by-cases).
- Result 4: Gibbs variational principle (Donsker-Varadhan 1975 for the exponential-moment formula). Results 2 and 6: elementary.
- Novelty recorded as `known`. The earlier text called the entry "new and sharpened"; this is withdrawn. Search record 2026-12-06: DOI titles of Bliss, Eigen, Meyer et al. and Donsker-Varadhan were verified through Crossref; no wider literature search was completed.
- The earlier docstring promised a "variance-spread floor on escape loss"; it was never proved and has been removed.

## Verification

- Lean: `formal/Formal/Biophysics/DrugResist.lean`; imports `Formal.Stats.Divergence` for `finKL` and its nonnegativity.
- Python (`tests/test_drug_resistance.py`): the closed-form Loewe effect against bisection on the isobole equation; the Bliss minus Loewe identity in 40-digit arithmetic and the `ab = 2` sign rule; the population escape probability against enumeration of all `2^N` lineage outcomes;
  the replicator fixed point, sign pattern and RK4 trajectories started at several points; a float power-iteration oracle for the full Hamming-class quasispecies (with back-mutation) showing the master fraction is at least the neglected-back-mutation value
  and positive beyond the threshold; random-distribution check of the uniqueness of the Gibbs minimizer; a high-precision grid scan of the Hill window; input validation.

## Scope and limitations

- Equilibrium Hill pharmacology and a one-dimensional replicator model; no pharmacokinetics, no pharmacodynamic validation, and no claim about any drug or therapy.
- The Eigen threshold is a statement about the sharp-peak replicator equation without back-mutation; it is not a theorem about the full quasispecies model at finite length.
- Global convergence of replicator trajectories is not formalized (only the fixed points and signs of the vector field).
