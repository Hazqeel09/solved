# Wyman proton linkage: pH-switch ceilings and single-site trade-offs

**Status:** `proof-draft`, independent review pending. Lean statements are in
`formal/Formal/Biophysics/WymanLinkage.lean`; see Verification.

## Setting

- `k >= 1` is the number of protons that can bind. `P_B(h) = sum_{j=0}^k b_j h^j` and
  `P_U(h) = sum_{j=0}^k u_j h^j` are the proton-binding polynomials of the bound and unbound
  states, with `b_j, u_j >= 0` and at least one positive coefficient in each. `h = [H+] > 0`.
- **Modelling assumption (linked-function equilibrium).** The apparent association constant is
  `K_app(h) = K_0 P_B(h) / P_U(h)` with `K_0 > 0`. This is the standard Wyman linkage setting and is
  taken as the definition, not derived from a structural model.
- `nu_B(h) = (sum_j j b_j h^j) / P_B(h)` is the mean number of bound protons; `Var_B(J)` is the variance
  of `J` under the distribution `p_j proportional to b_j h^j`. Same for `U`.
- For a single independent site (acid dissociation constant `K_U` in the unbound state, `K_B` in the bound
  state), `rho = K_B / K_U`, retention `R(h) = (1 + h/K_B) / (1 + h/K_U)`, and for `0 < h_1 <= h_2` with
  `r = h_2/h_1` the switch is `S = R(h_1) / R(h_2)`. For `k` independent sites `S_tot = prod S_i`,
  `R_tot = prod R_i(h_1)`.
- Motivation only (no claim is made about antibody engineering): histidine-mediated pH-dependent binding
  (Igawa et al. 2010; Strauch, Fleishman and Baker 2014).

## Results

1. (Wyman 1964) For all such `P_B, P_U`, `K_0 > 0` and `x in R`:
   `d/dx ln K_app(e^x) = nu_B(e^x) - nu_U(e^x)`, this lies in `[-k, k]`, and `d/dx nu_B(e^x) = Var_B(J) >= 0`.
   Lean: `Solved.Biophysics.Wyman.wyman_linkage_deriv`.
2. (consequence of 1 by the mean value theorem) For `0 < h_1 <= h_2`:
   `|ln(K_app(h_1)/K_app(h_2))| <= k ln(h_2/h_1)` and `K_app(h_1)/K_app(h_2) <= (h_2/h_1)^k`.
   Lean: `Solved.Biophysics.Wyman.ph_switch_global_ceiling`.
3. (the constant in 2 is a maximum; elementary) For every `k >= 1` and `0 < h_1, h_2`, the monomial model `K_0 = 1`, `P_B = 1`, `P_U = h^k` (`b = e_0`, `u = e_k`,
   admissible: nonnegative coefficients, one positive each) has `K_app(h) = h^{-k}` and `K_app(h_1)/K_app(h_2) = (h_2/h_1)^k` exactly. So the ceiling in 2 is attained, and
   `max` over the model class equals `(h_2/h_1)^k`. Lean: `Solved.Biophysics.Wyman.ph_switch_global_ceiling_attained`.
   (3') The family `P_U = 1 + A h^k` (positive constant term) approaches but never reaches it: for `0 < h_1 < h_2` and `eps > 0` there is `A > 0` such that `P_B = 1`, `P_U = 1 + A h^k` has
   ratio in `((h_2/h_1)^k - eps, (h_2/h_1)^k)`. Lean: `Solved.Biophysics.Wyman.ph_switch_global_ceiling_supremum`.
4. (single-site optimum; elementary calculus) For `rho >= 1`, `0 < h_1 < h_2`, `K_U > 0`:
   `opt - S(K_U, rho K_U) = (rho-1)(h_2-h_1)(sqrt(rho) K_U - sqrt(h_1 h_2))^2 / ((sqrt(h_2)+sqrt(rho h_1))^2 (K_U+h_1)(rho K_U+h_2))`
   with `opt = ((sqrt h_1 + sqrt(rho h_2)) / (sqrt h_2 + sqrt(rho h_1)))^2`. So `S <= opt`; for `rho > 1`, equality
   holds iff `K_U = sqrt(h_1 h_2 / rho)`, and `opt < min(h_2/h_1, rho)`.
   Lean: `Solved.Biophysics.Wyman.single_site_optimal_pka_ceiling`.
5. (single-site inequality with explicit deficit) For `0 < K_U <= K_B`, `0 < h_1 <= h_2`, `u = h_1/K_U`, `v = h_1/K_B`:
   `(r - (r-1)R(h_1)) - S = r(r-1) v (u-v) / ((1+u)(1+rv)) >= 0`, so `S + (r-1) R(h_1) <= r`.
   Lean: `Solved.Biophysics.Wyman.ph_switch_affinity_inequality`.
6. (`k` independent sites, from 5 and AM-GM) `S_tot^(1/k) + (r-1) R_tot^(1/k) <= r`.
   Lean: `Solved.Biophysics.Wyman.multisite_ph_affinity_inequality`.
7. (elementary algebra, no deeper content) For a monoprotic weak base with `K_a, S_0 > 0`, `f_0(h) = K_a/(K_a+h)`,
   `S_tot(h) = S_0 (1 + h/K_a)`: `(S_tot(h_1)/S_0) f_0(h_1) = 1`, `1 <= S_tot(h_2)/S_tot(h_1) <= h_2/h_1` and
   `(S_tot(h_2)/S_tot(h_1)) (f_0(h_2)/f_0(h_1)) = 1`.
   Lean: `Solved.Biophysics.Wyman.weak_base_solubility_identities`.
   (Renamed from `solubility_permeability_law`; it is an identity, not a law about permeability.)

## Proofs

1. `ln K_app(e^x) = ln K_0 + ln P_B(e^x) - ln P_U(e^x)`. For `G(x) = ln P(e^x)` with positive coefficients,
   `G'(x) = sum j c_j e^{jx} / P = nu`, and `G''(x) = sum j^2 p_j - nu^2 = Var(J) >= 0` because the derivative of
   `p_j(x) proportional to c_j e^{jx}` is `p_j (j - nu)`. Since `0 <= nu <= k`, `|nu_B - nu_U| <= k`.
2. Apply the mean value theorem to `F(x) = ln K_app(e^x)` on `[ln h_1, ln h_2]` with `|F'| <= k`; exponentiate.
3. Monomial: `P_B = 1`, `P_U = h^k` gives ratio `h_2^k/h_1^k`. For (3'): with `P_B = 1`, `P_U = 1 + A h^k`: `K_app(h_1)/K_app(h_2) = (1 + A h_2^k)/(1 + A h_1^k)`. Writing
   `R = (h_2/h_1)^k` we have `R h_1^k = h_2^k`, so `R - ratio = (R-1)/(1 + A h_1^k) > 0`, and with `A = R/(eps h_1^k)`
   this is `< (R-1) eps / R < eps`.
4. `S = (rho K + h_1)(K + h_2) / ((K + h_1)(rho K + h_2))` after clearing denominators. The stated remainder is a
   rational-function identity (checked symbolically in Lean by `field_simp`/`ring`); its right-hand side is `>= 0`
   and vanishes iff `rho = 1`, `h_1 = h_2`, or `sqrt(rho) K_U = sqrt(h_1 h_2)`. The caps follow from
   `opt < h_2/h_1` and `opt < rho` for `rho > 1` by direct algebra.
5. Clear denominators; the numerator factors as `r(r-1) v (u-v)`, nonnegative for `K_U <= K_B`.
6. Apply 5 to each site, average, and use `(prod x_i)^(1/k) + (prod y_i)^(1/k) <= (1/k) sum (x_i + y_i)`
   for positive `x_i, y_i` (weighted AM-GM applied to each product).
7. Direct computation.

## Novelty and prior work

- Results 1 and 2 are classical consequences of Wyman's linkage theory (Wyman 1964; see also Wyman and Gill,
  *Binding and Linkage*, University Science Books, 1990, not checked here).
- Results 1 and 2 are classical: Wyman 1964, and the consequence that the maximum slope of `d log K / d pH` equals the number of sites is stated in the histidine-scanning literature (Murtaugh et al. 2011, DOI 10.1002/pro.696, found by web search; only the search snippet was read). Result 3 follows from that fact plus the monomial model and is not claimed as new.
- Results 4 to 7 are elementary calculus and algebra. Search record (2026-12-06): web queries "pH switch binding affinity ratio upper bound number of protonation sites Wyman linkage" (found Murtaugh et al.) and "theoretical limit on histidine pH-switch ratios" (nothing relevant; a further related query was refused by the search tool); Mathlib was grepped (nothing). arXiv and GitHub were not searched for this entry, so no claim of novelty is made.
- Novelty is recorded as `known`: results 1 to 3 are established; 4 to 7 are elementary re-derivations with no priority claim.
- Previous versions called the Pareto inequality an "exact conservation law"; 5 and 6 are inequalities (theorems renamed `ph_switch_affinity_inequality`, `multisite_ph_affinity_inequality`). No antibody
  engineering or "recycling antibody" claim is made.

## Verification

- Lean: `formal/Formal/Biophysics/WymanLinkage.lean` (theorems above).
- Python (`tests/test_wyman_linkage.py`): brute-force sum over all `2^k` protonation microstates against the
  expanded product polynomial; the global ceiling on 200 random exact coupled polynomials; the monomial model attaining the bound exactly, the cooperative family
  gap `(r^k-1)/(1+A h_1^k)` and the Lean choice of `A`; a dense exact grid scan against the single-site optimum;
  the deficit identity of result 5 at random exact points; input validation.

## Scope and limitations

- Equilibrium thermodynamics of polynomial binding models only; no kinetics, no structure, no pKa prediction.
- Results 3 and 4 concern the model class; they do not show that any real protein can attain the bound. The monomial model has an unphysical zero constant term.
- Result 6 is an inequality; its sharpness is not claimed.
- The weak-base identities (7) carry no content beyond algebra.
