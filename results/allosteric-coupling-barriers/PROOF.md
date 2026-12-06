# Allosteric cooperativity and coupling bounds: MWC Hill-slope ceiling, KNF separation, EAM link shift, serial chains

**Status:** `proof-draft`, independent review pending. Lean statements are in
`formal/Formal/Biophysics/Allostery.lean`.

## Setting

- **MWC (Monod, Wyman, Changeux 1965).** `n >= 1` identical sites, `L > 0` allosteric constant, `c > 0` the ratio of T- to R-state
  affinity, `x > 0` reduced ligand concentration. `Z = (1+x)^n + L(1+cx)^n`, `R = (1+x)^n/Z`, `T = 1 - R`,
  `p_R = x/(1+x)`, `p_T = cx/(1+cx)`, `Y = R p_R + T p_T`. The Hill slope is `n_H = x Y'/(Y(1-Y))`. `W = R p_R(1-p_R) + T p_T(1-p_T)`,
  `B = R T (p_R - p_T)^2`.
- **KNF, 2 sites (Koshland, Nemethy, Filmer 1966).** Partition function `1 + 2x + omega x^2`, `omega > 0`.
- **EAM, 4 states (Hilser and Thompson 2007 style).** Two domains `A, B`; weights `(0,0): 1`, `(0,1): K_B`, `(1,0): K_A(1+alpha)`,
  `(1,1): K_A(1+alpha) K_B gamma`; `K_A, K_B, gamma > 0`, effector activity `alpha >= 0`. `P_A, P_B` are the probabilities that A, B are on.
  `linkShift(K, gamma) = K gamma/(1+K gamma) - K/(1+K)`.
- **Serial chain (modelling assumption).** `m` binary domains `s_0, ..., s_m` form a Markov chain in which link `j` has
  `P(s_j=1 | s_{j-1}=1) = K_j gamma_j/(1 + K_j gamma_j)` and `P(s_j=1 | s_{j-1}=0) = K_j/(1 + K_j)`, `gamma_j = exp(J_j)`. That each link has
  the two-domain conditional probabilities of the EAM link, and that the chain is Markov, are assumptions of the model; they are not derived
  from a microscopic model of a protein.

## Results

1. (MWC; the closed-form ceiling was not found in the literature searched, see Novelty) For `n >= 1`, `L, c, x > 0`:
   `n_H = 1 + (n-1) B/(W+B)`, `1 <= n_H`, `n_H <= 1 + (n-1)((1 - sqrt c)/(1 + sqrt c))^2`; for `n >= 2`, `c != 1`: `1 < n_H < n`, and the ceiling is
   attained iff `x = c^{-1/2}` and `L = c^{-n/2}` (for `n = 1` or `c = 1` the ceiling is 1 and `n_H = 1` everywhere, so no such iff holds). Lean: `Formal.Biophysics.Allostery.mwc_hill_ceiling_and_rigidity`.
2. (KNF/MWC contrast; elementary) The 2-site KNF Hill slope is `1 + (omega-1)x/((1+x)(1+omega x))`, with extremum `2 sqrt(omega)/(1+sqrt(omega))`
   at `x = omega^{-1/2}`; for `omega < 1` it is `< 1` everywhere, which no MWC model of any size attains. Lean:
   `Formal.Biophysics.Allostery.knf_mwc_cooperativity_sep`.
3. (EAM link; elementary) `P_B(alpha) - P_B(0) = (P_A(alpha) - P_A(0)) linkShift(K_B, gamma)`, `|P_B(alpha) - P_B(0)| <= |linkShift(K_B, gamma)| <= tanh(|ln gamma|/4)`,
   and for `gamma != 1` the second inequality is an equality iff `K_B = gamma^{-1/2}`. Lean: `Formal.Biophysics.Allostery.eam_coupling_shift_ceiling`.
4. (serial chain, under the modelling assumption above) (a) `P(s_m=1 | s_0=1) - P(s_m=1 | s_0=0) = prod_j linkShift(K_j, gamma_j)`.
   Lean: `Formal.Biophysics.Allostery.chainProb_diff`, `Formal.Biophysics.Allostery.cascade_shift_markov`. (b) For `K_j > 0`: `|prod_j linkShift| <= prod_j tanh(|J_j|/4)`,
   with equality at `K_j = exp(-J_j/2)`. Lean: `Formal.Biophysics.Allostery.cascade_attenuation_bound`.
5. (strict concavity of `ln tanh`) For `m >= 1` and `u_j > 0` with mean `u_bar`: `prod tanh(u_j) <= tanh(u_bar)^m`, with equality iff all `u_j` are equal.
   Consequently, among coupling allocations `J_j` with fixed `sum |J_j|`, the product bound of 4(b) is maximized exactly by the uniform allocation. Lean:
   `Formal.Biophysics.Allostery.cascade_uniform_budget_opt` (inequality), `Formal.Biophysics.Allostery.cascade_uniform_budget_unique` (equality case).

## Proofs

1. Law of total variance for the site occupancy under the R/T mixture gives `W + B` for the variance and `B` for the between-state part, hence the
   decomposition; `1 <= n_H` and `n_H < n` follow from `0 < B/(W+B) < 1`. The ceiling follows from `W (1 - sqrt c)^2 - 4 sqrt c B` being a sum of squares with an
   explicit remainder (machine-checked polynomial identity); the equality case is the vanishing of both squares.
2. Direct differentiation of the KNF saturation; the extremum location and value follow from the sign of the derivative of `(omega-1)x/((1+x)(1+omega x))`, which changes sign at `x = omega^{-1/2}` (see the Lean proof). MWC slopes
   are `>= 1` by 1.
3. Clearing denominators gives the factorization. `|P_A(alpha) - P_A(0)| <= 1`. `linkShift(K, gamma)` has absolute value `<= (sqrt gamma - 1)/(sqrt gamma + 1) = tanh(|ln gamma|/4)`
   with equality iff `K sqrt gamma = 1`.
4. (a) Conditioning on the first state: with link slope `a_1 - a_0`, `P_end(1) - P_end(0)` equals `(a_1 - a_0)` times the same difference for the remaining chain (induction on the link list). (b) From 3, link by link.
5. `ln tanh` has derivative `1/(sinh u cosh u)`, which is strictly decreasing on `(0, infinity)`, so it is strictly concave. Jensen gives the inequality; the equality case of Jensen for strictly concave functions
   (Mathlib `StrictConcaveOn.map_sum_eq_iff_of_pos`) gives the iff.

## Novelty and prior work

- MWC, KNF, EAM models: classical (Monod, Wyman, Changeux 1965; Koshland, Nemethy, Filmer 1966; Hilser and Thompson 2007). That the Hill coefficient is at most the number of sites at equilibrium is known (arXiv 2112.07777, found by web search); Enciso and Ryerson (J. Math. Biol.) show for MWC that the maximal Hill coefficient is at identical sites (located, not read in full).
- Search record (2026-12-06): web queries on closed-form maximal MWC Hill coefficient, on tanh-type EAM coupling bounds and on maximal Hill slope in MWC; an arXiv API query; a GitHub repository search (0 hits); Mathlib grep (none). Sources inspected: abstracts (Europe PMC) of Gruber, Mondal and Horovitz 2019 (DOI 10.1016/j.bpj.2019.10.013, "a general relationship between the Hill coefficient and the MWC parameters") and Rubin and Changeux 1966 (DOI 10.1016/0022-2836(66)90097-0); search snippets for Edelstein 2014 and PMC3898861 (Hill coefficient at half-saturation in terms of `L`, `c`). Wyman and Gill 1990 was not accessed. At the ceiling point `L = c^{-n/2}`, `x = c^{-1/2}` one has `R = T = 1/2`, `Y = 1/2` and `W + B = 1/4`, so the ceiling equals the half-saturation Hill coefficient under the classical symmetry `L c^{n/2} = 1`; the half-saturation Hill coefficient of MWC is therefore the relevant known quantity. I did not find a source stating that this value is the global maximum of `n_H` over all `(x, L)` or its equality case; that absence is not evidence of novelty (full texts were not read).
- Results 2, 3 are elementary; 4(a) is the standard product of two-state Markov slopes (its use for EAM links is a modelling choice); 5 is a Jensen argument.
- The earlier text claimed to "sharpen common informal factor-1/2 heuristics"; no such heuristic was identified, and the claim was removed.
- Novelty recorded as `known`: no priority claim is made for any result; global maximality and the equality case of result 1 are stated without a located source.

## Verification

- Lean: `formal/Formal/Biophysics/Allostery.lean`.
- Python (`tests/test_allostery.py`): MWC and KNF Hill slopes against the symbolic derivative `x Y'/(Y(1-Y))` computed with sympy; the MWC ceiling on an exact grid with its equality
  point; the EAM probabilities against a four-state enumeration; the serial-chain shift against enumeration of all `2^m` state paths; uniqueness of the uniform allocation by brute force over
  integer allocations; input validation.

## Scope and limitations

- Equilibrium models with identical MWC sites; the serial chain is a modelling assumption (Markov, EAM-type links) and says nothing about real proteins.
- "Signal transmission" means the stated conditional-probability shift. The uniform-allocation statement is about the product of per-link ceilings, each achieved only at the poised `K_j`.
