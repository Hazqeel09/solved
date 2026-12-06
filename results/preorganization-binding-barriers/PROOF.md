# Conformational pre-organization, rigidification, and conformational-selection kinetics

**Status:** `proof-draft`, independent review pending. All results here are re-derivations of known facts
(see Novelty and prior work); the contribution is the explicit, machine-checked statements.

## Setting

- `alpha` is a finite nonempty set of conformations, `E_0 : alpha -> R` the unbound energy, `V : alpha -> R` the
  binding interaction, `beta > 0`. `P_0 propto exp(-beta E_0)`, `P_1 propto exp(-beta (E_0 + V))`,
  `F(E) = -beta^{-1} ln sum exp(-beta E)`, `Delta F_bind = F(E_0 + V) - F(E_0)`. `KL` is the Kullback-Leibler
  divergence, `H` the Shannon entropy.
- For a nonempty `A subset alpha`: `p_A = P_0(A)`, `q_A = P_1(A)`; the restricted binding free energy is
  `Delta F_bind(A) = -beta^{-1} ln(Z_1(A)/Z_0(A))` (sums over `A` only). `P_0^A = P_0(.)/p_A` on `A`.
- **Conformational-selection (CS) kinetics.** Three states `E_1 <-> E_2 <-> E_2 L` with rates `k_1` (`E_1 -> E_2`),
  `k_{-1}`, `k_on c` (`E_2 -> E_2 L` at ligand concentration `c >= 0`) and `k_off`, all rates positive. `Q` is the
  explicit rate matrix. `Sigma = k_1 + k_{-1} + k_on c + k_off`, `Delta = k_1 k_on c + (k_1 + k_{-1}) k_off`,
  `k_obs(c) = (Sigma - sqrt(Sigma^2 - 4 Delta))/2`.
- **Modelling assumption (series-pathway ratio).** For result 4, the CS pathway rate is
  `k_1 k_on2 c/(k_1 + k_on2 c)` and the induced-fit (IF) pathway rate is `k_on1 c k_2*/(k_2* + k_on1 c)` (two
  irreversible steps in series). This is a simplified model chosen here; it is not the full steady-state flux
  expression of Hammes, Chang and Oas (2009).

## Results

1. (Gibbs variational identity; strain and entropy decomposition as discussed in Mobley and Dill 2009, Structure 17, 489-498, section numbers not checked) With `P_0, P_1` as above:
   `Delta F_bind = E_{P_1}[V] + beta^{-1} KL(P_1 || P_0)`; `beta^{-1} KL(P_1 || P_0) = (E_{P_1}[E_0] - E_{P_0}[E_0]) + beta^{-1}(H(P_0) - H(P_1))`;
   `KL >= 0`. Lean: `Solved.Biophysics.Preorg.reorganization_kl_decomp`.
2. (elementary; restriction of a partition function) For `p_A, q_A > 0`: `Delta F_bind(A) - Delta F_bind = beta^{-1} ln(p_A/q_A)`
   (so restriction lowers the binding free energy iff `p_A < q_A`, raises it iff `q_A < p_A`); if `P_1` is supported on `A`:
   `KL(P_1 || P_0) = ln(1/p_A) + KL(P_1 || P_0^A)`; if `p_A, q_A < 1`: `binKL(q_A || p_A) <= KL(P_1 || P_0)`
   (data-processing inequality). Lean: `Solved.Biophysics.Preorg.rigidification_gain_and_penalty`.
3. (a) (characteristic polynomial of `-Q`, whose eigenvalues are the relaxation rates) `det(lambda I + Q) = lambda (lambda^2 - Sigma lambda + Delta)`.
   Lean: `Solved.Biophysics.Preorg.cs_generator_charpoly`.
   (b) For `k_{-1}, k_on >= 0`, `c >= 0`, `k_obs(c)` is a root of `lambda^2 - Sigma lambda + Delta` and the smaller one.
   Lean: `Solved.Biophysics.Preorg.csSlowRate_isRoot`.
   (c) (Vogt and Di Cera 2012: sign of `d k_obs/d[L]` in CS depends on `k_off` versus the isomerization rate) For
   `k_{-1}, k_on > 0`: if `k_off = k_1` then `k_obs(c) = k_1` for all `c >= 0`; if `k_off < k_1` then `k_obs` is strictly increasing
   on `[0, infinity)` with `k_off <= k_obs(c) < k_1`; if `k_1 < k_off` then `k_obs` is strictly decreasing with `k_obs > k_1`.
   Lean: `Solved.Biophysics.Preorg.cs_relaxation_tricotomy`.
4. (elementary, in the series-pathway model above) With `k_on1 < k_on2` and `k_1 < k_2*`, `R(c) = J_CS/J_IF`
   equals 1 exactly at `c* = k_1 k_2* (k_on2 - k_on1)/(k_on1 k_on2 (k_2* - k_1)) > 0`, `R > 1` on `(0, c*)` and `R < 1` for `c > c*`.
   Lean: `Solved.Biophysics.Preorg.series_pathway_ratio_crossover`. (Renamed from `cs_if_flux_crossover_law`.)
5. (thermodynamic-integration bound; Kirkwood) If `Var_{P_lambda}(V) <= sigma_V^2` for all `lambda in [0,1]` where
   `P_lambda propto P_0 exp(-beta lambda V)`, then `beta^{-1} KL(P_1 || P_0) <= beta sigma_V^2/2`.
   Lean: `Solved.Biophysics.Preorg.reorganization_variance_ceiling`.

## Proofs

1. Expand `ln P_1 - ln P_0 = -beta V + ln(Z_0/Z_1)`; then `KL(P_1||P_0) = -beta E_{P_1}[V] + beta Delta F_bind`. The strain-entropy form
   follows from `KL = -H(P_1) + beta E_{P_1}[E_0] + ln Z_0` and the same for `P_0`. `KL >= 0` is Gibbs' inequality.
2. `Z_1(A) = q_A Z_1`, `Z_0(A) = p_A Z_0`, so `Delta F_bind(A) = Delta F_bind - beta^{-1} ln(q_A/p_A)`. If `P_1` lives on `A`,
   `ln(P_1/P_0) = ln(1/p_A) + ln(P_1/P_0^A)` pointwise. The binary bound is the data-processing inequality for the map
   `x -> 1_A(x)`.
3. (a) cofactor expansion along the first row (checked by `ring`). (b) The discriminant is
   `(k_1 + k_{-1} - k_on c - k_off)^2 + 4 k_{-1} k_on c >= 0`, so both roots are real, and the minus sign gives the smaller. (c) With
   `u(c) = k_{-1} - k_1 + k_on c + k_off` and `D = 4 k_{-1}(k_off - k_1)`, `Sigma^2 - 4 Delta = u^2 - D`, and
   `k_obs = k_1 + D/(2(u + sqrt(u^2 - D)))`. The sign of `D` fixes the monotonicity because `u + sqrt(u^2 - D)` is positive and increasing in `c`.
4. `k_1 k_on2 (k_2* + k_on1 c) - k_2* k_on1 (k_1 + k_on2 c) = k_on1 k_on2 (k_2* - k_1)(c* - c)`; divide by the positive denominator.
5. Along `lambda`, `d/dlambda (-beta^{-1} ln Z(lambda))` equals `E_{P_lambda}[V]` and its derivative is `-beta Var_{P_lambda}(V)`;
   integrating twice (by parts) gives `KL(P_1||P_0) = beta^2 int_0^1 lambda Var_{P_lambda}(V) d lambda <= beta^2 sigma_V^2 / 2` (the weight `1 - lambda` would give `KL(P_0||P_1)`).

## Novelty and prior work

- Result 1: classical (Gibbs; Mobley and Dill 2009). Result 2: elementary consequence of the partition-function restriction.
- Result 3(c): proved in essence by Vogt and Di Cera (Biochemistry 2012, 51, 5894-5902, DOI 10.1021/bi3006913; the abstract states the dependence on `k_off` versus the isomerization rate, theorem numbers not checked): they show that `k_obs` decreases or increases with
  ligand concentration in conformational selection depending on `k_off` relative to the isomerization rate. This entry restates it in the
  three-state notation and checks it in Lean; it is not new.
- Result 4: Hammes, Chang and Oas (PNAS 2009, 106, 13737-13741; abstract read, equation numbers not checked) show that the dominant pathway switches from CS at low ligand to IF at high ligand
  using flux; the closed form in the simplified series model is elementary.
- Result 5: standard thermodynamic integration (Kirkwood 1935; textbook, no section cited).
- Novelty: `known`. Earlier text calling these "new exact criteria" was unsupported and has been removed. Search record 2026-12-06: Europe PMC
  abstracts of DOI 10.1021/bi3006913 and 10.1073/pnas.0907195106 read; one further web search was not completed.

## Verification

- Lean: `formal/Formal/Biophysics/Preorganization.lean` (imports `Formal.Stats.Divergence`, `Formal.Stats.GoodhartBounds`).
- Python (`tests/test_preorganization.py`): the closed-form `k_obs` against the exact characteristic polynomial of the explicit 3x3 rate matrix
  at random rational parameters; the tricotomy on a rational grid with 50-digit arithmetic; the rigidification shift against 40-digit
  partition-function sums over several subsets; the series-pathway ratio against directly computed pathway rates; a numerical (non-certificate)
  check of result 5; input validation.

## Scope and limitations

- Finite ensembles; no continuous conformational spaces, no solvent or kinetics beyond the three-state scheme.
- The series-pathway ratio is a simplified model and is not the Hammes-Chang-Oas steady-state flux; the Lean theorem does not claim it is.
- No claim is made about rigidification or macrocyclization as a design strategy.
