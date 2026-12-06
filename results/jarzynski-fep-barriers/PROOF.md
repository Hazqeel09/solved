# Free-Energy Perturbation, Bennett Acceptance Ratio, Estimator Bias, Alchemical Staging, and a Finite-State Jarzynski Equality

**Status:** proof-draft (Lean-checked; independent mathematical review pending). Every result below
is known in the literature except where marked; the entry is a formalization and a set of explicit
negative results.

## Setting

* `X` is a finite non-empty set, `β > 0`, `U_0, U_1 : X → ℝ`, `ΔU = U_1 − U_0`,
  `P_k(x) = e^{−βU_k(x)}/Z_k`, `F_k = −β⁻¹ ln Z_k`, `ΔF = F_1 − F_0`.
* `O_BAR(p,q) = Σ_x 2p(x)q(x)/(p(x)+q(x))`. For a positive bridge `w`,
  `V(p,q;w) = (Σ_x w² q (p+q)/p) / (Σ_x w q)² − 2` (an algebraic definition).
  *Interpretation, not formalized:* by the delta method, the asymptotic variance of the estimated
  `ln(Z_1/Z_0)` from `n` samples of each ensemble with bridge `w` is `V(p,q;w)/n`, and of the
  one-sided FEP estimator with `n` samples from `p` is `χ²(q‖p)/n`.
* `Bias_N(p,Y) = −Σ_{x∈X^N} p^{⊗N}(x) ln((1/N)Σ_i Y(x_i))`.
* **Protocol (modelling assumptions).** Hamiltonians `U_t : X → ℝ` (`t = 0..n`), stochastic kernels
  `K_t` (`t = 1..n`) such that each `K_t` leaves the Boltzmann law `π_t ∝ e^{−βU_t}` invariant. The
  initial state is `π_0`-distributed; for `t = 0..n−1` the Hamiltonian is switched `U_t → U_{t+1}`
  with the state frozen (work `U_{t+1}(x_t) − U_t(x_t)`), then `x_{t+1} ~ K_{t+1}(x_t, ·)`. The path
  law is `π_0(x_0) Π_t K_{t+1}(x_t, x_{t+1})` and `W = Σ_t (U_{t+1}(x_t) − U_t(x_t))`. These are
  hypotheses of Theorems 8–10; the invariance of `π_t` under `K_t` is assumed, not derived.

## Results

1. **(Zwanzig 1954; Jarzynski 1997 for the sudden switch)** `E_{P_0}[e^{−βΔU}] = e^{−βΔF}`;
   `β(E_{P_0}ΔU − ΔF) = KL(P_0‖P_1) ≥ 0`, `β(ΔF − E_{P_1}ΔU) = KL(P_1‖P_0) ≥ 0`;
   `E_{P_1}ΔU ≤ ΔF ≤ E_{P_0}ΔU`. `Solved.Physics.Jarzynski.zwanzig_fep_identity`.
2. **(Bennett 1976)** `P_0(x)/P_1(x) = e^{β(ΔU(x)−ΔF)}` (the equilibrium identity underlying
   Crooks' relation, not the nonequilibrium Crooks theorem) and, for every positive `w`,
   `e^{−βΔF} = E_{P_0}[w e^{−βΔU}] / E_{P_1}[w]`.
   `Solved.Physics.Jarzynski.boltzmann_ratio_bridge_identity`.
3. **(Bennett 1976)** `R(C) = E_{P_0}f(β(ΔU−C)) − E_{P_1}f(β(C−ΔU))`, `f(u) = 1/(1+e^u)`, is
   strictly increasing with unique root `C = ΔF`. `Solved.Physics.Jarzynski.bar_root_unique`.
4. **(Bennett 1976, Cauchy–Schwarz)** for positive `p,q` and all positive `w`,
   `V(p,q;w) ≥ 2/O_BAR − 2`, with equality at `w = p/(p+q)`.
   `Solved.Physics.Jarzynski.bar_bridge_optimal`. (Attainment is proved; uniqueness of the
   minimizing `w` up to scaling is not claimed.)
5. **(sandwich; per-ensemble-size comparison)** for positive probability vectors `p,q`:
   `1 − TV ≤ O_BAR ≤ Bhattacharyya ≤ 1` and `0 ≤ 2/O_BAR − 2 ≤ min(χ²(q‖p), χ²(p‖q))`.
   `Solved.Physics.Jarzynski.bar_overlap_chi2_sandwich`. In the delta-method reading this compares
   BAR with `n` samples from each ensemble (`2n` in total) with FEP using `n` samples. **It is not a
   statement at equal sampling budget.**
6. **(negative result)** At an equal total budget `N` (BAR with `N/2` per ensemble has factor
   `2(2/O_BAR−2)/N`; FEP from `p` has `χ²(q‖p)/N`), "BAR dominates FEP" is false:
   for `p=(1/2,1/2)`, `q=(9/10,1/10)`: `O_BAR = 17/21`, `2/O_BAR−2 = 8/17`, `χ²(q‖p) = 16/25`
   and `16/25 < 2·(8/17) = 16/17`. `Solved.Physics.Jarzynski.bar_equal_budget_counterexample`.
   (The Python tests show that equal-budget failures and non-failures both occur among random small examples.)
7. **(estimator bias; Gore–Ritort–Bustamante 2003, Jensen)** `Y > 0`, `E_p Y = 1`, `N ≥ 1`:
   `Bias_N(p,Y) ≥ 0`; `Bias_1(p,q/p) = KL(p‖q)`; and for every positive `Y`,
   `Bias_{N+1}(p,Y) ≤ Bias_N(p,Y)`. `jarzynski_bias_nonneg`, `jarzynski_bias_one_sample`,
   `jarzynski_bias_monotone`. (The monotone decay is a standard exchangeability/Jensen fact, cf. Burda–Grosse–Salakhutdinov 2016, Theorem 1 (importance-weighted bounds increase with the number of samples); no
   novelty is claimed.)
8. **(thermodynamic integration, Kirkwood 1935; alchemical staging)** along `U_λ = U_0 + λΔU`:
   `F'(λ) = E_{P_λ}ΔU`, `F''(λ) = −β Var_{P_λ}(ΔU) ≤ 0`, `F(1)−F(0) = ∫_0^1 E_{P_λ}ΔU dλ`;
   if `Var_{P_λ}(βΔU) ≤ V` on `[λ_1,λ_2]` then `KL(P_{λ_2}‖P_{λ_1}) ≤ V(λ_2−λ_1)²/2`; and for step
   widths real `δ_k` with `Σδ_k = 1`, the **surrogate** `(V/2)Σδ_k² ≥ V/(2M)` with equality
   iff `δ_k = 1/M` for all `k` (for `V > 0`). `Solved.Physics.Jarzynski.alchemical_ti_and_staging`.
   This is optimality and uniqueness of uniform spacing **for the surrogate bound only**; it is not
   shown that uniform spacing minimizes the true total KL.
9. **(Jarzynski 1997 PRE, Crooks 1998; finite-state discrete-time version)** under the protocol
   assumptions, `Σ_paths P(path) = 1` and `E[e^{−βW}] = Z_n/Z_0 = e^{−βΔF}` with
   `ΔF = F(U_n) − F(U_0)`. `pathProb_sum_eq_one`, `jarzynski_equality_markov_protocol`,
   `jarzynski_equality_free_energy`.
10. **(second law, Jensen)** same assumptions and `K_t ≥ 0`: `ΔF ≤ E[W]`.
    `second_law_markov_protocol`.
11. **(estimator bias on protocol runs)** with `Y = e^{−β(W−ΔF)}` (`E Y = 1` by 9), the
    dimensionless bias of the exponential estimator from `N ≥ 1` independent runs is `≥ 0`.
    `jarzynski_estimator_bias_nonneg`.

(Full Lean names for 9–11 are in `Solved.Physics.Jarzynski.*`.)

## Proofs

1. Direct computation: `E_{P_0}e^{−βΔU} = Σ e^{−βU_1}/Z_0 = Z_1/Z_0 = e^{−βΔF}`; the KL identities
   follow from `ln(P_0/P_1) = β(ΔU − ΔF)`; non-negativity is Gibbs' inequality.
2. `P_0/P_1 = (e^{−βU_0}/Z_0)/(e^{−βU_1}/Z_1) = e^{βΔU}Z_1/Z_0`. The bridge identity is
   `Σ P_0 w e^{−βΔU} = Σ w e^{−βU_1}/Z_0 = (Z_1/Z_0) Σ P_1 w`.
3. `f` is strictly decreasing, so `R` is strictly increasing; by 2, `P_0 f(β(ΔU−ΔF)) = P_1
   f(β(ΔF−ΔU))` termwise, so `R(ΔF) = 0`.
4. Cauchy–Schwarz with `a = √(pq/(p+q))`, `b = w√(q(p+q)/p)`: `(Σ w q)² ≤ (Σ pq/(p+q))(Σ w² q(p+q)/p)`.
   Equality at `w = p/(p+q)` by substitution.
5. `min(p,q) ≤ 2pq/(p+q) ≤ √(pq) ≤ (p+q)/2`; `V(p,q;1) = χ²(q‖p)`; apply 4 with `w ≡ 1`, and
   symmetry of `O_BAR` for the other direction.
6. Rational arithmetic: `2·(1/2)(9/10)/(7/5) + 2·(1/2)(1/10)/(3/5) = 9/14 + 1/6 = 17/21`.
7. `ln u ≤ u − 1` termwise gives non-negativity. Leave-one-out: the `(N+1)`-sample mean is the average
   of the `N+1` leave-one-out `N`-sample means; the same inequality applied to each, summed, gives
   `(1/(N+1))Σ_k ln Ȳ^{(−k)} ≤ ln Ȳ_{N+1}`; integrate over `p^{⊗(N+1)}` using exchangeability.
8. Finite sums; the derivatives come from `gibbs_fluctuation_dissipation` (Goodhart module); the KL
   bound is the mean value theorem on `s ↦ V s²/2 − KL(P_{λ_1+s}‖P_{λ_1})`. For the surrogate,
   `Σ(δ_k − 1/M)² = Σδ_k² − 1/M` when `Σδ_k = 1`, so `Σδ_k² ≥ 1/M` with equality iff every
   `δ_k = 1/M`.
9. Induction on `n` with an arbitrary test function `g` of the last state:
   `Σ_x P(x) e^{−βW(x)} g(x_n) = Z_0⁻¹ Σ_a e^{−βU_n(a)} g(a)`. The step uses
   `e^{−βU_n}·e^{−β(U_{n+1}−U_n)} = e^{−βU_{n+1}}`, and invariance in the
   form `Σ_c e^{−βU_{n+1}(c)} K_{n+1}(c,a) = e^{−βU_{n+1}(a)}`. Take `g ≡ 1`. (Jarzynski 1997 PRE
   56, 5018; Crooks 1998.) The equality uses invariance only; row sums equal to 1 (stochasticity) are needed only for the
   normalization `Σ P = 1` (same induction), which the second law and the bias statement use.
10. Jensen for `exp` applied to `−βW` under `P`.
11. Apply 7 on the finite set of paths with law `P` and `Y = e^{−β(W−ΔF)}`; `E Y = 1` by 9.

## Novelty and prior work

All of 1–5, 7–11 are established (Zwanzig 1954; Bennett 1976; Kirkwood 1935; Jarzynski 1997;
Crooks 1998; Gore et al. 2003; Shirts–Chodera 2008). The entry claims **known** results: it is a
formalization and a recorded negative result (6). The delta-method variance of BAR versus FEP is
standard (Bennett 1976; Shirts et al. 2003; Shirts–Pande 2005); a literature search on 2026-12-06
(web search on BAR versus unidirectional FEP at equal total sample size) found no direct statement
of the equal-budget comparison, and the search may be incomplete. The counterexample 6 is a
two-line computation, not a research contribution.

## Verification

* Lean: `formal/Formal/Physics/JarzynskiBounds.lean` (Results 1–8) and
  `formal/Formal/Physics/JarzynskiEquality.lean` (Results 9–11).
* Python (`solved/jarzynski_fep.py`, `tests/test_jarzynski_fep.py`): float and exact checks of
  1–4; exact rational brute-force path enumeration for the Jarzynski equality (Metropolis and
  heat-bath kernels), a negative control with a non-invariant kernel, exact equal-budget factors,
  staging-surrogate minimization, and input validation.

## Scope and limitations

* Finite state spaces and discrete-time protocols only; no continuous-time or continuous-state
  Jarzynski equality, and no Crooks fluctuation theorem for the protocol.
* The invariance of `π_t` under `K_t` is an assumption.
* The delta-method variance interpretation of Results 4–6 is not formalized.
* No claim that BAR is or is not better than FEP under any sampling budget beyond the explicit
  inequalities above; no optimal sample allocation is analysed.
* Uniform staging is shown optimal only for the surrogate bound.
