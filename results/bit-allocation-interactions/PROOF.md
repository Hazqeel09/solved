# Interaction-aware certified bounds for mixed-precision bit allocation (quadratic multiple-choice knapsack)

Status: proof draft. AI-assisted (written, machine-checked on finite cases and partly formalized by an AI agent); no independent review yet. Lean: T12-T15 are formalized in `formal/Formal/Stats/BitAllocationInteractions*.lean` (see `FORMALIZATION.md`); the formalization is not independent review of the manuscript. Date of the literature search and of this draft: 2026-12-07.

## 0. Problem and what is claimed

`results/mixed-precision-bit-allocation` (T10) bounds the true loss increase of an allocation by a *separable* majorant `U(x) = sum_i [<g_i, D_i> + gamma_i u_i^2 / 2]`; interactions between layers enter only through the Schur/AM-GM weights `gamma_i`, so the allocation that minimises `U` can be far from the optimum of the loss increase. Here the interaction is kept: the second-order model of the loss increase is a **quadratic multiple-choice knapsack** (QMCKP), and we give certified lower bounds, feasible solutions, a certified gap, and a remainder bound for the true loss.

Claimed: T12-T15 below, each a short proof from standard tools (positive semidefiniteness, tangent-plane inequality for a convex quadratic, Taylor with integral remainder, weak duality). Not claimed: a worst-case approximation ratio (none is proved; the problem is NP-hard, T15); optimality of the certificate search (it is a heuristic, every output is verified exactly); validity for a real network beyond hypotheses A1 to A3 (they are assumptions on the loss and are not checkable from data). Novelty: the convexification idea is classical (see section 6: quadratic convex reformulation, SDP relaxations for quadratic knapsack problems); the contribution here is the specific form for per-layer bit allocation, its exact-arithmetic certificate, the comparison with the T10 envelope and the formalization. A dated search found no previous statement of exactly this combination; that is not a proof of novelty.

## 1. Model

Layers `i = 1..m`; layer `i` has options `k` with integer cost `c_ik >= 0`. Option `(i,k)` replaces slot `W_i` by `W_i + Delta_ik` (slot spaces real normed, as in T10). With `g = grad L(theta0)`, `H = D^2 L(theta0)`:

* `a_ik = <g, Delta_ik in slot i>`;
* `Q_{(i,k),(j,l)} = D^2 L(theta0)(Delta_ik in slot i, Delta_jl in slot j)`, a symmetric matrix over the `N = sum_i K_i` options (`Q = D^T H D` with `D` the matrix whose columns are the option vectors);
* selection `x` (one option per layer), model value `f(x) = sum_i a_{i,x_i} + (1/2) sum_{i,j} Q_{(i,x_i),(j,x_j)} = g(D(x)) + (1/2) H(D(x), D(x))` (Lean: `value_eq_second_order`);
* **QMCKP:** `min f(x)` subject to `sum_i c_{i,x_i} <= B`.

In vector form with one-hot `z in {0,1}^N` (`1_i . z = 1` for each layer): `f = a.z + (1/2) z^T Q z`. The separable (additive) problems of the earlier entry are the case `Q = 0`.

## 2. Certificates (T12)

A **certificate** is `(S, E, W, delta, zhat)`:

* `E`: free values on within-layer off-diagonal option pairs `(i,k),(i,l)`, `k != l`; `W = (w^1..w^m)`, one vector in `R^N` per layer; `delta in R^N`; `zhat in R^N` any vector (tangent point);
* `S := Q - E - G_W - Diag(delta)` with `G_W(p,q) = w^{layer p}_q + w^{layer q}_p`, required symmetric positive semidefinite (as a form on all of `R^N`).

**Gauge identities.** For one-hot `z` of a selection: `z^T E z = 0` (a pair `(i,k),(i,l)` with `k != l` has `z_ik z_il = 0`, other terms of `E` vanish by support) and `(1/2) z^T G_W z = sum_l (1_l . z)(w^l . z) = sum_l w^l . z = sum_p r_p z_p` with `r_p = sum_l w^l_p`.

**Theorem T12 (certificate bound).** For every certificate and every selection `x`,
`sum_i (a + r + delta/2 + S zhat)_{i,x_i} - (1/2) zhat^T S zhat <= f(x)`.
The left side is *separable*. Hence for every `B`, `min over feasible x of f(x) >= LB := OPT_sep(B) - (1/2) zhat^T S zhat`, where `OPT_sep(B)` is the exact MCKP optimum of the separable instance with option distortions `a_ik + r_ik + delta_ik/2 + (S zhat)_ik` and the same costs (solved exactly by T8 of the earlier entry, `core_solve`).

*Proof.* `f(z) = a.z + (1/2)z^T(S + E + G_W + Diag delta)z`. The `Diag delta` term equals `(1/2) delta . z` on one-hot `z` (`z_p^2 = z_p`); the gauge terms equal `r . z` (identities above). Since `S` is PSD and symmetric, `0 <= (z - zhat)^T S (z - zhat) = z^T S z - 2 z^T S zhat + zhat^T S zhat`, so `(1/2) z^T S z >= z^T S zhat - (1/2) zhat^T S zhat`. Add. QED.

*Budget in Lagrangian form* (Lean `lagrangian_layer_bound`): if `mn_i <= d_ik + lam c_ik` for all options and `lam >= 0`, then every feasible `x` has `sum_i d_{i,x_i} >= sum_i mn_i - lam B`; this is the dual bound of T3, applied to the separable instance. The exact `OPT_sep(B)` is tighter, and is what the code uses.

*Verification.* `S` is checked positive semidefinite **in exact rational arithmetic** (LDL^T elimination: all pivots `>= 0`, a zero pivot must have a zero row; this is the standard characterisation for symmetric matrices). A certificate whose matrix is not PSD is rejected (`ValueError`). Floating point is used only to *propose* `delta`, `E`, `zhat`; margins are added until the exact test passes. Special cases: `E = W = 0, zhat = 0` is the "diagonal shift" `Q >= Diag delta`; `zhat = 0, delta = 0, S = Q` (when `Q` is PSD, for example Gauss-Newton `H >= 0`) gives the first-order bound `min sum a`; a tangent point `zhat != 0` can raise the bound (`zhat = 0` is allowed, so the best over iterates is never worse), and the code runs Frank-Wolfe iterations on `zhat` (every iterate is a valid bound, so the best is kept).

**Exactness when there is no interaction.** If `Q = E + G_W + Diag(delta)` (the model is separable up to gauge), `S = 0` is a valid certificate and `LB = OPT` exactly. 

## 3. Comparison with the separable majorant (T13)

Let `u_ik = ||Delta_ik||`, `Gamma` symmetric non-negative with `||H_ij||_op <= Gamma_ij`, `p > 0`, `gamma_i = sum_j Gamma_ij p_j / p_i` (T10). The T10 lower envelope is `Lw(x) = sum_i [a_{i,x_i} - gamma_i u_{i,x_i}^2 / 2]`.

**Spectral-shift certificates.** For `m in R^L` with `H >= blockdiag(m_i I)` (as a form on parameter space), let `delta_p = m_i u_p^2` and `E_pq = m_i <Delta_p, Delta_q>` for same-layer `p != q`. Then `Q - E - Diag(delta) = D^T (H - blockdiag(m)) D` is PSD (`z^T D^T (H - blockdiag m) D z >= 0`), so this is a certificate with `W = 0`, `zhat = 0`, and bound `min_x sum_i [a + m_i u^2/2]`. (Lean states the model-level inequality `shiftVal g D m <= g(D) + H(D,D)/2` from `sum m_i ||D_i||^2 <= H(D,D)`, `shift_model_bound`; that the option-space matrix is PSD is checked exactly by the code and follows from the displayed factorisation.)

**T13.**
(a) *The T10 weights are admissible:* `H >= -blockdiag(gamma_i I)`. Proof: `|H(D,D)| <= sum_ij Gamma_ij ||D_i|| ||D_j|| <= sum_i gamma_i ||D_i||^2` (block bounds and the weighted AM-GM of T10, Lean `gamma_admissible`). So `m = -gamma` is a certificate and its bound equals `min Lw` exactly (tested: equality in all seeded cases). Thus the T10 lower envelope is one point of the certificate family, and the best certificate is **never below** `min Lw` (`best_certified_bound(..., gamma=...)` includes it).
(b) *Gain.* If `m_i >= -gamma_i` and `H >= blockdiag(m_i I)`, then the separable values differ by exactly `(1/2) sum_i (m_i + gamma_i) u_{i,x_i}^2 >= 0` for each selection (Lean `shift_gain`), hence
`LB(m) >= min Lw + (1/2) sum_i (m_i + gamma_i) min_k u_ik^2` (Lean `OPT_shift_ge_envelope` for the order; the explicit gain follows by the pointwise identity). It is strictly larger when every layer has an option with `u_ik > 0` and some `m_i > -gamma_i`.
(c) *Conditions.* If `H >= 0` (Gauss-Newton, near a minimum) then `m = 0` is admissible and the gain is at least `(1/2) sum_i gamma_i min_k u_ik^2`; if `H >= mu I` then `m_i = mu` is admissible. If no admissible shift exceeds `-gamma_i` in some layer, the shift certificates give nothing beyond T10 for that layer (the option-space matrix `S` and the tangent point `zhat` can still help; this is what the experiments in section 7 use).
(d) *Relation to the true optimum.* `min Lw <= LB <= OPT_f <= f(x)` for every feasible `x`.

## 4. The true loss (T14)

**A1', A3.** `L` is `C^2` on an open set containing the segments `{theta0 + t D(x)}`, and the Hessian is Lipschitz along them, in the Euclidean norm of the block norms: `|D^2 L(xi)(v,v) - D^2 L(theta0)(v,v)| <= M ||xi - theta0|| ||v||^2` where `||v||^2 = sum_i ||v_i||^2`. These are assumptions on the loss; for ReLU/attention networks they are not checkable from data (T10 caveat); they give an explicit rigorous interval conditional on `M`.

**T14 (remainder).** With `w = ||D(x)||^2 = sum_i u_{i,x_i}^2` and any `s >= sqrt(w)`:
`|L(theta0 + D) - L(theta0) - f(x)| <= (M/6) w^{3/2} <= (M/6) w s`.
*Proof.* `phi(t) = L(theta0 + tD)`; `phi'' (t) - phi''(0)` is bounded by `M t w^{3/2}` (A3 with `||tD|| = t sqrt w`). Two integrations: `|phi'(t) - phi'(0) - phi''(0) t| <= c t^2/2`, then `|phi(1) - phi(0) - phi'(0) - phi''(0)/2| <= c/6` with `c = M w^{3/2}` (Lean `grow_bound`, `taylor3_bound`, `second_order_remainder`, whose hypothesis is exactly `|phi''(t) - phi''(0)| <= c t`). QED. The module's `sqrt_up` returns a rational `s >= sqrt(w)` by an integer square root, so the bound is exact rational arithmetic.

**T14' (certified true regret).** Let `lb <= f(x)` for all allocations (from T12), `c(x) = M w(x)^{3/2}` (or any admissible bound) and `c(x) <= cmax` for all feasible `x`; `cmax / 6 = rho` can be taken as `(M/6) W s(W)` with `W = max_x w(x)`, an exact MCKP on `-u^2` (`max_squared_norm`). Then for allocations `xh, xs`:
`L(theta0 + D(xh)) - L(theta0 + D(xs)) <= f(xh) + c(xh)/6 - (lb - rho)` (Lean `certified_true_regret`),
and the true loss increase of any `xh` lies in `[f(xh) - c(xh)/6, f(xh) + c(xh)/6]`. Test: the loss `g.t + t^T H t / 2 + (kappa/6) sum_j t_j^3` has Hessian-Lipschitz constant `M = kappa`; the interval and regret bound enclose the exact values for all seeded instances.

## 5. Hardness and the best certified approximation (T15)

* **T15 (i).** Deciding `min f <= -T^2/2` is NP-complete in the weak sense even with two options per layer, zero costs and `H = w w^T` positive semidefinite of rank one. Reduction from SUBSET SUM: options `Delta_i in {0, 1}`, `g_i = -T w_i`, so `f = (sum w_i b_i - T)^2 / 2 - T^2/2` (Lean `subset_sum_value`, `subset_sum_iff`), minimal value `-T^2/2` iff a subset sums to `T`. Membership in NP: `x` is a certificate. 
* **T15 (ii).** With a general symmetric `H` (indefinite) it contains Max-Cut: `Delta_i in {0,1}`, `g_i = -deg(i)`, `H_ij = 2` on edges gives `f = -cut(x)` (tested against enumeration). Max-Cut is NP-hard with coefficients in `{0,1}`, so the problem is *strongly* NP-hard for indefinite `H` (Karp 1972; the identity `f = -cut` is machine-checked on small graphs, not formalized).
* The linear case `H = 0` (earlier entry) is already weakly NP-hard (knapsack with two options per class) but has pseudo-polynomial exact algorithms; no such algorithm applies to the quadratic case.
* **Best certified approximation.** This entry gives instance-dependent certificates only: `UB - LB` with `UB` a feasible value and `LB` from T12. No worst-case multiplicative or additive guarantee is claimed or implied; a PTAS-type claim would need a separate argument.

## 6. Literature (searched 2026-12-07; titles verified on arXiv pages this session unless marked)

* HAWQ: Hessian AWare Quantization of Neural Networks with Mixed-Precision (arXiv 1905.03696): per-layer second-order sensitivity, separable.
* HAWQ-V2: Hessian Aware trace-Weighted Quantization of Neural Networks (arXiv 1911.03852): Hessian trace weights, separable.
* HAWQV3: Dyadic Neural Network Quantization (arXiv 2011.10680): integer linear programme (verified in the previous entry).
* Optimal Brain Compression: A Framework for Accurate Post-Training Quantization and Pruning (OBQ/OBC, arXiv 2208.11580) and GPTQ: Accurate Post-Training Quantization for Generative Pre-trained Transformers (arXiv 2210.17323): within-layer second-order (layer-wise Hessian) quantization, not cross-layer allocation.
* SqueezeLLM: Dense-and-Sparse Quantization (arXiv 2306.07629) and SliM-LLM: Salience-Driven Mixed-Precision Quantization for Large Language Models (arXiv 2405.14917): sensitivity-driven bit allocation, heuristic.
* AMQ: Enabling AutoML for Mixed-precision Weight-Only Quantization of Large Language Models (arXiv 2509.12019, EMNLP 2025): black-box search with a quality predictor, no certificate.
* Mixed-Precision Quantization for Deep Vision Models with Integer Quadratic Programming (CLADO, arXiv 2307.05657): models cross-layer interactions through pairwise terms and solves an integer quadratic program (the same problem as T12 sets up); abstract read this session; whether it provides lower bounds was not checked.
* Towards Mixed-Precision Quantization of Neural Networks via Constrained Optimization (arXiv 2110.06554) and EvoPress (arXiv 2410.14649): from the previous entry.
* Quadratic knapsack and SDP/Lagrangian bounds (references from search results, not re-read): Helmberg, Rendl, Weismantel, a semidefinite programming approach to the quadratic knapsack problem (J. Comb. Optim. 2000); Galli, Martello, Rey, Toth, Polynomial-size formulations and relaxations for the quadratic multiple knapsack problem (EJOR 2020); Letocart and Wiegele (semidefinite relaxation for the k-item quadratic knapsack, arXiv 1602.05327). Quadratic convex reformulation of 0-1 quadratic programs: Billionnet and Elloumi, and Plateau, Billionnet and Elloumi (Mathematical Programming, 2007 and 2009; from memory, not fetched). The search did not find an SDP bound specialised to the quadratic multiple-choice knapsack; that is not proof that none exists.

Known versus new: the convex-underestimator bound with exact PSD certificate is the Lagrangian/QCR form of the SDP relaxation restricted to a diagonal-plus-gauge multiplier family; no full SDP is solved here (no solver is available in the environment), so the bound is weaker than the full SDP bound in general.

## 7. Numerical evidence (synthetic; finite evidence, not proof)

`solved.bit_allocation_interactions.synthetic_study(kind, range(12))`: 5 layers, 3 options (cost `k+1`, perturbation scale `2^(2-k)`), 2 parameters per layer, budget 60 percent of the largest cost, exact optimum by enumeration (243 selections), 12 seeds, **medians**; the T10 baseline uses the rigorous `Gamma_ij = sqrt(||H_ij||_1 ||H_ij||_inf)` and `p = 1`, hence is loose by construction; a baseline with sharper `Gamma` would be better and was not measured.

| Hessian | median OPT | median certified gap `UB-LB` (this entry) | median T10 certified regret bound | T10-optimal allocation regret (median) | local-search regret (median; optimal in x/12) |
| --- | --- | --- | --- | --- | --- |
| `psd` (`J^T J`) | 970.7 | 534.7 | 21305.8 | 221.3 | 0.0 (10/12) |
| `chain` (adjacent coupling) | 180.5 | 32.4 | 1959.6 | 14.6 | 0.0 (11/12) |
| `shared` (`4I + 3vv^T`) | 148.4 | 32.3 | 27573.2 | 162.0 | 0.0 (10/12) |
| `indef` (random symmetric) | -521.8 | 205.3 | 5034.0 | 543.0 | 0.0 (11/12) |

Reading: the interaction-aware certificate is 25 to 850 times tighter (ratios of medians 40, 60, 853, 25) than the T10 regret bound on these instances, and local search with the true quadratic model finds the optimum in most cases while the T10-optimal allocation is not optimal. The certified gap is still large in relative terms for `psd` (about 55 percent of `|OPT|`) and `indef` (about 40 percent): the lower bound is not tight. All entries `LB <= OPT <= UB` were checked in `tests/test_bit_allocation_interactions.py` against enumeration (`TestSearchedBounds`, `TestCertificateWeakDuality` with random valid certificates including `E`, `W` and `zhat`).

## 8. Honest status

Proved (hand proofs above, T12-T15 formalized in Lean for the stated hypotheses): the certificate bound with gauges and tangent points; the Lagrangian/OPT link to the earlier entry; spectral-shift admissibility and the exact gain over the T10 envelope; third-order remainder and the certified true regret; the subset-sum identity. Exact finite checks only: LDL positive-semidefinite test, Max-Cut identity, the Frank-Wolfe choice of `zhat`, the heuristic search, the numerical table. Not done: a full SDP relaxation (RLT/Shor with all one-hot constraints), branch and bound closing the gap, worst-case approximation ratios, real-model Hessian bounds.
