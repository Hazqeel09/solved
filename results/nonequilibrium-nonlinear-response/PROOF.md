# Finite-perturbation response bounds for rank-1 tree-partitioned steady states, with a Markov-ring instance

## Setting

**Rank-1 form (definition).** For `a_0, b_0, a_1, b_1 > 0` and `s > 0` put

```
r(s) = (a_0 + a_1 s) / ((a_0 + b_0) + (a_1 + b_1) s)   in (0, 1).
```

**Origin of the form (cited, not proved for general networks).** On a finite irreducible continuous-time Markov chain, the Markov-chain tree theorem (Hill 1966; Schnakenberg 1976) writes the stationary weight of a state as a sum over spanning trees rooted at it. If the rates of one edge `e` (both directions) are multiplied by `s`, every tree weight is either independent of `s` (tree omits `e`) or proportional to `s` (tree contains `e`). Hence the stationary probability `r_A(s)` of a state subset `A`, relative to its complement `A^c`, has the rank-1 form with `a_0, b_0` the weights of trees omitting `e` ending in `A`, `A^c`, and `a_1, b_1` those containing `e`. This reduction is **not formalized** for general chains. It is formalized (and checked in Lean) only for the `N`-ring (Theorem 6).

**Hypothesis (H_F).** `F >= 0` and `exp(-F) a_0 b_1 <= a_1 b_0 <= exp(F) a_0 b_1`. For a general network, `F` is *defined here by this inequality* (the log of the cross ratio of the four weights, or any upper bound). That it is bounded by the largest cycle affinity of the network is **not proved here** for general networks (Owen-Gingrich-Horowitz 2020 and Bao-Liang 2024/26 use cycle-affinity bounds of this type in their settings; I did not re-derive them). It is proved for the ring (Theorem 6.2) and checked numerically, not proved, on random complete 4-state graphs in the tests.

**Notation.** `c > 0` is the perturbation factor, `Delta = |ln c|`, `u = max(sqrt c, 1/sqrt c) = e^{Delta/2} >= 1`, `t = e^{F/2} >= 1`.

## Results

**Theorem 1** (odds-ratio ceiling; under H_F). For `s, c > 0`:
`r(cs)(1 - r(s)) <= ((1 + u t)/(u + t))^2 r(s)(1 - r(cs))`, equivalently `|ln odds(r(cs)) - ln odds(r(s))| <= 2 ln((1 + e^{(Delta+F)/2})/(e^{Delta/2} + e^{F/2}))`. Lean: `Solved.Biophysics.Noneq.nonlinear_odds_ratio_bound`; the derivative of `r` is `Solved.Biophysics.Noneq.rank1Resp_hasDerivAt`.

**Theorem 2** (under H_F).
1. For `Delta, F > 0`: `2 ln((1 + e^{(Delta+F)/2})/(e^{Delta/2} + e^{F/2})) < Delta tanh(F/4)` and `< min(Delta, F)`. Lean: `Solved.Biophysics.Noneq.nonlinear_tighter_than_linear`.
2. `|r(cs) - r(s)| <= tanh(|ln c|/4) tanh(F/4)`. Lean: `Solved.Biophysics.Noneq.nonlinear_occupancy_shift`.
3. Attainment. For `u >= 1`, `t >= 1` the weights `(a_0, b_0, a_1, b_1) = (u, ut, t, 1)`, `s = 1`, `c = u^2` satisfy `a_1 b_0/(a_0 b_1) = t^2` and give equality in Theorem 1 and in Theorem 2.2 simultaneously. Lean: `Solved.Biophysics.Noneq.nonlinear_bounds_attained`. So the two ceilings are sharp within the rank-1 class with H_F.

**Theorem 3** (infinitesimal limit; under H_F). `|s r'(s)| <= r(s)(1 - r(s)) tanh(F/4) <= (1/4) tanh(F/4)`, with `r'(s) = (a_1 b_0 - a_0 b_1)/((a_0 + b_0) + (a_1 + b_1)s)^2`. This has the form of the linear-response bound of Owen, Gingrich and Horowitz (2020), but is proved here only inside the rank-1 class under H_F. Lean: `Solved.Biophysics.Noneq.infinitesimal_rank1_bound` (previously named `infinitesimal_ogh_bound`).

**Theorem 4** (composition). If `r_0, ..., r_m` in `(0, 1)` satisfy `r_{k+1}(1 - r_k) <= K_k^2 r_k(1 - r_{k+1})` and `r_k(1 - r_{k+1}) <= K_k^2 r_{k+1}(1 - r_k)` with `K_k >= 1`, then `r_m(1 - r_0) <= (prod K_k)^2 r_0(1 - r_m)` and `|r_m - r_0| <= tanh((1/2) sum ln K_k)`. Lean: `Solved.Biophysics.Noneq.multi_edge_composition`. (Pure real analysis; the link to successive edge perturbations is only through the hypotheses.)

**Theorem 5** (minimum affinity; under H_F). Let `0 < theta_off < theta_on < 1` and `R = theta_on(1 - theta_off)/(theta_off(1 - theta_on)) > 1`. If `r(s) <= theta_off` and `r(cs) >= theta_on`, then `sqrt(R) < u` (so `R < e^{Delta}`) and `F >= 2 ln((u sqrt R - 1)/(u - sqrt R))`. Lean: `Solved.Biophysics.Noneq.min_affinity_for_switch`. Here `F` is the parameter of H_F, so this is a statement about the cross-ratio parameter of the rank-1 form, and a statement about cycle affinity only for the ring.

**Theorem 6** (`N`-ring, `N = n + 2 >= 2`; rates `k_f(r) > 0` for `r -> r+1 mod N` and `k_b(r) > 0` for `r+1 -> r`; `F = ln(prod k_f / prod k_b)`). Let `rho(i) = sum_m w(T_m -> i)` be the explicit Kirchhoff weights (`T_m` the spanning path obtained by deleting edge `m`, rooted at `i`).
1. Every edge carries the same net flux `rho(r) k_f(r) - rho(r+1) k_b(r) = prod k_f - prod k_b`, hence `rho` satisfies the master equation `(rho(i-1) k_f(i-1) + rho(i+1) k_b(i)) - rho(i)(k_f(i) + k_b(i-1)) = 0` for every `i`. Lean: `Solved.Biophysics.Noneq.ring_steady_state`.
2. For every `A subset Fin N`, the edge-0 partition `(a_0, b_0, a_1, b_1)` of `rho` over `A`, `A^c` satisfies H_F with `|F|`. Lean: `Solved.Biophysics.Noneq.ring_cycle_affinity_ratio`.
3. For every `A` with `A` and `A^c` nonempty, multiplying `k_f(0), k_b(0)` by `c` changes the normalised occupancy `r_A` by at most the ceilings of Theorems 1 and 2.2 with `|F|`. Lean: `Solved.Biophysics.Noneq.ring_nonlinear_response`.

Uniqueness of the stationary distribution of the (irreducible) ring, which identifies the normalised `rho` with *the* stationary distribution, is the standard Perron-Frobenius fact and is not formalized.

## Proofs

**Theorem 1.** Rescaling `(a_1, b_1) -> s (a_1, b_1)` reduces to `s = 1`; swapping the index pairs `(a_0, b_0) <-> (a_1, b_1)` replaces `c` by `1/c` and `F` by `-F`, so take `c = u^2`, `u >= 1`. With `x = b_0/b_1`, `y = a_1/a_0`, `K = xy = a_1 b_0/(a_0 b_1) <= t^2`, the odds ratio is `(1 + u^2 K + (x + u^2 y))/(u^2 + K + (x + u^2 y))`. If `K <= 1` it is `<= 1`. If `K > 1`, put `s_K = sqrt K` in `(1, t]`; by AM-GM `x + u^2 y >= 2 u s_K` and the identity `(1 + u s_K)^2 (u^2 + K + z) - (u + s_K)^2 (1 + u^2 K + z) = (u^2 - 1)(K - 1)(z - 2 u s_K)` (`z = x + u^2 y`) shows the ratio is at most `((1 + u s_K)/(u + s_K))^2`, which increases in `s_K` because `(1 + ut)(u + s_K) - (1 + u s_K)(u + t) = (u^2 - 1)(t - s_K) >= 0`.

**Theorem 2.1.** With `g(x) = 2 ln((1 + e^{(x+F)/2})/(e^{x/2} + e^{F/2}))`, `h(x) = x tanh(F/4) - g(x)` has `h(0) = 0` and `h'(x) = (e_F - 1) e_F (e_x - 1)^2/((e_F + 1)(1 + e_x e_F)(e_x + e_F)) > 0` (`e_x = e^{x/2}`), so `h(Delta) > 0`; the bound by `min(Delta, F)` follows from `tanh < 1` and the symmetry of `g` in `(Delta, F)`.

**Theorem 2.2.** If `q(1 - p) <= K^2 p(1 - q)` with `K >= 1`, then `(q - p)(1 + (K^2 - 1)p) <= (K^2 - 1)p(1 - p)` and `(K - 1)(1 + (K^2 - 1)p) - (K + 1)(K^2 - 1)p(1 - p) = (K - 1)(1 - (K + 1)p)^2 >= 0`, so `q - p <= (K - 1)/(K + 1)`; symmetric for `p - q`. With `K = (1 + ut)/(u + t)`, `(K - 1)/(K + 1) = (u - 1)(t - 1)/((u + 1)(t + 1)) = tanh(Delta/4) tanh(F/4)`.

**Theorem 2.3.** Direct substitution: `r(1) = (u + t)/((u + 1)(t + 1))`, `r(u^2) = (1 + ut)/((u + 1)(t + 1))`.

**Theorem 3.** Put `N = a_0 + a_1 s`, `M = b_0 + b_1 s`, `D = a_1 b_0 - a_0 b_1`, `p = a_0 b_1`, `q = a_1 b_0`; then `s r' = s D/(N + M)^2`, `r(1 - r) = N M/(N + M)^2`, and the claim is `s abs(q - p) <= ((t - 1)/(t + 1)) N M` (`tanh(F/4) = (t - 1)/(t + 1)`). First, `N M = a_0 b_0 + a_1 b_1 s^2 + s(p + q) >= 2 s sqrt(pq) + s(p + q) = s(sqrt p + sqrt q)^2` by AM-GM (`a_0 b_0 a_1 b_1 = pq`). Second, if `q >= p`: `(t + 1)(sqrt q - sqrt p) <= (t - 1)(sqrt q + sqrt p)` is equivalent to `sqrt q <= t sqrt p`, i.e. `q <= e^F p`, which is H_F; the case `q < p` is symmetric using `p <= e^F q`. Multiplying by `s(sqrt p + sqrt q)` gives `s abs(q - p) <= ((t - 1)/(t + 1)) s(sqrt p + sqrt q)^2 <= ((t - 1)/(t + 1)) N M`.

**Theorem 4.** Multiply the per-step inequalities; the factors `r_k(1 - r_k) > 0` cancel; apply the quadratic identity of Theorem 2.2 with `K = prod K_k`.

**Theorem 5.** Theorem 1 with the threshold conditions gives `R <= ((1 + ut)/(u + t))^2` (odds is monotone in `r`), hence `sqrt R <= (1 + ut)/(u + t) < u` (as `1 - u^2 < 0`); rearranging `(u + t) sqrt R <= 1 + ut` gives `t >= (u sqrt R - 1)/(u - sqrt R)`.

**Theorem 6.** (1) For `m = r`, `w(T_r -> r) k_f(r) = prod k_f` and `w(T_r -> r+1) k_b(r) = prod k_b`; for `m != r`, the only edge whose orientation differs between roots `r` and `r+1` is edge `r`, so `w(T_m -> r) k_f(r) = w(T_m -> r+1) k_b(r)`. Summing over `m` gives the constant flux and then `J_{i-1} = J_i`. (2) For `m != 0`, `w(T_m -> v) = c_+ w(T_0 -> v)` if `pos_0(v) <= pos_0(m)` and `c_- w(T_0 -> v)` otherwise, with `c_+/c_- = e^F`; so each cross product `w(T_m -> i) w(T_0 -> j)` differs from `w(T_0 -> i) w(T_m -> j)` by a factor in `{1, e^F, e^{-F}}`; summing gives H_F. (3) Scaling edge 0 by `c` leaves `w(T_0 -> .)` unchanged and multiplies `w(T_m -> .)`, `m != 0`, by `c`; so `r_A(c) = r(c)` in the rank-1 form, and Theorems 1 and 2.2 apply.

## Novelty and prior work

Search record (2026-12-06; may be incomplete): arXiv API queries and web search for "nonlinear response nonequilibrium steady state bound", "finite perturbation Markov jump process response", "cycle affinity tanh bound response", plus reading of the cited papers.
- Owen, Gingrich, Horowitz, PRX 10, 011066 (2020; doi:10.1103/PhysRevX.10.011066): universal bounds on the *linear* response of steady-state observables to edge perturbations, with `tanh` of the maximal cycle affinity. Theorem 3 here has this form but is only proved in the rank-1 class under H_F.
- Aslyamov and Esposito, PRL 132, 037101 (2024; doi:10.1103/PhysRevLett.132.037101): exact results and tight bounds for linear response of Markov jump processes.
- Bao and Liang, arXiv:2412.19602 (v6, 2 Mar 2026), "Nonlinear Response Identities and Bounds for Nonequilibrium Steady States": an exact identity connecting the nonlinear response of any observable to the linear response through a scaling factor `R_X` with `min(e^{-Delta X}, 1) <= R_X <= max(e^{-Delta X}, 1)`, the resulting bound on nonlinear response by perturbation strength, a relative-response bound `|Delta<O>/<O>| <= e^{|Delta X|} - 1`, and a response-resolution bound. They state that the barrier-perturbation bound on the endpoint log-ratio can be tightened by `tanh(F_c^max/4)` using Owen et al. (my reading: Eqs. (7)-(8), (11)-(13) and the surrounding text only; I did not verify their proofs). Their results are for general networks and observables; they do not, in the parts I read, give the closed-form odds-ratio ceiling `((1 + ut)/(u + t))^2` that couples barrier size and affinity, nor the two-tanh occupancy ceiling. I have not shown that Theorems 1 and 2 are absent from, or implied by, their results; the kinetic ceiling `R < e^{Delta}` (Theorem 5.1) is consistent with their `e^{|Delta X|}` type bounds. The rank-1 form with hypothesis H_F makes Theorems 1 and 2 an elementary two-parameter computation.
- The Markov-chain tree theorem (Hill, J. Theor. Biol. 10 (1966), doi:10.1016/0022-5193(66)90137-8; Schnakenberg, Rev. Mod. Phys. 48 (1976), doi:10.1103/RevModPhys.48.571) is the source of the rank-1 reduction.
- Owen and Horowitz, "Size limits sensitivity in all kinetic schemes" (arXiv:2112.07777), treat a different (sensitivity versus size) question.

Novelty decision: **mixed**. Known: tree-weight representation, the `tanh(F/4)` form of linear response (OGH 2020), nonlinear response bounds of kinetic type (Bao-Liang), the stationary state of a single cycle (Theorem 6.1: classical, Hill 1966 and Schnakenberg 1976), and the composition law (Theorem 4 is a product of inequalities, not a contribution). Candidate contribution, no earlier statement found: the explicit rank-1 closed forms of Theorems 1, 2 and 5 with their attainment (Theorem 2.3), as an elementary two-parameter computation. Their relation to Bao-Liang's bounds is not settled here.

## Verification

- Lean: `formal/Formal/Biophysics/NonequilibriumResponse.lean` (see `FORMALIZATION.md`).
- Python `solved/nonequilibrium_response.py`, `tests/test_nonequilibrium_response.py`. Independent oracles: the stationary distribution of the actual ring generator solved by exact Gauss-Jordan elimination over the rationals (equal to the Kirchhoff weights for `N = 2..6`); end-to-end response of every proper subset computed from two solved generators and compared with the ceilings by mpmath interval arithmetic; on random complete 4-state graphs, the rank-1 form of `r_A(s)` verified exactly at several `s` (matrix-tree cofactors versus a solved generator), and the cross ratio compared with the largest directed-cycle affinity (a numerical check of H_F, not a proof); exact rational attainment witnesses `(u, ut, t, 1)`; a ring against exact generator residuals. The float ceiling functions are used only for non-certificate checks.

## Scope and limitations

- Theorems 1-5 are proved for the rank-1 form under H_F only. For a general Markov network neither the rank-1 reduction nor the bound of the cross ratio by the maximal cycle affinity is proved here; no claim about general networks is made.
- Theorem 6 covers rings with the perturbed edge scaled symmetrically (`k_f` and `k_b` by the same factor `c`).
- "Sharp" refers to attainment inside the rank-1 class (Theorem 2.3), not to attainment by a Markov chain with a prescribed affinity.
- The comparison with `Delta tanh(F/4)` is with the integrated linear bound inside the same class.
