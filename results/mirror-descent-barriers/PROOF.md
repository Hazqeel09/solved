# Bregman identity, Hoeffding's lemma, Hedge, Gibbs mirror step, and greedy with curvature

## Setting

(1) `E` a real inner-product space, `psi : E -> R`, `grad : E -> E` arbitrary maps; `D(a,b) = psi a - psi b - <grad b, a - b>`. (2) Finite distribution `p` on `x_1..x_K in [0,1]`. (3) `K >= 1` experts, losses `l_t(i) in [0,1]`, `p_t(i) proportional to exp(-eta L_{t-1}(i))`. (4) `K >= 1`, `q > 0` (positive entries, not necessarily normalized), `p` in the open simplex (`p_i > 0`, `sum p_i = 1`), `g` real, `eta > 0`. (5) `V` finite, `f : Finset V -> R` with `f(empty) = 0`, monotone, submodular; **curvature property** with `c in (0,1]`: `(1-c) f({j}) <= f(A + j) - f(A)` for all `j not in A` (it follows from submodularity and the usual definition `c = 1 - min_j f(j | V-j)/f(j)`, Lean `curv_of_total`). `G_0 = empty`, `G_{t+1} = G_t + j_t` with `j_t` maximizing the marginal gain (ties arbitrary); `O` with `|O| <= k`.

## Results

1. (Chen-Teboulle 1993, Lemma 3.1) `D(x,y) + D(y,z) - D(x,z) = <grad z - grad y, x - y>`. `Formal.Stats.MirrorDescent.bregman_three_point_id`.
2. (Hoeffding 1963, Lemma) `sum p_i exp(s(x_i - mu)) <= exp(s^2/8)` and its log. `...hoeffding_bounded_mgf`.
3. (Hedge: Freund-Schapire 1997; the `ln K/eta + eta T/8` form via Hoeffding's lemma: Cesa-Bianchi and Lugosi 2006, Thm 2.2) regret `<= ln K/eta + eta T/8`. `...hedge_exp_weights_regret`.
4. For `p` in the open simplex, the Gibbs update `p*` minimizes `<p,g> + (1/eta) KL(p||q)`, with objective gap `(1/eta) KL(p||p*) >= 0` (standard, e.g. Beck-Teboulle 2003). `...kl_mirror_step_opt`.
5. Greedy with curvature (disjoint optimum): if `G` is a greedy trajectory of length `k >= 1` and `O` is disjoint from `G_t` for all `t < k`, then `f(G_{t+1}) - f(G_t) >= (1/k)(f(O) - c f(G_t))` and `((1-e^{-c})/c) f(O) <= ((1-(1-c/k)^k)/c) f(O) <= f(G_k)`. `...greedy_curvature_bound`. The arithmetic unrolling (recurrence assumed) is `...greedy_recurrence_unroll`.

## Proofs

1. Expand `D`; the `psi` terms cancel. 2. Convexity of exp bounds the average by `1 - mu + mu e^s`; the scalar bound `e^{-s mu}(1-mu+mu e^s) <= e^{s^2/8}` follows from `phi(s) = -s mu + ln(1-mu+mu e^s)`, `phi(0) = phi'(0) = 0`, `phi'' <= 1/4`. 3. Potential `W_t = sum exp(-eta L_t(i))`; by (2) `W_{t+1}/W_t <= exp(-eta <p_t,l_t> + eta^2/8)`; telescope and `W_T >= exp(-eta L_T(i*))`, `W_0 = K`. 4. `<p,g> + (1/eta)KL(p||q) = -(1/eta) ln Z + (1/eta) KL(p||p*)` and `KL >= 0` (`ln u <= u - 1`). 5. Let `a = f(G_{t+1}) - f(G_t) >= 0`. Every `o in O` is outside `G_t`, so its marginal is `<= a` (greedy choice), hence `sum_{o in O} f(o|G_t) <= k a`. Submodularity gives `f(G_t u O) - f(G_t) <= sum_o f(o|G_t)` (`marginal_sum`). Curvature for disjoint sets gives `f(G_t u O) - f(O) >= (1-c) f(G_t)` (`curv_union`, using subadditivity `f(A+j) <= f(A) + f(j)`). Combining, `f(O) - c f(G_t) <= k a`. Unrolling: `e_t = f(O) - c g_t` satisfies `e_{t+1} <= (1-c/k) e_t`, so `c g_k >= (1-(1-c/k)^k) f(O)`; and `(1-c/k)^k <= e^{-c}`.

## Novelty and prior work

Known throughout. Greedy under curvature: Conforti and Cornuejols, Discrete Appl. Math. 7 (1984), doi:10.1016/0166-218X(84)90003-9. **The earlier version assumed the recurrence as a hypothesis (`hstep`) and never used submodularity; the recurrence is false in general** (e.g. a modular `f` with weights 3, 2, 1, `k = 2`, `c = 1/10`, `O` = the two heaviest items, which greedy also picks: `g_2 - g_1 = 2 < (5 - 0.3)/2 = 2.35`; `Curv f c` holds for every `c` for a modular `f`; tested in `test_overlapping_optimum_is_not_covered_by_the_recurrence`). The recurrence is now derived, but only when `O` is disjoint from the greedy prefixes. The general Conforti-Cornuejols statement (arbitrary optimal `O`) is **not** proved here: the step `f(O u G) - f(O) >= (1-c) f(G)` needs `G` disjoint from `O` (in general only `(1-c) f(G \ O)` follows). An exhaustive search over small coverage functions (all tie choices, all optimal sets) found no counterexample to the general bound (empirical only). Sources checked via Crossref/arXiv 2026-12-06.

## Verification

Lean: `formal/Formal/Stats/MirrorDescent.lean`. Python: `tests/test_mirror_descent.py`: exact three-point identity on a quartic potential; mpmath interval checks of Hoeffding, Hedge regret and the Gibbs identity; exhaustive enumeration of greedy trajectories and candidate optima on random coverage functions (curvature computed from its definition) checking the recurrence and the final bound, plus the overlap counterexample to the recurrence.

## Scope and limitations

Result 5 requires `O` disjoint from `G_0..G_{k-1}`; the unconditional Conforti-Cornuejols theorem and tightness of the ratio are not claimed. Hedge requires `K >= 1` and losses in `[0,1]`.

**Why the unconditional Conforti-Cornuejols bound is not proved (attempted; follow-up).** Attempts: (a) the recurrence with overlap: only `sum_{o in O \ G_t} f(o|G_t) >= f(O) - c f(G_t) - (1-c) f(G_t cap O)` follows, and a modular `f` shows the plain recurrence is false; (b) an LP-dual argument with the multipliers of the disjoint case: on greedy steps that pick an element of `O` the coefficient of `a_s` exceeds 1 by `(1-x^{k-s})(1/c - 1)` (`x = 1-c/k`), so the multipliers do not certify the bound; (c) reduction to the disjoint case by duplicating the elements of `O cap G`: the duplicates violate the curvature property (marginal 0 on top of their original). A correct proof needs an additional ingredient (an induction by contraction or a finer LP) that I did not find; the published expositions I read do not treat the overlap step correctly. Logged as follow-up; the bound is empirically unrefuted on small coverage functions.
