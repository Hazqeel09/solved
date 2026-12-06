# Von Neumann minimax for finite zero-sum games, exploitability, and replicator KL conservation

## Setting

A finite two-player zero-sum game: row set `I`, column set `K` (finite, nonempty), payoff matrix
`A : I -> K -> R` (the row player maximises `x^T A y`, the column player minimises it). Mixed
strategies are points of the standard simplices `Delta_I`, `Delta_K`. `payoff A x y = x^T A y`.

* Replicator dynamics of the zero-sum bimatrix game (row payoff `A`, column payoff `-A`):
  `x_i' = x_i ((A y)_i - x^T A y)`, `y_j' = y_j (x^T A y - (x^T A)_j)` (Taylor and Jonker 1978,
  in its bimatrix form). Solutions are required to be strictly positive and simplex-valued.
* An **interior equilibrium with value `v`**: strictly positive `xs in Delta_I`, `ys in Delta_K`
  with `(A ys)_i = v` for all `i` and `(xs^T A)_j = v` for all `j`. This is a hypothesis of
  Result 4 (a modelling assumption: that the game has a fully mixed equilibrium).
* Exploitability: `expl(x, y) = max_i (A y)_i - min_j (x^T A)_j`.

## Results

1. (Weak minimax, elementary.) For finite nonempty `X`, `Y` and `f : X -> Y -> R`,
   `sup_x inf_y f <= inf_y sup_x f`. `Formal.Stats.NashMinimax.weak_minimax_finite`.
2. (von Neumann 1928; Sion 1958.) There exist `xs in Delta_I`, `ys in Delta_K` and `v` with
   `v <= xs^T A y'` for all `y' in Delta_K` and `x'^T A ys <= v` for all `x' in Delta_I`; hence
   `(xs, ys)` is a saddle point (a Nash equilibrium of the zero-sum game) and `v` is the value.
   `Formal.Stats.NashMinimax.von_neumann_minimax`.
3. (Exploitability; Nash 1950 for the equilibrium notion.) For `x in Delta_I`, `y in Delta_K`:
   `expl(x, y) >= 0`, and `expl(x, y) = 0` iff no mixed deviation of either player helps, i.e.
   `x'^T A y <= x^T A y <= x^T A y'` for all `x' in Delta_I`, `y' in Delta_K`.
   `Formal.Stats.NashMinimax.exploitability_nonneg`,
   `Formal.Stats.NashMinimax.exploitability_eq_zero_iff`.
4. (Replicator KL conservation; classical, see Hofbauer 1996 and Hofbauer and Sigmund 1998.)
   Let `(xs, ys, v)` be an interior equilibrium and `(x(t), y(t))` a strictly positive
   simplex-valued solution of the replicator ODE (differentiable in the `HasDerivAt` sense at every
   `t`). Then `KL(xs || x(t)) + KL(ys || y(t))` does not depend on `t`.
   `Formal.Stats.NashMinimax.replicator_kl_conserved`.
5. (Examples.) The uniform strategy of 3x3 rock-paper-scissors earns `0` against every opponent
   vector and each pure strategy earns `-1` against its counter
   (`Formal.Stats.NashMinimax.rps_uniform_guarantee`). For `A = [[a,-b],[-c,d]]`, `a,b,c,d > 0`,
   `D = a+b+c+d`: `p* = (c+d)/D`, `q* = (b+d)/D in (0,1)`, `p*` earns `v* = (ad-bc)/D` against every
   column mix and every row mix earns `v*` against `q*`
   (`Formal.Stats.NashMinimax.two_by_two_saddle`).

## Proofs

1. `inf_y f(x,y) <= f(x,y0) <= sup_x' f(x',y0)` for every `x, y0`; take `sup_x` then `inf_y0`
   (finite, so all sups and infs exist). This is in Mathlib as `iSup₂_iInf₂_le_iInf₂_iSup₂` for
   complete lattices.
2. Sion's minimax theorem (Sion 1958; Mathlib `Sion.exists_isSaddlePointOn`, which follows
   Komiya 1988) applies to `f(y, x) = x^T A y` on the compact convex sets `Delta_K`, `Delta_I`
   (nonempty since the index types are): `f` is continuous, and for each fixed argument linear in
   the other, hence convex and concave, hence quasiconvex and quasiconcave. The saddle point
   inequality `f(ys, x') <= f(y', xs)` for all `y', x'` gives, with `x' = xs` and `y' = ys`, the two
   one-sided bounds with `v = xs^T A ys`.
3. `x^T A y = sum_i x_i (A y)_i <= max_i (A y)_i` and `x^T A y = sum_j y_j (x^T A)_j >= min_j
   (x^T A)_j` (convex combinations), so `expl >= 0`. If `expl = 0`, `max_i (Ay)_i = min_j (x^T A)_j
   = w` and then `x'^T A y <= w <= x^T A y' ` for all mixed `x', y'`, in particular `x^T A y = w`.
   Conversely a saddle point gives, using pure strategies `e_i, e_j` as deviations,
   `max_i (Ay)_i <= x^T A y <= min_j (x^T A)_j`, so `expl <= 0`, hence `0`.
4. Put `H(t) = sum_i xs_i (ln xs_i - ln x_i(t)) + sum_j ys_j (ln ys_j - ln y_j(t))`; this equals
   the KL sum because all entries are positive. By the chain rule
   `H'(t) = -sum_i xs_i (x_i'/x_i) - sum_j ys_j (y_j'/y_j)
   = -sum_i xs_i [(Ay)_i - P] - sum_j ys_j [P - (x^T A)_j]`, `P = x^T A y`. Using `sum xs = 1`,
   `sum_i xs_i (Ay)_i = sum_j y_j (xs^T A)_j = v sum_j y_j = v`, so the first sum is `-(v - P)`;
   likewise `sum_j ys_j (x^T A)_j = sum_i x_i (A ys)_i = v`, so the second is `-(P - v)`. Hence
   `H' = (P - v) + (v - P) = 0` everywhere, and a differentiable function with zero derivative on
   `R` is constant (`is_const_of_deriv_eq_zero`).
5. Ring identities: `p1(q3-q2)+p2(q1-q3)+p3(q2-q1)` at `p = (1/3,1/3,1/3)` is `0`; for the 2x2
   game clear denominators in `u(p*, q) = p*(aq - b(1-q)) + (1-p*)(-cq + d(1-q))`.

## Novelty and prior work

Known (novelty: known). von Neumann, "Zur Theorie der Gesellschaftsspiele", Math. Ann. 100 (1928)
295-320 (doi:10.1007/BF01448847); Sion, "On general minimax theorems", Pacific J. Math. 8 (1958)
171-176 (doi:10.2140/pjm.1958.8.171); Nash, "Equilibrium points in n-person games", PNAS 36 (1950)
48-49 (doi:10.1073/pnas.36.1.48); Taylor and Jonker, "Evolutionary stable strategies and game
dynamics", Math. Biosci. 40 (1978) 145-156 (doi:10.1016/0025-5564(78)90077-9); Hofbauer,
"Evolutionary dynamics for bimatrix games: A Hamiltonian system?", J. Math. Biol. 34 (1996)
(doi:10.1007/bf02409754); Hofbauer and Sigmund, *Evolutionary Games and Population Dynamics*,
CUP 1998 (doi:10.1017/CBO9781139173179). Theorem or section numbers in these references were not
checked. Search record (2026-12-06): Mathlib grep for minimax (finds `Mathlib/Topology/Sion.lean`
and `Mathlib/Order/SaddlePoint.lean`; its TODO lists the von Neumann specialisation, which Result 2
supplies for simplices), replicator (none), repository grep (none). No novelty claim.

## Verification

Lean: `formal/Formal/Stats/NashMinimax.lean`. Python `solved/nash_minimax.py`,
`tests/test_nash_minimax.py`: an independent exact solver (support enumeration with Gaussian
elimination over the rationals; every returned solution is certified as a saddle point) is
compared with fine mixed-strategy grids; exploitability is checked on a full grid of deviations;
the replicator KL derivative is computed exactly, from the definition of `KL'`, at random rational
interior points (zero at interior equilibria of RPS, a biased skew-symmetric 3x3 game and a 2x2
game, nonzero with a non-equilibrium reference as a negative control); a float RK4 integration is a
labelled sanity check.

## Scope and limitations

Not claimed: the replicator conservation for general-sum games (false), convergence or
recurrence statements, existence of an interior equilibrium (it is a hypothesis of Result 4),
Nash's theorem for `n`-player games, uniqueness of the value of the game beyond Results 1-2,
solutions defined only on a half-line. Result 4 takes as given that the solution stays on the
simplex (preserved by the ODE; not derived here) and strictly positive.
