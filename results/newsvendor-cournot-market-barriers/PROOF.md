# Newsvendor optimality, linear Cournot equilibrium, equal-split quadratic cost, and binary Kelly growth

## Setting

Elementary optimisation facts from the economics and finance literature, proved over the reals.
No claim about market performance or profitability is made; the applications named in the
literature are motivation only.

* **Newsvendor.** Underage cost `cu > 0`, overage cost `co > 0`. For the finite-demand version:
  demand `D` takes values in `{0, ..., N}` with `P(D = d) = w(d) >= 0`, `sum w = 1`; unit price
  `p > 0`, unit cost `c`, zero salvage value; order `q in N`;
  `pi(q) = E[p min(D, q) - c q]`, `F(q) = P(D <= q)`.
* **Cournot.** Inverse demand `P(Q) = a - b Q`, `a > c`, `b > 0`, constant marginal cost `c`,
  `N >= 1` firms (`N` is a real number `>= 1` in the Lean statement), quantities unconstrained reals.
* **Schedule cost.** A finite nonempty schedule `v : I -> R` with `sum v = Q` and quadratic cost
  `sum v_i^2` (unit coefficient).
* **Kelly.** Even-money bet won with probability `p in (1/2, 1)`, stake fraction `f in (-1, 1)`,
  log-growth `g(f) = p ln(1+f) + (1-p) ln(1-f)`.

## Results

1. (Newsvendor marginal condition; Arrow, Harris and Marschak 1951.) `co F - cu (1-F) <= 0` iff
   `F <= cu/(cu+co)`, and `cu/(cu+co) in (0,1)`. `Formal.Stats.MarketImpact.newsvendor_fractile`.
2. (Marginal value of a unit; Arrow, Harris and Marschak 1951.) For `sum w = 1`,
   `pi(q+1) - pi(q) = p (1 - F(q)) - c`. `Formal.Stats.MarketImpact.nv_increment`.
3. (Critical-fractile optimality; Arrow, Harris and Marschak 1951.) If `w >= 0`, `sum w = 1`,
   `p > 0`, and `q0` satisfies `F(q) < (p-c)/p` for all `q < q0` and `(p-c)/p <= F(q0)`, then
   `pi(q) <= pi(q0)` for every `q in N`. `Formal.Stats.MarketImpact.newsvendor_optimal_order`.
   (Here `(p-c)/p = cu/(cu+co)` with `cu = p - c`, `co = c`.)
4. (Symmetric Cournot equilibrium; Cournot 1838.) With `q* = (a-c)/((N+1) b)`, firm profit against
   `N-1` rivals each producing `q*` is `pi(q) = b q*^2 - b (q - q*)^2`; hence `q*` is the unique
   best response, so the symmetric profile is a Nash equilibrium. Industry profit is `N b q*^2` and
   monopoly profit `(a-c)^2/(4b)`; their ratio is `(N+1)^2/(4N) >= 1`, equal to `1` at `N = 1` and
   `9/8` at `N = 2` (evaluations of the formula). `Formal.Stats.MarketImpact.cournot_nash_dissip`.
5. (Equal split; the quadratic-cost case of Almgren and Chriss 2001.) `sum v_i^2 = Q^2/n +
   sum (v_i - Q/n)^2 >= Q^2/n` with equality iff `v_i = Q/n` for all `i`.
   `Formal.Stats.MarketImpact.twap_quad_impact_opt`.
6. (Arithmetic identity.) If `c > 0` and `d < q`, then `(p-c) d - (p d - c q) = c (q-d) > 0`.
   `Formal.Stats.MarketImpact.zero_salvage_loss`.
7. (Kelly 1956.) `f* = 2p - 1 in (0,1)`, `g(f) <= g(f*)` for all `f in (-1,1)`, and `g(f) = g(f*)`
   only at `f = f*`. `Formal.Stats.MarketImpact.kelly_log_growth_opt`.

## Proofs

1. `co F - cu(1-F) = (cu+co) F - cu`; divide by `cu + co > 0`.
2. Termwise the summand of `pi(q+1) - pi(q)` is `w(d) (p [min(d,q+1) - min(d,q)] - c)`, and
   `min(d,q+1) - min(d,q)` is `0` for `d <= q` and `1` for `d > q`. Summing,
   `p sum_{d>q} w(d) - c sum_d w(d) = p (1 - F(q)) - c`.
3. By 2, `pi(q+1) - pi(q) > 0` iff `F(q) < (p-c)/p` (multiply by `p > 0`), and `<= 0` iff
   `(p-c)/p <= F(q)`. `F` is nondecreasing since `w >= 0`. For `r >= q0`, `F(r) >= F(q0) >=
   (p-c)/p`, so `pi(r+1) <= pi(r)`; induct upward from `q0`. For `r < q0`, `F(r) < (p-c)/p`, so
   `pi(r) < pi(r+1)`; induct downward from `q0`.
4. Complete the square: with `s = (N-1) q* + q`, `(a - b s - c) q = b q*^2 - b (q-q*)^2` since
   `a - c = (N+1) b q*`. The maximum `b q*^2` is attained only at `q = q*`. Industry profit is
   `N b q*^2 = N (a-c)^2/((N+1)^2 b)`, so the ratio is `(N+1)^2/(4N)`, and
   `(N+1)^2 - 4N = (N-1)^2 >= 0`.
5. Expand `(v_i - u)^2` with `u = Q/n` and use `sum v_i = Q`: `sum (v_i-u)^2 = sum v_i^2 - Q^2/n`.
   A sum of squares vanishes iff every term does.
6. Ring identity.
7. `ln x <= x - 1` (strict for `x != 1`) with `x = (1+f)/(2p)` and `x = (1-f)/(2(1-p))`, weighted by
   `p` and `1-p`; the weighted right-hand sides sum to `0`, so
   `g(f) - g(f*) = p ln x_1 + (1-p) ln x_2 <= 0`. Equality forces `x_1 = 1`, i.e. `f = 2p-1`.

## Novelty and prior work

All results are textbook (novelty: known): Arrow, Harris and Marschak, "Optimal Inventory Policy",
Econometrica 19 (1951) 250-272 (doi:10.2307/1906813); Cournot, *Recherches sur les principes
mathematiques de la theorie des richesses* (1838; English translation by N. T. Bacon,
*Researches into the mathematical principles of the theory of wealth*, on archive.org); Kelly,
"A New Interpretation of Information Rate", Bell System Tech. J. 35 (1956) 917-926
(doi:10.1002/j.1538-7305.1956.tb03809.x); Almgren and Chriss, "Optimal execution of portfolio
transactions", J. Risk 3 (2001) 5-39 (doi:10.21314/JOR.2001.041), cited only for the quadratic
temporary-impact cost whose equal-split minimiser is Result 5 (their full model is not formalized).
Search record (2026-12-06): Crossref title verification of the DOIs above; grep of Mathlib and of
this repository for newsvendor, Cournot, Kelly (nothing found). No novelty claim is made.

## Verification

Lean: `formal/Formal/Stats/MarketImpact.lean` (kernel-checked, see FORMALIZATION.md). Python:
`solved/market_impact.py` and `tests/test_market_impact.py`: exact-rational oracles independent of
the closed forms:

* brute-force argmax of expected profit over all order quantities (random pmfs, including
  `p <= c`), and the marginal identity computed from the definition of the expectation;
* the Cournot first-order conditions solved by Gaussian elimination (not the closed form), with
  industry profit from `(price - c) * quantity`, and a grid check of no profitable deviation;
* enumeration of all integer schedules with a given total;
* exact derivative sign pattern of `g` on a rational grid; float checks are labelled sanity only.

## Scope and limitations

Not claimed: any market-performance, profitability or execution-quality statement; the continuous
newsvendor with a general demand distribution; salvage values or lost-sales penalties other than
those stated; the Almgren-Chriss trajectory optimisation with permanent impact and risk aversion;
uniqueness of the Cournot equilibrium among asymmetric profiles; nonnegativity constraints on
quantities (`q*` is positive, and the best response is over all reals); Kelly optimality for
multi-outcome or non-even-money bets.
