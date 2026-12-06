# Statement Correspondence: `newsvendor-cournot-market-barriers`

Module: `formal/Formal/Stats/MarketImpact.lean`, namespace `Formal.Stats.MarketImpact`.
Toolchain: Lean 4.34.1 / Mathlib (see `formal/lean-toolchain`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.MarketImpact.newsvendor_fractile` | For reals `cu > 0`, `co > 0`, `F`: `0 < cu/(cu+co) < 1` and `co*F - cu*(1-F) <= 0 <-> F <= cu/(cu+co)`. |
| 2 | `Formal.Stats.MarketImpact.nv_increment` | For `w : N -> R`, `sum_{d<N+1} w d = 1`, any reals `p, c`, any `q : N`: `nvProfit (q+1) - nvProfit q = p*(1 - nvCdf q) - c`. |
| 3 | `Formal.Stats.MarketImpact.newsvendor_optimal_order` | For `w >= 0` with `sum_{d<N+1} w d = 1`, `p > 0`, `q0` with `nvCdf q < (p-c)/p` for all `q < q0` and `(p-c)/p <= nvCdf q0`: `nvProfit q <= nvProfit q0` for all `q : N`. |
| 4 | `Formal.Stats.MarketImpact.cournot_nash_dissip` | For reals `a > c`, `b > 0`, `N >= 1`, any real `q`: with `qStar = (a-c)/((N+1)b)`: `piFirm q = b qStar^2 - b (q-qStar)^2`; `piFirm q <= piFirm qStar`; `piMon/piInd = (N+1)^2/(4N)`; `1 <= piMon/piInd`; `piFirm q = piFirm qStar -> q = qStar`. Here `piFirm x = (a - b((N-1) qStar + x) - c) x`, `piInd = N b qStar^2`, `piMon = (a-c)^2/(4b)`. |
| 5 | `Formal.Stats.MarketImpact.twap_quad_impact_opt` | For nonempty finite `I`, `v : I -> R`, `sum v = Q`, `u = Q/|I|`: `sum v^2 = Q^2/|I| + sum (v-u)^2`, `Q^2/|I| <= sum v^2`, and `sum v^2 = Q^2/|I| -> forall i, v i = u`. |
| 6 | `Formal.Stats.MarketImpact.zero_salvage_loss` | For reals `p`, `c > 0`, `q`, `d < q`: `(p-c)d - (pd - cq) = c(q-d)` and `pd - cq < (p-c)d`. |
| 7 | `Formal.Stats.MarketImpact.kelly_log_growth_opt` | For `1/2 < p < 1`, `-1 < f < 1`: `0 < 2p-1 < 1`, `g f <= g (2p-1)`, and `g f = g (2p-1) -> f = 2p-1`, where `g x = p log(1+x) + (1-p) log(1-x)`. |

## Modelling assumptions taken as hypotheses

* Result 3: `q0` is supplied with its defining inequalities (smallest `q0` with `F(q0) >= (p-c)/p`);
  the existence of such `q0` is not part of the theorem.
* Result 4: `N` is a real number `>= 1`; "N-1 rivals" enters as the real multiplier `N - 1`.
* Linear demand, constant marginal cost, zero salvage, even-money bets: stated model assumptions.

## Not formalized

Continuous-demand newsvendor; Almgren-Chriss trajectory optimisation beyond the equal-split case;
uniqueness of the Cournot equilibrium among asymmetric profiles; any market-performance claim.

## Trust

Kernel-checked; no `sorry`, `axiom`, `native_decide`. The axiom audit is generated in
`formal/FormalTests/Axioms.lean` from the catalogue (integrator).
