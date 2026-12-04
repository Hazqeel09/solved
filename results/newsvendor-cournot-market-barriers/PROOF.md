# Newsvendor Critical Fractile, Cournot Dissipation, TWAP Impact, and Kelly Growth

## Problem and Prior Work

Optimal inventory provisioning (Arrow, Harris & Marschak 1951, [doi:10.2307/1906813](https://doi.org/10.2307/1906813)), quadratic market-impact execution (Almgren & Chriss 2001, [doi:10.21314/JOR.2001.041](https://doi.org/10.21314/JOR.2001.041)), oligopolistic Cournot competition, and log-optimal capital allocation admit exact algebraic and convex-analytic optimality laws.

## Main Theorems

1. **Newsvendor Critical Fractile**: For $c_u, c_o > 0$, $c_o F - c_u(1 - F) \le 0 \iff F \le c_u / (c_u + c_o) \in (0, 1)$.
2. **Cournot Nash & Profit Dissipation**: In an $N$-firm linear market, $q^* = (a - c)/((N + 1)b)$ uniquely maximizes each firm's best-response profit, with exact monopoly-to-Cournot profit ratio $(N + 1)^2 / (4N) \ge 1$ ($9/8$ for duopoly).
3. **Almgren-Chriss TWAP Optimality**: For any trade schedule summing to $Q$, $\sum_i v_i^2 = Q^2/|\iota| + \sum_i (v_i - Q/|\iota|)^2 \ge Q^2/|\iota|$.
4. **Zero-Salvage Spoilage Loss**: Over-ordering $q > d$ incurs exact sunk spoilage loss $c(q - d) > 0$ below perfect-foresight profit.
5. **Exact Binary Kelly Optimality**: For $p \in (1/2, 1)$ and $f \in (-1, 1)$, $p\ln(1 + f) + (1 - p)\ln(1 - f)$ is globally maximized at $f^* = 2p - 1 \in (0, 1)$.

## Verification

Formalized in [MarketImpact.lean](../../formal/Formal/Stats/MarketImpact.lean) and tested in [market_impact.py](../../solved/market_impact.py) and [test_market_impact.py](../../tests/test_market_impact.py).
