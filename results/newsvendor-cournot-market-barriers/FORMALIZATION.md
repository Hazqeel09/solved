# Statement Correspondence — `newsvendor-cournot-market-barriers`

Formalized in [MarketImpact.lean](../../formal/Formal/Stats/MarketImpact.lean) under namespace `Formal.Stats.MarketImpact`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Newsvendor fractile) | `Formal.Stats.MarketImpact.newsvendor_fractile` | Exact critical fractile $c_u/(c_u + c_o) \in (0, 1)$. |
| Theorem 2 (Cournot dissipation) | `Formal.Stats.MarketImpact.cournot_nash_dissip` | Exact best response $q^*$ and $(N+1)^2/(4N) \ge 1$ profit ratio. |
| Theorem 3 (TWAP quadratic opt) | `Formal.Stats.MarketImpact.twap_quad_impact_opt` | Exact variance decomposition around uniform TWAP $Q/|\iota|$. |
| Theorem 4 (Zero-salvage loss) | `Formal.Stats.MarketImpact.zero_salvage_loss` | Exact sunk spoilage shortfall $c(q - d) > 0$. |
| Theorem 5 (Kelly log-growth opt) | `Formal.Stats.MarketImpact.kelly_log_growth_opt` | Global optimality of Kelly fraction $f^* = 2p - 1$. |
