# Statement Correspondence — `battery-sag-peukert-barriers`

Formalized in [BatterySag.lean](../../formal/Formal/Physics/BatterySag.lean) under namespace `Formal.Physics.BatterySag`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Max power transfer) | `Formal.Physics.BatterySag.max_power_transfer` | Completing-the-square global power ceiling $V_{\mathrm{oc}}^2/(4 R_{\mathrm{int}})$. |
| Theorem 2 (Efficiency law) | `Formal.Physics.BatterySag.elec_efficiency_law` | Strict current decay and exact $50\%$ efficiency at $I^*$. |
| Theorem 3 (Thrust sag collapse) | `Formal.Physics.BatterySag.thrust_sag_collapse` | Super-linear fractional thrust loss $s(2 - s) > s$. |
| Theorem 4 (Peukert decay) | `Formal.Physics.BatterySag.peukert_cap_decay` | Strict high-rate discharge capacity decay for $k > 1$. |
| Theorem 5 (Sprint-hover trade) | `Formal.Physics.BatterySag.sprint_hover_trade` | Exact linear energy envelope between $P_h T$ and $P_s T$. |
