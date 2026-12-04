# Statement Correspondence — `acoustic-startle-stealth-barriers`

Formalized in [AcousticStealth.lean](../../formal/Formal/Physics/AcousticStealth.lean) under namespace `Formal.Physics.AcousticStealth`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Spherical spreading) | `Formal.Physics.AcousticStealth.spherical_inv_dist` | Exact distance halving, strict decay, and inverse-square intensity. |
| Theorem 2 (Startle horizon) | `Formal.Physics.AcousticStealth.startle_horizon_eq` | Exact threshold radius $R_s = r_0 (p_0 / p_{\mathrm{th}})$. |
| Theorem 3 (Stealth race zero) | `Formal.Physics.AcousticStealth.stealth_race_zero` | Exact zero-evasion window criterion $R_s \le v_c t_r$. |
| Theorem 4 (Evasive displacement) | `Formal.Physics.AcousticStealth.evasive_disp_exact` | Strict decrease of post-startle evasion distance with closing speed. |
| Theorem 5 (Dipole sixth power) | `Formal.Physics.AcousticStealth.dipole_sixth_power` | Exact $64\times$ half-speed acoustic power drop and $\alpha^6$ scaling. |
