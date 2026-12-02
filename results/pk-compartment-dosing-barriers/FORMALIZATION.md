# Statement Correspondence — `pk-compartment-dosing-barriers`

Formalized in [PKCompartment.lean](../../formal/Formal/Biophysics/PKCompartment.lean) under namespace `Formal.Biophysics.PKCompartment`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Multi-dose SS) | `Formal.Biophysics.PKCompartment.multidose_ss_exact` | Exact $n$-dose geometric sum, strict $C_{\mathrm{ss}}$ ceiling, and $e^{k\tau}$ peak-to-trough ratio. |
| Theorem 2 (Loading dose) | `Formal.Biophysics.PKCompartment.loading_dose_ss` | Instant dose-1 steady-state peak $D_L/V = C_{\mathrm{ss}}$ and maintenance invariance. |
| Theorem 3 (Therapeutic interval) | `Formal.Biophysics.PKCompartment.therapeutic_tau_wall` | Exact existence equivalence $\tau \le \ln(C_{\mathrm{tox}}/C_{\mathrm{eff}})/k$. |
| Theorem 4 (Half-life attainment) | `Formal.Biophysics.PKCompartment.half_life_attainment` | Exact $2^{-m}$ half-life decay and $31/32$ 5-half-life steady-state attainment. |
| Theorem 5 (AUC invariance) | `Formal.Biophysics.PKCompartment.clearance_auc_invar` | Interval-invariant $\mathrm{AUC}_\tau = D/\mathrm{CL}$ and $C_{\mathrm{avg}} = D/(\mathrm{CL}\cdot\tau)$. |
