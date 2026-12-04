# Statement Correspondence — `sagawa-ueda-carnot-thermo`

Formalized in [InfoThermo.lean](../../formal/Formal/Physics/InfoThermo.lean) under namespace `Formal.Physics.InfoThermo`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Landauer erasure) | `Formal.Physics.InfoThermo.landauer_erasure_lb` | Positivity and strict monotonicity of $n k_B T \ln 2$. |
| Theorem 2 (Carnot ceiling) | `Formal.Physics.InfoThermo.carnot_clausius_cap` | Clausius bound $\eta \le 1 - T_C/T_H$ with reversibility iff equality. |
| Theorem 3 (Curzon-Ahlborn) | `Formal.Physics.InfoThermo.curzon_ahlborn_maxp` | Exact global max power at $\eta_{\mathrm{CA}} = 1 - \sqrt{T_C/T_H} < \eta_C$. |
| Theorem 4 (Sagawa-Ueda) | `Formal.Physics.InfoThermo.sagawa_ueda_work_cap` | Feedback work ceiling $-\Delta F + k_B T I$ and zero-info limit. |
| Theorem 5 (Maxwell demon) | `Formal.Physics.InfoThermo.maxwell_demon_cycle` | Closed-cycle restoration $W_{\mathrm{ext}} - W_{\mathrm{erase}} \le -\Delta F$. |
