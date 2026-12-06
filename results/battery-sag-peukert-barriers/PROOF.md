# Battery equivalent circuit: maximum power transfer with uniqueness, and constant-current optimality under Peukert's law

## Setting

Thevenin source: open-circuit voltage `Voc > 0`, internal resistance `Rint > 0`. Load power as a function of current is `P(I) = I(Voc - I Rint)`; as a function of load resistance `R > 0` it is `P(R) = Voc² R/(R+Rint)²`. Peukert's law (W. Peukert, "Über die Abhängigkeit der Kapazität von der Entladestromstärke bei Bleiakkumulatoren", *Elektrotechnische Zeitschrift* 20, 1897; see Doerffel & Sharkh 2006) is a **modelling assumption**: at constant current `I` the runtime is `C_p/I^k` with `k > 1`, i.e. the capacity drain rate is `I^k/C_p`; a time-varying current is assumed to drain `∫ I(t)^k dt / C_p` (quasi-static assumption). The theorem on slots below treats that drain functional as given; it does not derive Peukert's law from electrochemistry, and the law is known to be an approximation (Doerffel & Sharkh).

## Results

1. **Maximum power transfer, current form** (the maximum power transfer theorem, a standard circuit-theory result; no specific textbook locator is given here). `P(I) = Pmax - Rint (I - I*)²` with `I* = Voc/(2Rint)`, `Pmax = Voc²/(4Rint)`; so `P(I) ≤ Pmax`, `P(I*) = Pmax`, and `P(I) = Pmax ⟺ I = I*`. Lean: `Formal.Physics.BatterySag.max_power_transfer`.
2. **Maximum power transfer, load form.** For `Voc, Rint, R > 0`: `Voc² R/(R+Rint)² ≤ Voc²/(4Rint)` with equality iff `R = Rint`; efficiency `R/(R+Rint)` equals `1/2` at `R = Rint` and is strictly increasing in `R`. Lean: `Formal.Physics.BatterySag.max_power_transfer_load`.
3. **Constant current is Peukert-optimal** (Jensen 1906). Let `k > 1`, finite nonempty slot set, slot lengths `τ_i > 0`, currents `I_i ≥ 0`, `T = Στ_i`, `Q = Στ_i I_i`. Then `T (Q/T)^k ≤ Σ τ_i I_i^k`, with equality iff all `I_i` are equal. Lean: `Formal.Physics.BatterySag.peukert_constant_current_optimal`.
4. **Elementary leftovers (relabelled).** (a) efficiency `1 - I Rint/Voc` strictly decreases in `I`, equals `1/2` at `I*`: `Formal.Physics.BatterySag.elec_efficiency_law`. (b) For `0<s<1`: `(1-s)² < 1-s` and `1-(1-s)² = s(2-s) > s`: `Formal.Physics.BatterySag.thrust_sag_collapse`. (c) For `k>1`, `I0<I1<I2`: `C0 (I0/I)^{k-1}` strictly decreases: `Formal.Physics.BatterySag.peukert_cap_decay`. (d) `Ph(T-ts)+Ps ts` is affine increasing in `ts` when `Ph<Ps`: `Formal.Physics.BatterySag.sprint_hover_trade`.

## Proofs

**1.** `I(Voc - I Rint) = Voc²/(4Rint) - Rint (I - Voc/(2Rint))²` by expanding; the square is nonnegative and vanishes iff `I = I*` (as `Rint > 0`).

**2.** `Voc²/(4Rint) - Voc² R/(R+Rint)² = Voc²(R-Rint)²/(4Rint(R+Rint)²) ≥ 0`, zero iff `R = Rint`. `R/(R+Rint)` increasing: cross-multiplying, `R(R'+Rint) < R'(R+Rint) ⟺ R < R'`. At `R = Rint` it is `1/2`.

**3.** `x ↦ x^k` is strictly convex on `[0,∞)` for `k > 1` (Mathlib `strictConvexOn_rpow`). Apply Jensen with weights `τ_i/T` and points `I_i`: `(Σ(τ_i/T) I_i)^k ≤ Σ(τ_i/T) I_i^k`, with equality iff all points coincide (Mathlib `StrictConvexOn.map_sum_eq_iff_of_pos`). Multiply by `T`.

**4.** Direct algebra and monotonicity of `rpow` (`Real.rpow_lt_rpow`).

## Novelty and prior work

`novelty` = **known**. Results 1-2 are the classical maximum power transfer theorem. Result 3 is Jensen's inequality (J. L. W. V. Jensen, "Sur les fonctions convexes et les inégalités entre les valeurs moyennes", Acta Mathematica 30, 1906) applied to the Peukert drain functional. A possibly related precedent on battery-aware load shaping (Pedram & Wu, "Design considerations for battery-powered electronics", DAC 1999) was not checked, so no statement about it is made; no priority is claimed. Search (2026-12-06, may be incomplete): Crossref and web search on Peukert's law and variable-load discharge; Mathlib for `peukert`/`max_power` (none). The earlier "hover-vs-sprint" and "thrust sag" statements are elementary algebra, kept only as labelled leftovers.

## Verification

Lean: `formal/Formal/Physics/BatterySag.lean`. Python: `solved/battery_sag.py`, `tests/test_battery_sag.py`: exact `Fraction` brute-force search over a grid of load resistances (maximizer is `Rint`); brute-force scan over two-slot current splits for integer `k = 2,3,4` confirming the constant profile minimizes the exact drain; equality only for constant currents; randomized property test (fixed seed); validation.

## Scope and limitations

Peukert's law and the quasi-static drain functional are modelling assumptions; no claim about real cells (temperature, recovery effects, state of charge dependence). Real exponent `k` is formalized; Python checks integer `k ≥ 2` only. Not claimed: optimality over constrained current/power-limited profiles, or any electrochemical derivation.
