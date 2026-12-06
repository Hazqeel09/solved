# One-compartment IV-bolus repeated dosing: accumulation, loading dose, concentration-window interval, steady-state AUC

## Setting

**Modelling assumptions (textbook linear pharmacokinetics; not derived from physiology):** a single well-mixed volume `V > 0`; instantaneous IV bolus of dose `D > 0` at times `0, tau, 2 tau, ...` (`tau > 0`); first-order elimination at rate `k > 0`, so between doses the concentration is multiplied by `r = exp(-k tau) in (0,1)`; each bolus adds `C0 = D/V`. `C_ss = C0/(1-r)`. Nothing here is a dosing recommendation; thresholds `C_eff < C_tox` are abstract numbers.

## Results

1. **Accumulation** (Gibaldi and Perrier, *Pharmacokinetics*, 2nd ed., ch. 3, accumulation factor `1/(1-r)`). If post-dose concentrations satisfy `p_0 = 0`, `p_{n+1} = p_n r + C0`, then `p_n = C0 (1 - r^n)/(1 - r) < C_ss` for all `n`, and the steady-state peak-to-trough ratio is `C_ss/(C_ss r) = exp(k tau)`. Lean: `Formal.Biophysics.PKCompartment.bolus_accumulation`.
2. **Loading dose.** `D_L = D/(1-r)` satisfies `D_L/V = C_ss`, and `C_ss r + D/V = C_ss` (the steady-state peak is a fixed point of the dosing map). Lean: `Formal.Biophysics.PKCompartment.loading_dose_steady_state`.
3. **Concentration-window condition.** For `0 < C_eff < C_tox`: a dose `D > 0` with steady-state trough `C_ss r >= C_eff` and peak `C_ss <= C_tox` exists iff `tau <= ln(C_tox/C_eff)/k`. (b) For a given `D`, both inequalities hold iff `C_eff V (1-r)/r <= D <= C_tox V (1-r)`. Lean: `Formal.Biophysics.PKCompartment.therapeutic_interval_iff`, `Formal.Biophysics.PKCompartment.therapeutic_dose_interval`.
4. **Half-life accumulation.** With `t_half = ln 2/k`: if `n tau = m t_half` for naturals `n, m`, then `1 - r^n = 1 - (1/2)^m`, i.e. by Result 1 the `n`-th peak is the fraction `1 - 2^{-m}` of `C_ss`; for `m = 5` this is `31/32`. Lean: `Formal.Biophysics.PKCompartment.half_life_accumulation`.
5. **Steady-state AUC.** With steady-state concentration `C(t) = C_ss exp(-k t)` on `[0, tau]`: `int_0^tau C(t) dt = D/(k V) = D/CL`, `CL = kV`, for every `tau > 0` (so the average concentration over the interval is `D/(CL tau)`). Lean: `Formal.Biophysics.PKCompartment.steady_state_auc_integral`.

## Proofs

**1.** Induction: `p_n (1-r) = C0 (1 - r^n)`. Since `r^n > 0`, `p_n < C0/(1-r)`. `C_ss/(C_ss r) = 1/r = exp(k tau)`. **2.** `D_L/V = (D/V)/(1-r)`; `C_ss r + C0 = C0 (r/(1-r) + 1) = C_ss`. **3.** Peak `C_ss <= C_tox` and trough `C_ss r >= C_eff` give `C_eff <= C_tox r`, i.e. `exp(-k tau) >= C_eff/C_tox`, i.e. `tau <= ln(C_tox/C_eff)/k`; conversely `D = C_tox V (1-r)` gives `C_ss = C_tox` and trough `C_tox r >= C_eff`. For (b), rearrange the two inequalities in `D`. Remark (not formalized as such): the interval is non-empty iff `r >= C_eff/C_tox` and collapses to one dose exactly at `tau = ln(C_tox/C_eff)/k`; this is checked by the Python tests. **4.** `r^n = exp(-k n tau) = exp(-m ln 2) = 2^{-m}`. **5.** `int_0^tau exp(-kt) dt = (1 - r)/k`, so the integral is `C_ss (1-r)/k = (D/V)/k`. In Lean the integral is the interval integral, proved by the fundamental theorem of calculus.

## Novelty and prior work

Known; no novelty is claimed. All five results are standard textbook one-compartment pharmacokinetics (Gibaldi and Perrier 1982 (doi 10.1201/b14095); Rowland and Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*; Wagner 1968 for a review). The earlier entry framed Results 3 and 4 as clinical "therapeutic windows" and a "5-half-life rule"; those are textbook rules of thumb, and the mathematics here only establishes the stated inequalities and identities in the model above. No clinical benefit or dosing claim is made.

## Verification

Lean module `formal/Formal/Biophysics/PKCompartment.lean`. Python (`solved/pk_compartment.py`, `tests/test_pk_compartment.py`): the recursion versus the closed form with exact `Fraction` arithmetic on seeded random parameters; an independent superposition-of-decaying-boluses oracle with 40-digit mpmath (labelled as a numerical sanity check); loading-dose fixed point; a scan over doses confirming the admissible-dose interval and its boundary case (empty, single dose); half-life fractions via mpmath; symbolic (sympy) and numerical (mpmath quadrature) AUC, checked for several `tau`; validation of `r`, dose, volume, thresholds.

## Scope and limitations

One compartment, IV bolus, linear kinetics, equal doses at equal intervals, instantaneous distribution. Not covered: oral absorption, infusions, multi-compartment models, saturable (Michaelis-Menten) elimination, variability, pharmacodynamics, any clinical use. The accumulation result describes peaks only at dosing times.
