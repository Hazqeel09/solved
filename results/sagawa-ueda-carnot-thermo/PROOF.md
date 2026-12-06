# Clausius-Carnot, Curzon-Ahlborn, and finite-state Landauer-type and Sagawa-Ueda-type work bounds

## Setting

**Part A.** Reservoirs `0 < T_C < T_H`, heat input `Q_H > 0`, heat rejection `Q_C`. The Clausius inequality `Q_H/T_H <= Q_C/T_C` is a *hypothesis*. The reduced Curzon-Ahlborn power `P(x) = (K/2)((T_H+T_C) - (T_H x + T_C/x))`, `K > 0`, `x > 0`, is taken as the *definition* of the model (modelling assumption; its derivation from endoreversible heat transfer is not formalized).

**Part B.** A system with a finite set `X` of microstates, temperature `kT > 0`, Hamiltonians `H : X -> R`. `Z(H) = sum_x exp(-H(x)/kT)`, Gibbs state `pi_H(x) = exp(-H(x)/kT)/Z(H)`, `F_eq(H) = -kT log Z(H)`, entropy `S(p) = -sum p log p` (nats), nonequilibrium free energy `F(p;H) = <H>_p - kT S(p)`. Mutual information `I(X;Y) = sum P log(P/(P_X P_Y))`.

Modelling assumptions for the two protocols (taken as the definition of the work, not derived):
* a *quench* changes the Hamiltonian instantaneously at fixed microstate, so the work input on state `q` is `<H' - H>_q`;
* *relaxation* in contact with the bath exchanges heat only and produces the Gibbs state of the current Hamiltonian;
* a *quasi-static* isothermal change between Hamiltonians, with the system in equilibrium, requires work input `F_eq(final) - F_eq(initial)`.

**Landauer-type protocol** for a state `p` and a strictly positive target `p'`: quench `H -> H' = -kT log p'`, relax (the Gibbs state of `H'` is `p'`), quench back `H' -> H`.

**Feedback protocol** for a joint law `P(x,y)` of the initial microstate and a measurement outcome, an initial Hamiltonian `H_0` and outcome-dependent Hamiltonians `H_y`: quench `H_0 -> H_y`, relax, return quasi-statically to `H_0`. The extracted work on the trajectory `(x,y)` is `w(x,y) = (H_0(x) - H_y(x)) + (F_eq(H_y) - F_eq(H_0))`.

## Results

1. (Clausius implies the Carnot ceiling; Callen, *Thermodynamics*, Ch. 4.) If `0 < T_C < T_H`, `Q_H > 0`, `Q_H/T_H <= Q_C/T_C`, then `0 < 1 - T_C/T_H < 1`, `(Q_H - Q_C)/Q_H <= 1 - T_C/T_H`, with equality iff `Q_H/T_H = Q_C/T_C`. `carnot_clausius_cap`.
2. (Curzon and Ahlborn 1975, reduced model.) With `x* = sqrt(T_C/T_H)`: `P(x) <= P(x*)` for all `x > 0`; `P(x) = P(x*)` implies `x = x*`; `P(x*) = (K/2)(sqrt T_H - sqrt T_C)^2`; `0 < 1 - x* < 1 - T_C/T_H`. `curzon_ahlborn_maxp`.
3. (Landauer-type bound for the quench-relax-quench protocol; the fact `W >= Delta F_neq` is the generalized second law, Esposito and Van den Broeck 2011; the explicit work bookkeeping for this protocol is elementary.) For a probability vector `p` and a strictly positive probability vector `p'` on a finite nonempty `X`, the protocol's mean work input is `W = F(p';H) - F(p;H) + kT KL(p || p')`, hence `W >= F(p';H) - F(p;H)`. `landauer_protocol_work`.
4. (Specialisation to a bit.) For `H = 0`, `p = (1/2,1/2)`, `p' = (eps, 1-eps)`, `0 < eps < 1`: `W = kT (eps - 1/2)(log eps - log(1-eps))` and `W >= kT (log 2 + eps log eps + (1-eps) log(1-eps)) = kT (log 2 - h(eps))`. For `H = 0` the heat released to the bath equals `W` (first law). `landauer_bit_protocol`.
5. (Feedback bound; cf. Sagawa and Ueda 2008, 2010; finite-state derivation by the Gibbs inequality.) For every joint law `P >= 0` and every `H_0, H_y`: mean extracted work `<w> <= kT (I(X;Y) + KL(P_X || pi_{H_0}))`. `feedback_work_le`.
6. (Equilibrium start.) If `P_X = pi_{H_0}` then `<w> <= kT I(X;Y)`. `feedback_work_le_mutualInfo`.
7. (Attainment in the matched case; optimal discrete feedback, Horowitz and Parrondo 2011.) If `P_X = pi_{H_0}` and `P(x,y) = P_Y(y) pi_{H_y}(x)` for all `x,y`, then `<w> = kT I(X;Y)`. `feedback_work_eq_mutualInfo_matched`.
8. (Non-vacuous attainment.) If every `P(x,y) > 0`, with `H_0 = -kT log P_X` and `H_y = -kT log P(.|y)`, then `<w> = kT I(X;Y)`. `feedback_work_eq_mutualInfo_positive`. Gibbs states have full support, so matching needs every posterior to have full support; error-free measurements (e.g. a Szilard bit with `I = ln 2`) are not covered, and for them the bound is only approached, not attained.

## Proofs

(1) From `Q_H/T_H <= Q_C/T_C`, `Q_C >= Q_H T_C/T_H`, so `(Q_H-Q_C)/Q_H = 1 - Q_C/Q_H <= 1 - T_C/T_H`; equality iff `Q_C/Q_H = T_C/T_H`, i.e. iff `Q_H/T_H = Q_C/T_C`.

(2) With `s = sqrt(T_H T_C)`, `T_H x + T_C/x - 2s = (T_H x - s)^2/(T_H x) >= 0`, so `P(x) <= (K/2)(T_H + T_C - 2s) = (K/2)(sqrt T_H - sqrt T_C)^2`. Equality forces `T_H x = s`; also `(T_H x*)^2 = T_H T_C = s^2` gives `T_H x* = s`, so `x = x*`. Finally `x* < 1`, `x* > T_C/T_H` (since `0 < r < 1` implies `r < sqrt r`).

(3) `log pi_{H'} = log p'`, so `Z(H') = sum p' = 1` and relaxation yields `p'`. Work `W = sum_x (p - p')(H' - H)`. Expanding `H' = -kT log p'` and using `kT KL(p||p') = kT sum p (log p - log p')` gives the identity (checked termwise). Gibbs' inequality `KL >= 0` (`Solved.Stats.finKL_nonneg`) finishes.

(4) Direct evaluation of `W = -kT sum (p-p') log p'` and the identity of (3) with `S(p) = log 2`.

(5) Using `kT log pi_H(x) = -H(x) + F_eq(H)`, `w(x,y) = kT (log pi_{H_y}(x) - log pi_{H_0}(x))`. For each `y` with marginal `m = P_Y(y)`, apply `sum a log(b/a) <= sum b - sum a` (from `log t <= t - 1`) with `a_x = P(x,y)`, `b_x = m pi_{H_y}(x)`: `sum_x P(x,y) log pi_{H_y}(x) <= sum_x P(x,y)(log P(x,y) - log m)`. Summing over `y` gives `<w> <= kT sum P (log P - log P_Y - log pi_0) = kT (I + KL(P_X || pi_0))`.

(8) With these Hamiltonians `pi_{H_0} = P_X` and `pi_{H_y} = P(.|y)` (`gibbs_neg_kT_log`), so (7) applies.

(6) `KL(pi_0 || pi_0) = 0`. (7) Under the matching hypotheses `P/(P_X P_Y) = pi_{H_y}/pi_{H_0}`, so `I = sum P log(pi_{H_y}/pi_{H_0}) = <w>/kT`.

## Novelty and prior work

`known`. Results 1-2 are textbook (Carnot/Clausius; Curzon and Ahlborn 1975). Result 3 is the standard nonequilibrium-free-energy form of the second law/Landauer principle for a concrete protocol (Esposito and Van den Broeck 2011; Parrondo, Horowitz and Sagawa 2015). Results 5-8 are the finite-state, classical case of the Sagawa-Ueda generalized second law with feedback (2008, 2010; Parrondo et al. 2015); the matched optimal protocol is that of Horowitz and Parrondo (New J. Phys. 13, 123019, 2011). Search record (2026-12-06): Crossref title checks for the sources below; web search "Lean formalization Landauer Sagawa-Ueda"; grep of Mathlib and this repository for `landauer`, `sagawa`: no Lean treatment found; the search may be incomplete. No novelty is claimed.

## Verification

Lean: `formal/Formal/Physics/InfoThermo.lean`, reusing `Solved.Stats.finKL_nonneg` from `Formal.Stats.Divergence`. Python (`solved/info_thermo.py`, `tests/test_info_thermo.py`): exact `Fraction` Carnot/Clausius and Curzon-Ahlborn checks including a rational maximiser; the protocols' work is computed phase by phase (energies, partition functions, free energies) in `mpmath.iv` interval arithmetic and compared with the closed forms, the bounds, the log-ratio form of `w`, and matched-feedback equality; degenerate cases (independent variables, single outcome, `H_y = H_0`, `p = p'`) and input validation.

## Scope and limitations

* Not formalized and not claimed: the universal Landauer principle (all protocols), the universal Sagawa-Ueda theorem (all feedback protocols, the integral fluctuation theorem, efficacy), Landauer's bound `kT ln 2` for exact erasure (`eps -> 0`; the protocol work diverges as `eps -> 0` while the bound tends to `kT ln 2`), closed-cycle Maxwell-demon accounting `W_ext - W_erase <= -Delta F` (the earlier theorem assumed its hypotheses and has been removed), quantum feedback, derivation of the reduced Curzon-Ahlborn power from endoreversible heat transfer.
* The bound in Results 3-4 is not tight for the stated irreversible protocol.
* Results 5-8 hold for the stated quench-relax-return protocol only.
