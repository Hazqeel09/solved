# Gaussian-chain loop entropy term and the constant-ΔCp Gibbs–Helmholtz stability curve

## Setting

**Modelling assumptions (definitions, not derived):**

- Loop entropy `ΔS(n) = -(3/2) R ln n` up to an additive constant that does not depend on `n`: the Gaussian-chain ring-closure law, closure probability proportional to `n^(-3/2)` (Jacobson & Stockmayer 1950). Excluded volume changes the exponent; not treated.
- Stability curve with constant heat-capacity change `ΔCp`: `ΔG(T) = ΔHm (1 - T/Tm) - ΔCp ((Tm - T) + T ln(T/Tm))`, the free energy of unfolded minus folded (Becktel & Schellman 1987; Privalov 1990), so `ΔG(Tm) = 0`.
- `ΔG'(T) = -ΔHm/Tm - ΔCp ln(T/Tm)`, `Ts = Tm exp(-ΔHm/(Tm ΔCp))`.

Real parameters; `Tm > 0`, `T > 0`.

## Results

1. `1 <= n1 < n2`, `R > 0`: `ΔS(n2) < ΔS(n1) <= 0`, and `ΔS(n1) - ΔS(n2) = (3/2) R ln(n2/n1)`. `jacobson_loop_mono`.
2. `R > 0`, `0 < T1 < T2`, `1 < n1 < n2`: the free-energy term `-T ΔS(n) = T (3/2) R ln n` is positive, strictly increasing in `T` and in `n`. `cyclize_ddg_cost`. **Interpretation caveat:** this is the entropic cost of closing the loop. A cross-link raises the stability of a folded protein only through the reduced entropy of the unfolded state, if the folded state is unaffected; that assumption is not formalized.
3. `ΔCp > 0`: `ΔG'` is the derivative of `ΔG` (`gibbs_helm_hasDerivAt`); `ΔG'(Ts) = 0`; for every `T > 0`, `ΔG(T) <= ΔG(Ts)` with strict inequality when `T != Ts`; and `ΔG(Ts) - ΔG(T) = ΔCp T (Ts/T - 1 - ln(Ts/T))`. `gibbs_helm_max_temp`, `gibbs_helm_hasDerivAt`. So `Ts` is the unique global maximiser over `T > 0`.
4. `ΔCp > 0`: `ΔG'` has derivative `-ΔCp/T < 0` and is strictly decreasing. `gibbs_helm_second_deriv`.
5. `ΔG(Tm) = 0` (`gibbs_helm_at_Tm`); `ΔG` is strictly increasing on `(0, Ts]` and strictly decreasing on `[Ts, ∞)`. `gibbs_helm_monotone_pieces`.
6. **Cold denaturation.** `ΔCp > 0`, `ΔHm > 0` (so `Ts < Tm`), and suppose `ΔG(T0) < 0` for some `0 < T0 < Ts` (hypothesis). Then there is `Tc` in `(T0, Ts)` with `ΔG(Tc) = 0`, `ΔG < 0` on `(0, Tc)`, `ΔG > 0` on `(Tc, Tm)`, `ΔG < 0` on `(Tm, ∞)`. `cold_denaturation`.
7. **Linear shift** (`ΔCp` neglected): `ΔHm = ΔSm Tm`, `ΔSm > 0`, constant `ΔΔG > 0`: `ΔG(T) = ΔSm (Tm - T)` and `ΔG(T) + ΔΔG = 0 <=> T = Tm + ΔΔG/ΔSm`, so `Tm` rises by `ΔΔG/ΔSm > 0`. `tm_linear_shift`.
8. **Entropic shift**: for `0 < c < ΔSm`, `ΔSm (Tm - T) + c T = 0 <=> T = ΔSm Tm/(ΔSm - c)`, and this root exceeds `Tm`. `tm_entropic_shift`.

Lean names are in `Formal.Biophysics.LoopEntropy`.

## Proofs

1. `ln` is strictly increasing and nonnegative on `[1,∞)`; `ln(n2/n1) = ln n2 - ln n1`.
2. `ln n > 0` for `n > 1`; products of positives.
3. Derivative: product and chain rule for `T ln(T/Tm)`. `ΔG(Ts) - ΔG(T)` is computed by substituting `ΔHm/Tm = -ΔCp ln(Ts/Tm)` (definition of `Ts`) and `ln(Ts/T) = ln(Ts/Tm) - ln(T/Tm)`. Then `x - 1 - ln x >= 0` with equality only at `x = 1` (Mathlib `Real.log_le_sub_one_of_pos`, `Real.log_lt_sub_one_of_pos`).
4. `d/dT [-ΔHm/Tm - ΔCp ln(T/Tm)] = -ΔCp/T`; `ln` increasing.
5. `ΔG'(T) = ΔCp (ln(Ts/Tm) - ln(T/Tm))` is positive for `T < Ts` and negative for `T > Ts`; use Mathlib `strictMonoOn_of_deriv_pos` and `strictAntiOn_of_deriv_neg`. `ΔG(Tm) = 0` by direct substitution.
6. `ΔG(Tm) = 0` and `Ts < Tm` (since `ΔHm > 0`) give `ΔG(Ts) > ΔG(Tm) = 0` by strict decrease. `ΔG(T0) < 0 < ΔG(Ts)` and continuity on `[T0, Ts]` give a zero by the intermediate value theorem, in the open interval; the sign statements follow from the monotone pieces and `ΔG(Tc) = ΔG(Tm) = 0`.
7. With `ΔCp = 0` and `ΔHm = ΔSm Tm`, `ΔG(T) = ΔSm Tm (1 - T/Tm) = ΔSm (Tm - T)`.
8. Solve the linear equation; the root exceeds `Tm` since `ΔSm - c < ΔSm`.

## Novelty and prior work

Known. Loop entropy exponent: Jacobson & Stockmayer 1950 (title verified via Crossref); Poland & Scheraga 1966 for the loop exponent in melting-transition models. Stability curve and `Ts`: Becktel & Schellman 1987 ("Protein stability curves"); cold denaturation: Privalov 1990. The Lean content is a formal proof of the calculus consequences; none of it is claimed as new.

Search record (2026-12-06): repository grep (`gibbsHelm` appears only in this module); Mathlib grep (nothing); web search for Lean formalizations (nothing found). The search may be incomplete. Attributions for specific equations in the cited papers were not re-read in full text.

## Verification

`formal/Formal/Biophysics/LoopEntropy.lean`. `tests/test_loop_entropy.py` recomputes `ΔG` from Kirchhoff's relations by numerical integration (mpmath), checks `ΔG'` by central differences, finds the maximiser by ternary search, locates the cold-denaturation zero by 50-digit bisection and checks the sign pattern and the case `ΔHm >= ΔCp Tm` (no zero), and finds the `Tm` shift by exact bisection.

## Scope and limitations

- Constant `ΔCp`; two-state folding; Gaussian chain without excluded volume. Real proteins deviate.
- Result 6 assumes `ΔG(T0) < 0` for some `T0 < Ts`. Such `T0` exists iff `ΔHm < ΔCp Tm`: as `T → 0+`, `T ln T → 0`, so `ΔG(T) → ΔHm - ΔCp Tm`; if this limit is negative, take `T0` small; if it is `>= 0`, then `ΔG` is strictly increasing on `(0, Ts]` (Result 5), so `ΔG > ΔHm - ΔCp Tm >= 0` there. This short argument is not formalized; the Python tests check the criterion numerically.
- The cross-link stabilisation interpretation of Result 2 is a modelling assumption.
