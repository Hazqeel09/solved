# Rounding-error bounds in a floating-point format model, with abstract-grid and recurrence lemmas

## Setting

**Format model** (Higham 2002, Sec. 2.1): `F = (beta, p, emin, emax)`, `beta >= 2`, `p >= 1`. Finite numbers are `m beta^(e-p)` with integer `|m| < beta^p`, `emin <= e <= emax` (normal and subnormal). `IsRN(x, r)`: `r` is a finite number at least as close to `x` as every finite number (any tie-breaking; no overflow rule). Unit roundoff `u = beta^(1-p)/2`. Normal range: `beta^(emin-1) <= |x| < beta^(emax-1)` (the top binade is excluded for simplicity). **Not modelled:** infinities, NaN, signed zero, overflow, subnormal relative error, hardware tie rules.

**Abstract grid**: `u Z` for a spacing `u > 0`; "ULP" there is only this spacing, not an IEEE quantity.

## Results

A. Format model (`Formal.Stats.PrecisionDrift.FPFormat.*`)
1. (Higham 2002, Thm 2.2) standard model: normal `x`, `IsRN x r` implies `|r - x| <= u|x|` and `r = x(1+delta)`, `|delta| <= u`. `rn_relative_error`, `rn_standard_model`.
2. (Elementary; no specific reference) Stagnation: `w` finite with `|w| >= beta^k`, `|Delta| < beta^(k-p)/2`, `IsRN (w + Delta) r` implies `r = w`. `stagnation`. (`beta^(k-p)` is the spacing just *below* `beta^k`, so the threshold is conservative above `w`; that it cannot be enlarged at `w = beta^k` is shown by a tie in the Python tests, not proved in Lean.)
3. (Higham 2002, Sec. 3.1 with Lemma 3.1) floating-point product: if `P_0 = a_0`, `P_{i+1}` is a round-to-nearest of `P_i a_{i+1}`, all exact intermediate products are in the normal range and `n u < 1`, then `|P_n - prod_{i<=n} a_i| <= (n u/(1-n u)) |prod a_i|`. `fl_product_error`.
4. (Elementary consequence of 1) Double rounding, relative form: `x` normal for `F'`, first rounding `x1` of `x` in `F'`, normal for `F`, `x2` a rounding of `x1` in `F`: `|x2 - x| <= (u' + u + u'u)|x|`. `double_rounding_relative`.

B. Real-analysis lemmas (no rounding model)
5. (Higham 2002, Lemma 3.1, case rho_k = +1) `|delta_k| <= u`, `K u < 1` implies `|prod(1+delta_k) - 1| <= K u/(1-K u)`. `higham_gamma_error_bound`.
6. (Standard recurrence unrolling) `e_0 <= eps_1`, `e_{s+1} <= L_s e_s + u_2 M_s`, `L_s >= 0` implies `e_S <= eps_1 prod L + u_2 sum M_s prod_{j>s} L_j`. `two_stage_error_recurrence`.
7. (Standard geometric-series bound) `e_{k+1} <= rho e_k + eta`, `0 <= rho < 1` implies `e_K <= rho^K e_0 + (1-rho^K)/(1-rho) eta <= rho^K e_0 + eta/(1-rho)`. `contractive_fixed_point_err`.

C. Abstract uniform grid
8. (Elementary) `|Delta| < u/2` implies `w + Delta` is strictly closer to `w` than to any other `w + k u`, `k` a nonzero integer. `uniform_grid_stagnation` (renamed from `sub_ulp_stagnation_wall`).
9. (Elementary) For spacings `Delta, delta > 0`: single rounding to `Delta Z` has error `<= Delta/2`; two stages with errors `<= delta/2`, `<= Delta/2` give `<= (Delta+delta)/2`; and there exist reals meeting the two error bounds with total error `(Delta+delta)/2 > Delta/2`. `double_vs_single_grid_rounding` (renamed). These reals are only constrained by the error bounds.
10. (Elementary; new witness computation, no novelty claimed) Round-to-nearest witness: for integer `M >= 1`, `delta > 0`, `Delta = 2 M delta`, `x = Delta/2 - delta/2`: `x1 = Delta/2` is a nearest point of `delta Z` to `x`, `x2 = Delta` a nearest point of `Delta Z` to `x1`, `|x2 - x| = (Delta+delta)/2` (both steps are ties). `double_rounding_grid_witness`.

## Proofs

1. Choose `k` with `beta^k <= |x| < beta^(k+1)` (`Int.log`); `y = round(x/s) s` with `s = beta^(k+1-p)` is within `s/2` of `x`, and is a finite number (if `|round(x/s)| = beta^p` it equals `+-beta^(p-1) beta^(k+2-p)`, using `k+2 <= emax`); `IsRN` gives `|x - r| <= |x - y| <= s/2 <= u|x|` since `|x| >= beta^k`. 2. Finite numbers with `|y| >= beta^(k-1)` are integer multiples of `beta^(k-p)`; two distinct ones differ by `>= beta^(k-p)`; if `|y| < beta^(k-1)` then `|y - w| > beta^k - beta^(k-1) >= beta^(k-p)`. A different nearest point `r` would be at distance `> beta^(k-p)/2 > |Delta|` from `w + Delta`, contradicting that `w` is finite. 3. Standard model at each step, induction `P_m = prod_{i<=m} a_i prod_{i<m}(1+delta_i)`, then (5). 4. Two applications of (1) and `|delta' + delta + delta' delta| <= u' + u + u'u`. 5. Induction on `K`: `|P(1+d) - 1| <= |P-1|(1+u) + u`. 6, 7. Induction. 8. Triangle inequality. 9. Triangle inequality; witness `x = Delta/2 - delta/2`, `x1 = Delta/2`, `x2 = Delta`. 10. Distances to integer grid points are computed directly.

## Novelty and prior work

Known: Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed. (2002), doi:10.1137/1.9780898718027: Thm 2.2, Lemma 3.1, Sec. 3.1; double rounding is a classical phenomenon (no specific reference verified here). Everything is a re-derivation in a stated model; no novelty is claimed. Mathlib's `Mathlib/Data/FP/Basic.lean` is a computational float implementation without error-bound theorems, so it was not reusable (checked 2026-12-06).

## Verification

Lean `formal/Formal/Stats/PrecisionDrift.lean`. Python `tests/test_precision_drift.py` enumerates every number of small formats (`beta = 2, 10`) and finds nearest elements by brute force (all tie choices), checking the standard model, stagnation (including the tie at `w = beta^k` showing the threshold is not improvable there), floating-point product error with exact Fraction arithmetic, relative double-rounding bounds for nested formats, a case where double rounding differs from single rounding, the grid witness and recurrence closed forms against iterated recurrences.

## Scope and limitations

Format model only as stated above; the normal range excludes `|x| >= beta^(emax-1)` and the subnormal range; sharpness of the standard-model bound and of the gamma bound is not claimed (tests show it is not attained at `delta_k = u`). Double rounding result 4 is an upper bound, not shown attained in the floating-point model; attainment is shown only on abstract grids (10).
