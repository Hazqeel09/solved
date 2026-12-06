# Correlation transitivity cone, mediation identity, Simpson reversal and Manski bounds

## Setting

- Finite weighted probability space `(s, w)`, `w_i >= 0`; `<f, g> = sum_i w_i f_i g_i`. "Standardized" means `<f, f> = 1` and mean zero (the Lean cone statement uses only `<f, f> = 1`).
- `rho_TS = <T, S>`, `rho_SY = <S, Y>`, `rho_TY = <T, Y>`.
- Manski model (modelling assumption): an outcome in `[a, b]`, `a < b`, is missing for a fraction `q_j` of arm `j`; the observed-part mean `mu_obs_j` is identified, the missing-part mean `mu_mis_j` is an arbitrary number in `[a, b]`; `mu_j = (1 - q_j) mu_obs_j + q_j mu_mis_j`.
- Confounding (modelling assumption): `tau_naive = tau + gamma rho_TU` with `|rho_TU| <= 1`.

This entry is about correlations and elementary arithmetic. It is **not** the causal surrogate paradox of Chen, Geng and Jia (2007) (potential outcomes, criteria for surrogate end points), which is not formalized.

## Results

1. (Correlation transitivity cone; Olkin 1981; Langford, Schwertman and Owens 2001) `Formal.Stats.SurrogateParadox.correlation_transitivity_cone`.
   (a) If `<T,T> = <S,S> = <Y,Y> = 1`, then `(rho_TY - rho_TS rho_SY)^2 <= (1 - rho_TS^2)(1 - rho_SY^2)`, hence `rho_TS rho_SY - r <= rho_TY <= rho_TS rho_SY + r` with `r = sqrt((1 - rho_TS^2)(1 - rho_SY^2))`.
   (b) If `0 < rho_TS, rho_SY <= 1` and `rho_TS^2 + rho_SY^2 > 1`, every `rho_TY` satisfying the cone inequality is `> 0`.
   (c) For all `rho_TS, rho_SY` in `(0, 1)` with `rho_TS^2 + rho_SY^2 <= 1` there exist `T, S, Y : Fin 4 -> R` with uniform weights, mean zero, unit variance, the given `rho_TS, rho_SY`, and `rho_TY = rho_TS rho_SY - r <= 0` (`< 0` when the sum of squares is `< 1`). So the lower endpoint of (a) is attained exactly in this range and positivity of `rho_TY` is forced iff `rho_TS^2 + rho_SY^2 > 1`.
2. (Mediation identity; standard least-squares algebra) `mediation_prentice_decomp`. Hypothesis `horth` (the defining normal equation, so the identity is that equation divided by `<T,T>`; the content is algebra plus the sign corollaries): `beta_YS.T, beta_YT.S` satisfy the `T`-normal equation of the regression of `Y` on `(S, T)`, i.e. `<Y - beta_YS.T S - beta_YT.S T, T> = 0`, and `<T,T> > 0`. Then `beta_YT = beta_YS.T beta_ST + beta_YT.S` (`beta_YT = <Y,T>/<T,T>`, `beta_ST = <S,T>/<T,T>`); if `beta_YT.S = 0` and `beta_YS.T, beta_ST > 0` then `beta_YT > 0`; `beta_YT < 0` iff `beta_YT.S < -beta_YS.T beta_ST`.
3. (Simpson aggregation; Simpson 1951; two strata) `simpson_reversal_cone`. For `delta_1, delta_2 > 0`, `p, q in [0,1]`, `Delta_agg = [p(b_1+delta_1) + (1-p)(b_2+delta_2)] - [q b_1 + (1-q) b_2] = p delta_1 + (1-p) delta_2 + (p-q)(b_1-b_2)`. If `p = q` then `Delta_agg >= min(delta_1, delta_2) > 0`. If `Delta_agg < 0` then `b_1 != b_2` and `min(delta_1,delta_2)/|b_1-b_2| < |p-q|` (a necessary condition; tightness is not claimed). If `delta_2 < b_1 - b_2` then the case `p = 0, q = 1` gives `Delta_agg < 0` (one witness).
4. (Manski worst-case bounds; Manski 1989, 1990) `manski_partial_id_bounds`. In the Manski model with `lo_j = (1-q_j) mu_obs_j + q_j a`, `hi_j = (1-q_j) mu_obs_j + q_j b`: `lo_1 <= mu_1 <= hi_1`, `hi_1 - lo_1 = (b-a) q_1`; `lo_1 - hi_0 <= mu_1 - mu_0 <= hi_1 - lo_0` with width `(b-a)(q_1+q_0)`; `0 < lo_1 - hi_0` iff `b - a < (1-q_1)(mu_obs_1 - a) + (1-q_0)(b - mu_obs_0)`; if `q_1 + q_0 >= 1` then `lo_1 - hi_0 <= 0`. Attainment (fixed witnesses): the missing means `(a, b)` give `lo_1 - hi_0`, `(b, a)` give `hi_1 - lo_0`, `a` gives `lo_1`, `b` gives `hi_1`; these are admissible since `a <= a <= b`, `a <= b <= b`. Intermediate values are not claimed in Lean (they follow by taking `mu_mis` between the endpoints).
5. (Remark; elementary) `confounding_bias_threshold`. If `tau_naive = tau + gamma rho_TU`, `|rho_TU| <= 1`, `tau_naive > 0`, `tau <= 0`, then `tau_naive <= gamma rho_TU <= |gamma|`. This is arithmetic on the modelled identity and has no causal content by itself.

## Proofs

1(a) Put `u = T - rho_TS S`, `v = Y - rho_SY S`. Expanding with `<S,S> = 1` gives `<u,u> = 1 - rho_TS^2`, `<v,v> = 1 - rho_SY^2`, `<u,v> = rho_TY - rho_TS rho_SY`. Weighted Cauchy-Schwarz (`w >= 0`) gives `<u,v>^2 <= <u,u><v,v>`; the endpoints follow from `x^2 <= r^2`. This is the positive semidefiniteness of the 3x3 correlation matrix (Olkin 1981). (b) `(rho_TS rho_SY)^2 - (1-rho_TS^2)(1-rho_SY^2) = rho_TS^2 + rho_SY^2 - 1 > 0`, so `|rho_TY - rho_TS rho_SY| < rho_TS rho_SY`, hence `rho_TY > 0`. (c) Take `S = (1,1,-1,-1)`, `Z = (1,-1,1,-1)`, `T = rho_TS S + sqrt(1-rho_TS^2) Z`, `Y = rho_SY S - sqrt(1-rho_SY^2) Z` (this is a proof construction; the Lean statement is existential). `S, Z` are orthonormal and mean zero, so all moments follow; `rho_TY = rho_TS rho_SY - sqrt(1-rho_TS^2) sqrt(1-rho_SY^2)`, which is `<= 0` iff `(rho_TS rho_SY)^2 <= (1-rho_TS^2)(1-rho_SY^2)` iff `rho_TS^2 + rho_SY^2 <= 1`.

2 From `horth`: `<Y,T> = beta_YS.T <S,T> + beta_YT.S <T,T>`; divide by `<T,T>`. The sign statements are immediate.

3 Direct algebra for the identity. For `p = q` the cross term vanishes and `p delta_1 + (1-p) delta_2 >= min`. If `Delta_agg < 0` then `p delta_1 + (1-p)delta_2 < -(p-q)(b_1-b_2) <= |p-q||b_1-b_2|`, so `min < |p-q||b_1-b_2|`, forcing `b_1 != b_2`. Witness: `p=0, q=1` gives `Delta_agg = delta_2 - (b_1 - b_2)`.

4 `mu_mis_j in [a,b]` gives `lo_j <= mu_j <= hi_j` since `q_j >= 0`. Widths and the iff are algebra from `lo_1 - hi_0 = (1-q_1)(mu_obs_1-a) + (1-q_0)(b-mu_obs_0) - (b-a)`. For `q_1+q_0 >= 1`: `(1-q_1)(mu_obs_1-a) <= (1-q_1)(b-a)`, `(1-q_0)(b-mu_obs_0) <= (1-q_0)(b-a)`, sum `<= (2-q_1-q_0)(b-a) <= b-a`. Attainment: substitute the stated witnesses. In the mean parametrization this is definitional: the content is only that `a` and `b` are admissible missing-part means, not a statement about joint distributions.

5 `tau_naive - tau = gamma rho_TU >= tau_naive`, and `gamma rho_TU <= |gamma||rho_TU| <= |gamma|`.

## Novelty and prior work

Known. Results 1 and 3 to 5 are classical (Olkin 1981; Langford et al. 2001; Simpson 1951; Manski 1989/1990); Result 2 is least-squares algebra (cf. Prentice 1989 for the surrogate criterion). The 4-point witness with attained endpoint is the standard extremal example for correlation transitivity. Novelty: known. No new claim is made; no literature search record is needed beyond the citations.

## Verification

Lean: `formal/Formal/Stats/SurrogateParadox.lean`. Python (`solved/surrogate_paradox.py`, `tests/test_surrogate_paradox.py`): exhaustive exact check of the covariance form of the cone on all 27^3 triples over 3 points; the exact 4-point witness for Pythagorean pairs; a grid check that `rho_TY = 0` is feasible iff `rho_TS^2 + rho_SY^2 <= 1`; the mediation identity from solved 2x2 normal equations (and its failure otherwise); the Simpson identity from raw cell counts and a grid check of the necessary condition; the Manski interval from enumeration over missing-part pmfs on a grid.

## Scope and limitations

- Not the causal surrogate paradox (potential outcomes, principal surrogacy). Not formalized.
- Result 2 is conditional on the stated normal equation. Result 5 is a remark.
- Result 3's necessary condition is not claimed tight.
- Manski attainment (Result 4) is definitional in the stated parametrization.
- Result 4 treats `q_j`, `mu_obs_j` as known; no sampling error.
