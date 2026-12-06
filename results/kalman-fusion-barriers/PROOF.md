# Scalar Kalman filter: Joseph-form gain, Riccati fixed point, and information-form fusion

Textbook results (Kalman 1960; Anderson and Moore 1979) formalized for the scalar random-walk model
`x_{t+1} = x_t + w_t`, `z_t = x_t + v_t`.

## Setting

Prior variance `P > 0`, measurement variance `R > 0`, process variance `Q > 0`. Modelling assumption taken
as the definition: for the update `xhat + K (z - xhat)` with independent prior error (variance `P`) and
measurement noise (variance `R`), the error variance is the Joseph form `V(K) = (1-K)^2 P + K^2 R`.
Riccati map `f(P) = P R/(P+R) + Q` (prior to prior). `P* = (Q + sqrt(Q^2 + 4 Q R))/2`.

## Results

1. (Kalman 1960; Bucy-Joseph 1968, the Joseph form) With `K* = P/(P+R)`: `V(K) = PR/(P+R) + (P+R)(K-K*)^2` for all real `K`;
   `V(K*) = PR/(P+R) < min(P,R)`; `V(K) <= V(K*) <-> K = K*` (unique minimiser); `1/V(K*) = 1/P + 1/R`.
   `kalman_gain_opt_var`, `kalman_gain_unique_and_precision`.
2. (Anderson-Moore 1979, Riccati chapter) `P*` satisfies `P* = f(P*)`, `Q < P*`, `0 < P* - Q < R`.
   `dare_steady_state_exact`.
3. (Anderson-Moore 1979, chapters on Riccati-equation convergence and stability; the contraction argument below is elementary) For `Q, R > 0`: `P* < Q + sqrt(QR)`; every `P > 0` with `f(P) = P` equals `P*`; `P*` is the larger root of
   `P^2 - QP - QR = 0` and the other root `(Q - sqrt(Q^2+4QR))/2` is negative; the closed loop
   `1 - K* = R/(P*+R)` lies in `(0,1)` (stabilising solution); with `c = R^2/(Q+R)^2 < 1`, for all `P0 >= 0` and
   `n`: `|f^{n+1}(P0) - P*| <= c^n |f(P0) - P*|`, and `f^n(P0) -> P*`.
   `dare_unique_stabilising_convergent`.
4. (Information form; Anderson-Moore 1979) For `P0 > 0` and sensors `R_k > 0`: `Ptot = 1/(1/P0 + sum 1/R_k)`
   satisfies `0 < Ptot <= P0`, `Ptot < P0` when there is at least one sensor, and `Ptot < R_k` for every `k`. `info_form_sensor_fusion`. Moreover updating
   sequentially with optimal gains, `P -> P R/(P+R)` per sensor, yields exactly `1/(1/P0 + sum 1/R)` (order independence is a corollary: the right side is symmetric; not a separate Lean theorem). `sequential_update_equals_information_form`.
5. (Elementary) Open-loop prediction `P+ + d Q` over `d` unmeasured steps: `d1 < d2` gives strict increase by
   `(d2 - d1) Q`. `delayed_meas_inflation`. (This is open-loop growth, not an out-of-order-measurement
   algorithm.)
6. (Bar-Shalom, Li, Kirubarajan 2001, section on innovation consistency) With `S = P + R`, `dx = (P/S) nu`,
   `NIS = nu^2/S`: `dx^2 = (P^2/S) NIS`, `NIS >= 0`. `kalman_update_nis_identity`. For `nu != 0` and
   `0 < R1 < R2`: `nu^2/(P+R2) < nu^2/(P+R1)`. `nis_strictly_decreasing_in_R`. (The `chi^2_1` law of NIS under
   a consistent filter is not formalized.)

## Proofs

(1) Expand and complete the square in `K`; strict positivity of `P+R`. `1/V(K*) = (P+R)/(PR)`.
(2),(3) `P*` is a root of `P^2 - QP - QR = 0` which is equivalent to `P = PR/(P+R)+Q` for `P+R != 0`.
The product of the roots is `-QR < 0`, so the other root is negative. `P* - Q < sqrt(QR)` is equivalent to
`sqrt(Q^2+4QR) < Q + 2 sqrt(QR)`, true after squaring since `4 Q sqrt(QR) > 0`. For `a, b >= Q`,
`f(a) - f(b) = R^2 (a - b)/((a+R)(b+R))` and `(a+R)(b+R) >= (Q+R)^2`, so `f` is a `c`-contraction on `[Q,inf)`;
`f` maps `[0,inf)` into `[Q,inf)`, and `P*` is a fixed point there; induction gives the rate; two fixed points
`a, b >= Q` satisfy `|a-b| <= c|a-b|`, so `a = b`. (4) `P R/(P+R) = 1/(1/P + 1/R)`, induction on the sensor list.
(5),(6) Algebra; `x |-> 1/(P+x)` is decreasing.

## Novelty and prior work

Known. Kalman, "A New Approach to Linear Filtering and Prediction Problems" (1960), doi:10.1115/1.3662552;
Anderson and Moore, Optimal Filtering (1979), chapters on the Riccati equation and stability; Bucy and Joseph,
Filtering for Stochastic Processes with Applications to Guidance (1968) for the Joseph form; Bar-Shalom,
Li and Kirubarajan, Estimation with Applications to Tracking and Navigation (2001) for NIS. No originality
claimed. Section and chapter numbers of the books were not checked. The Kalman 1960 title was checked on Crossref (2026-12-06).

## Verification

Lean module `formal/Formal/Stats/KalmanFusion.lean`. Python `solved/kalman_fusion.py`,
`tests/test_kalman_fusion.py`: the Joseph variance against an exact enumeration of the four-outcome joint law of
the two errors; the Riccati iteration run in exact `Fraction` arithmetic from several starts against an
`isqrt`-based rational bracket of `P*`, including the proven rate; a rational grid scan showing a unique positive
fixed point (`Q = 2`, `R = 3/2`, `P* = 3`); sequential versus information-form fusion for random orderings;
NIS monotonicity (and non-strictness at `nu = 0`); input validation.

## Scope and limitations

Scalar, time-invariant, linear-Gaussian only; the Gaussian optimality of the Kalman filter among all
estimators is not claimed (only optimality of the gain within linear updates, by the variance formula).
Matrix Riccati equations, observability/detectability conditions, and the NIS chi-square test are not covered.
