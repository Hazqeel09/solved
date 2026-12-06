# Distillation identities, corpus-coverage arithmetic, optimal blending, and softmax temperature

Textbook identities. The entry is a formalization with exact tests, not new mathematics. The former
"rate-distortion" theorem is a pigeonhole argument and is now named and described as such.

## Setting

`p, q_T, q_S` are strictly positive vectors on `K` outcomes; `p` and `q_S` sum to 1 (`q_T` need not).
`H(p,q) = -sum p_i log q_i`, `KL(p||q) = sum p_i log(p_i/q_i)`. Softmax with temperature `T`:
`softmax_T(z)_i = exp(z_i/T)/sum_j exp(z_j/T)`. Predictors have error variances `s0^2, sr^2` and error
correlation `rho in (-1,1)`; the blend `(1-w) e0 + w er` has variance `V(w)` below. Quantiser: `enc : Fin M -> Fin K`,
`dec : Fin K -> E` with `E` a seminormed group.

## Results

1. (Cover-Thomas 2006, Thm 2.6.3 and Gibbs inequality) `H(p,q_S) = H(p) + KL(p||q_S)`, `KL(p||q_S) >= 0`, and
   `H(p,q_S) - H(p,q_T) = KL(p||q_S) - KL(p||q_T)`. `kd_kl_risk_decomp`. (Only the identity; no statement
   about distillation performance.)
2. (Convex combination) For `p_seen in [0,1]`, `0 <= R_in <= R_ood`, `R_tot = p_seen R_in + (1-p_seen) R_ood`:
   `(1-p_seen) R_ood <= R_tot` and `R_in <= R_tot <= R_ood`. `finite_corpus_gen_floor`. The model "total risk is
   a coverage-weighted mixture" is an assumption of the setting, not derived.
3. (Bates-Granger 1969; minimum-variance combination) With `D = s0^2 + sr^2 - 2 rho s0 sr > 0`,
   `V(w) = (1-w)^2 s0^2 + w^2 sr^2 + 2 w(1-w) rho s0 sr`, `w* = (s0^2 - rho s0 sr)/D`:
   `V(w) = V(w*) + D (w-w*)^2` for all real `w`, `V(w*) = s0^2 sr^2 (1-rho^2)/D > 0`, and
   `V(w*) <= min(s0^2, sr^2)`. `retrieval_var_reduction`. (Corollary of the first identity, not a separate Lean theorem: `D > 0` makes `w*` the unique minimiser.)
4. (Hinton-Vinyals-Dean 2015, eq. 1) For `K > 0` logits and `T != 0`, `softmax_T(z)` is a positive probability
   vector and `log(softmax_T(z)_i/softmax_T(z)_j) = (z_i - z_j)/T`. `softmax_log_odds`. For `0 < T1 < T2` and
   `z_i != z_j`: `|log(p2_i/p2_j)| < |log(p1_i/p1_j)|` for the actual softmax outputs `p_t = softmax_{T_t}(z)`, and
   both log-odds have the sign of `z_i - z_j`. `softmax_temperature_gap_contraction`.
   (No entropy claim: monotonicity of softmax entropy in `T` is not formalized.)
5. (Pigeonhole; not Shannon rate-distortion) If `M` points are pairwise `>= delta` apart and `K < M`, every
   quantiser has a point with reconstruction error `>= delta/2`. `pigeonhole_quantisation_error_floor`.
   The constant `delta/2` is attained in some cases: for points `0, 1, 2` (pairwise separation `>= 1`) and `K = 2`
   the quantiser `enc = (0,0,1)`, `dec = (1/2, 2)` has worst error `<= 1/2`, and the point `0` has error exactly
   `1/2 = delta/2`. `pigeonhole_floor_attained`. It is attained for other sets too (for example `{0,1,3}`, checked by the Python brute-force test, not in Lean;
   `K = 2`) and can be slack (for example `{0,1,10,11,20}`, `K = 2`, optimal worst error `5 > 1/2`; see the
   brute-force test).

## Proofs

(1) `log(p_i/q_i) = log p_i - log q_i`; `KL >= 0` from `log t <= t - 1` applied to `t = q_i/p_i`, summing
`p_i - q_i`. (2) Linear arithmetic. (3) Completing the square: `V(w*) = s0^2 sr^2(1-rho^2)/D` by clearing
denominators; `D = (s0-sr)^2 + 2(1-rho)s0 sr > 0`; comparison with `V(0) = s0^2`, `V(1) = sr^2`.
(4) Cancel the common normaliser in the ratio, `log exp = id`; then divide `|z_i - z_j| > 0` by `T1 < T2`.
(5) Two of the `M` points share a codeword `c`; `delta <= ||x_i - x_j|| <= ||x_i - c|| + ||c - x_j||`.
Attainment by direct evaluation.

## Novelty and prior work

Known. Sources: Cover and Thomas, Elements of Information Theory, 2nd ed. (2006); Bates and Granger (1969),
doi:10.1057/jors.1969.103; Hinton, Vinyals, Dean (2015), arXiv:1503.02531. Titles checked on 2026-12-06 via
Crossref and arXiv. No originality is claimed. The earlier statement of a "Lipschitz compression" theorem did
not match the Lean statement and has been removed.

## Verification

Lean module `formal/Formal/Stats/DistillCorpus.lean`. Python `solved/distill_corpus.py`,
`tests/test_distill_corpus.py`: `mpmath.iv` enclosure of `H(p,q)-H(p)-KL`; exact finite joint law of two
correlated error variables (rational `rho`, `sqrt(1-rho^2)`) giving `V(w)` independently, with grid check of the
quadratic identity; mpmath 40-digit log-odds check; brute-force over all encoders with optimal decoders showing the
`delta/2` floor, its attainment and its slackness; edge cases (full or zero coverage, coincident points, invalid
sizes).

## Scope and limitations

Not formalized or claimed: Shannon rate-distortion theory, distillation generalization bounds, retrieval
performance, the practical value of a given temperature. Result 2 is arithmetic given its mixture assumption.
