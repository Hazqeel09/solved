# Two random-feature banks cannot identify the Bayes noise: confounding, stability and what can be certified

**Status: proof draft; independent mathematical review pending. Lean formalization: covers every numbered result except the cited-only items (D2, rates, simulations), including the i.i.d.-to-kernel bridge; see [FORMALIZATION.md](FORMALIZATION.md) and `formal/Formal/Stats/NoiseConfounding.lean` (kernel-checked; review status unchanged).**
Phase 2 (T0-T7, below) was added after the first version and is equally unreviewed.
Result L1 (a finite-sample interval for the risk of ridge regression from its leave-one-out errors, 2026-12-07, below) is equally unreviewed; its main theorem is formalized in `formal/Formal/Stats/NoiseConfounding/LOORisk.lean` (kernel-checked; review status unchanged), the fit-on-all-data extension (L1 (vi)) is formalized in `formal/Formal/Stats/NoiseConfounding/LOORiskFull.lean` (kernel-checked; review status unchanged), the holdout comparison is a hand proof checked by exact enumeration in the tests only. Result L2 (a sharper stability term and progressive validation, 2026-12-07) is formalized in `formal/Formal/Stats/NoiseConfounding/LOORiskL2Cs.lean`, `LOORiskL2EB.lean` and `LOORiskL2.lean` (kernel-checked; review status unchanged; the Lean statements are listed in `FORMALIZATION.md`, with the exceptions stated there). Result L3 (what can and cannot be said about the deployed fit; 2026-12-07, below) is partly formalized and partly numerical evidence.
The proofs below are by hand and were re-derived once by a second pass, with the constants
re-checked. The statements marked in FORMALIZATION.md are machine-checked; the rest are not. The exact finite checks in `solved/noise_confounding.py`
test the identities and the counting steps on small discrete laws; they do not prove the
statements for general laws. The numerical simulations behind the motivation were run once, are
not part of this repository, and are evidence only.

## Setting

`(X, Y) ~ P` with `|Y| <= b`; `f*(x) = E[Y | X = x]`; `sigma^2(P) = E Var(Y | X) = E (Y - f*(X))^2`
is the Bayes noise. A sample is `n` i.i.d. pairs. A *bank* is a random feature map
`psi_m(x) = (psi(x; w_1), ..., psi(x; w_m))`, drawn independently of the data, with
`|psi(x; w) psi(x'; w)| <= kappa` and kernel `k_m(x, x') = (1/m) sum_j psi(x; w_j) psi(x'; w_j)`,
whose limit is `k`. Ridge regression uses total penalty `mu > 0` on the retained points; write
`mu = (n-1) lam` for the leave-one-out (LOO) fits on `n-1` points.
`LOO_n(bank, lam) = (1/n) sum_i (y_i - yhat_{-i}(x_i))^2`. A *diagnostic* is any measurable function
of the data and the bank draws. The *plateau* is the LOO value at large width, minimized over a
penalty grid.

**Lemma 0.** If `fhat` is independent of a fresh `(X, Y)`, then
`E (Y - fhat(X))^2 = sigma^2 + E || fhat - f* ||^2_{L2(P_X)}`. Hence
`E[LOO_n] = sigma^2 + E || fhat_{n-1} - f* ||^2 >= sigma^2`.

*Proof.* Expand `(Y - f*(X)) + (f*(X) - fhat(X))`; the cross term has conditional mean zero given
`(X, fhat)`. Each LOO term is the fresh-point error of a fit on the other `n-1` points. QED

## Results

**Prop E (the difference of plateaus is free of sigma^2).** For banks A, B on the same sample,
`E[LOO_A - LOO_B] = E||fhat_A - f*||^2 - E||fhat_B - f*||^2`. *Proof:* Lemma 0 for each, subtract.

**Thm C (same limiting kernel: agreement for every distribution).** Let `|y_i| <= b`, `lam > 0`,
and let banks A, B of widths `m_A, m_B` be drawn independently of each other and of the data. Put
`eps_j = kappa sqrt(2 log(2 n (n+1) / delta) / m_j)`. With probability at least `1 - delta` over the
banks, for the fixed `lam` and the data fixed,

`| LOO_A(lam) - LOO_B(lam) | <= 2 b^2 (eps_A + eps_B) (lam + kappa)^2 / lam^3`.

*Proof.* (1) Each entry `k_j(x_a, x_c)` is an average of `m_j` independent terms in `[-kappa, kappa]`
with mean `k(x_a, x_c)`. Hoeffding gives `P(|k_j - k| > t) <= 2 exp(-m_j t^2 / (2 kappa^2))`. A
union bound over the `n(n+1)/2` pairs and over the two banks, each at level `delta/2`, gives
`sup |k_j - k| <= eps_j` simultaneously (this is where `2 n (n+1) / delta` comes from). So every
entry of `K_A - K_B` is at most `eps := eps_A + eps_B`, and `||K_A - K_B||_op <= (n-1) eps` on any
`n-1` retained points (Frobenius norm).
(2) The deterministic part (Lemma C0). Let `K_A, K_B` be PSD with entries in `[-kappa, kappa]` and
`M_j = K_j + (n-1) lam I`. Then `||M_j^{-1}|| <= 1/((n-1) lam)` and
`||M_A^{-1} - M_B^{-1}|| = ||M_A^{-1} (K_B - K_A) M_B^{-1}|| <= eps / ((n-1) lam^2)`. The LOO
prediction is `yhat = k^T M^{-1} y` with `||k|| <= kappa sqrt(n-1)` and `||y|| <= b sqrt(n-1)`. So
`|yhat_A - yhat_B| <= ||k_A - k_B|| ||M_B^{-1} y|| + ||k_A|| ||M_A^{-1} - M_B^{-1}|| ||y||
<= eps sqrt(n-1) * b / (lam sqrt(n-1)) + kappa sqrt(n-1) * eps / ((n-1) lam^2) * b sqrt(n-1)
= b eps (1/lam + kappa/lam^2)`.
(3) `|yhat| <= kappa b / lam`, so each residual is at most `b (1 + kappa/lam)` and
`|e_A^2 - e_B^2| <= |yhat_A - yhat_B| (|e_A| + |e_B|) <= 2 b (1 + kappa/lam) |yhat_A - yhat_B|`.
Averaging over `i` gives the bound. QED

Remarks. The bound has no dependence on `P` beyond `|y| <= b`, so it says nothing about `sigma^2` or
bias. It is vacuous as `lam -> 0`; the ridgeless regime is not covered. For a finite penalty grid
use the smallest `lam` in the bound. For different limiting kernels the plateaus differ by a
kernel-ridge risk difference, which by Prop E is a bias and estimation comparison only.
`tests/test_noise_confounding.py` checks Lemma C0 exactly on random PSD pairs.

**Thm B (exact confounding through a hidden coordinate).** Suppose the banks, and the diagnostic,
see `X` only through `T(X)`. The law of every diagnostic output then depends on `P` only through
the law of `(T(X), Y)`. If `P_1` and `P_2` have the same law of `(T, Y)`, every diagnostic has the
same output distribution under both, for every width and every `n`. Yet `sigma^2` can differ. In
general the largest quantity identifiable from `(T, Y)` is
`sigma_T^2 = E Var(Y | T) = sigma^2 + E Var(f*(X) | T) >= sigma^2`, with equality iff `f*` is a.s.
`T`-measurable.
*Construction.* `X = (U, V)`, `V ~ N(0, 1)` independent of `U`, `T(X) = U`.
`P_1: Y = h(U) + N(0, s_1^2)`. `P_2: Y = h(U) + s V + N(0, s_2^2)` with `s^2 + s_2^2 = s_1^2`.
`Y - h(U)` is `N(0, s_1^2)` independent of `U` under both (Gaussian convolution), so `(U, Y)` has
one law, while `sigma^2(P_1) = s_1^2` and `sigma^2(P_2) = s_2^2 < s_1^2`. (Gaussian `Y` is unbounded;
a bounded version is the discrete analogue below.) *Discrete analogue (checked exactly):* `U`
uniform on a finite set, `V, E` independent signs, `P_2: Y = h(U) + V + E`, `P_1: Y = h(U) + V' + E`
with `V'` an independent sign unseen as an input. Then `(U, Y)` has one law, `sigma^2(P_1) = 2`,
`sigma^2(P_2) = 1`, `E Var(Y|U) = 2` in both. The test enumerates the joint laws with fractions.
*Scope.* A diagnostic that reads the hidden coordinate (for example nearest neighbours in the full
`X`) is outside Theorem B. Theorem A covers that case at fine scales.

**Thm A (no distribution-free finite-sample guarantee, even when the banks see all of X).**
Let `X` be uniform on `M` equal cells (for `X ~ Unif[0,1]^d`, take the cells of a grid).
Fix `b > 0` and `q in (1/2, 1]`. Null `P_0`: `Y = b R` with `R` a uniform sign independent of `X`;
`f* = 0`, `sigma^2(P_0) = b^2`. For `theta in {-1,1}^M` let `P_theta` be: given `X` in cell `c`,
`Y = b theta_c` with probability `q` and `-b theta_c` otherwise. Then `|Y| <= b`,
`f*_theta = b (2q - 1) theta_c` (piecewise constant, `|f*| <= b`), `sigma^2(P_theta) = 4 b^2 q (1 - q)`,
and the gap is `a^2 := sigma^2(P_0) - sigma^2(P_theta) = b^2 (2q - 1)^2 > 0`.
*Claim.* With `theta` uniform on `{-1,1}^M` and `Q = E_theta P_theta^n`, for every event `A` of the
sample and the bank draws, `Q(A) >= P_0^n(A) - n(n-1)/(2M)`.
*Proof.* Let `C` be the event that the `n` points lie in distinct cells; it depends on `X` only, and
`P(C^c) <= n(n-1)/(2M)` under the common `X`-law. On `C` the labels under `Q` are
`y_i = b theta_{c_i} s_i` with `theta_{c_i}` independent uniform signs and `s_i` independent signs
with `P(s_i = 1) = q`; so the `y_i` are independent uniform `+-b`, independent of the cells. That is
the law under `P_0^n`. Hence `Q(A) >= Q(A cap C) = P_0^n(A cap C) >= P_0^n(A) - P(C^c)`. Bank draws
are independent of the data and carried along. QED
*Corollary.* Suppose a diagnostic `s` satisfies `P_0^n(|s - b^2| < a^2/2) >= 1 - delta`. The events
`{|s - b^2| < a^2/2}` and `{|s - sigma^2(P_theta)| < a^2/2}` are disjoint, so
`E_theta P_theta^n(|s - sigma^2(P_theta)| < a^2/2) <= delta + n(n-1)/(2M)`, and some deterministic
`theta` attains at most that. Thus when `M >> n^2` no diagnostic (LOO plateau, two-bank agreement,
nearest neighbours, difference-based estimators) is uniformly accurate over the bounded,
piecewise-constant regression functions on `M` cells; detection needs `n` of order `sqrt(M)`
(birthday scale). This is a statement about uniformity over the class. It does not contradict
pointwise universal consistency of residual-variance estimators (Devroye et al.), which have no
rate. *Exact check:* for small `M, n, q` the test enumerates `P_0^n` and `Q` and verifies that the
two laws agree on `C` and that their total variation is at most `P(C^c)`. The earlier draft
version of this result used Gaussian `theta` and unbounded `Y`; the sign version above is bounded.

**Thm D (what can be certified).**
*D1 (an upper bound on `sigma^2`, no smoothness).* For any data-independent fit, `sigma^2 <=`
its fresh-point risk (Lemma 0). Sample-split version: fit `L` candidates on `n_1` points, clip
predictions to `[-b, b]`, and compute the test MSE on `n_2` independent points. Residuals lie in
`[0, 4 b^2]`, so Hoeffding and a union bound give, with probability at least `1 - delta`,
simultaneously for the `L` fits, `sigma^2 <= MSE_test + 4 b^2 sqrt(log(L/delta) / (2 n_2))`. For true
LOO the deviation term needs a stability bound for ridge (Bousquet and Elisseeff 2002), not
reproved here; the plateau minimized over a grid carries a selection effect. So for LOO only the
in-expectation statement `E[LOO_n] >= sigma^2` is proved here.
*D2 (tightness with a rate; known, not reproved).* For bounded `Y`, a universal bounded kernel, a
source condition and capacity exponent, and `lam_n` tuned, `E||fhat - f*||^2 = O(n^{-2r/(2r+c)})`
(Caponnetto and De Vito 2007); random features keep this with enough features (Rudi and Rosasco
2017). So plateau minus `sigma^2` is small asymptotically. The constants are not estimable from
data, and Theorem A shows no data-driven check of such an assumption can be uniform. This gives
consistency, not a certificate.
*D3 (nearest-neighbour residual variance).* Let `N(i)` be the nearest other sample in `X`
(Euclidean, ties to the lowest index) and `sigmahat^2 = (1/2n) sum_i (y_i - y_{N(i)})^2`. Assume
homoscedastic noise `Var(Y|X) = sigma^2` and `Y` in an interval of length `R`.
(i) *Identity.* `E sigmahat^2 = sigma^2 + (1/2n) E sum_i (f*(X_i) - f*(X_{N(i)}))^2 >= sigma^2`,
for every law of `X` (including atoms and ties). *Proof.* `N` is a function of `X_1..X_n`. Given
`X`, `y_i - y_{N(i)} = (f_i - f_N) + (e_i - e_N)` with `i != N(i)`, `e_i, e_N` independent with mean
zero and variance `sigma^2`; the cross terms vanish and the noise terms give `2 sigma^2`. Divide by
`2n` and sum. QED. (With heteroscedastic noise the noise part is `(1/2n) E sum_i [s^2(X_i) + s^2(X_{N(i)})]`,
which need not equal the mean noise, so this is not claimed.) So `sigma^2 <= sigmahat^2 + t` is
valid in expectation with no smoothness.
(ii) *Lipschitz bias.* If `f*` is `L`-Lipschitz, the bias term is at most
`(L^2/2) E[(1/n) sum_i ||X_i - X_{N(i)}||^2]`, and the bracket is observable. Its expectation is
`O(n^{-2/d})` for compactly supported `X` in dimension `d >= 3` (Gyorfi et al. 2002, as cited from
memory; not re-verified here).
(iii) *Concentration.* Assume the law of `X` has no atoms, so the sample points are a.s. distinct.
If `x_k` is the nearest neighbour (ties allowed) of distinct points `x_i, x_j`, the angle at `x_k`
between them is at least 60 degrees (an angle below 60 degrees puts one of them closer to the
other than to `x_k`, and two points on one ray cannot both have `x_k` as nearest neighbour). So a
point is a nearest neighbour of at most `gamma_d` others, where `gamma_d` is the kissing number
(2, 6, 12 for `d = 1, 2, 3`, proved in the entry `kissing-number-three`; at most `3^d` in general by a volume argument). Replacing sample `k`
changes the summand `i = k`, the summands `i` with `N(i) = k` before (at most `gamma_d`), and those
with `N(i) = k` after (at most `gamma_d`), and no other. Each changes by at most `R^2` (each
summand lies in `[0, R^2]`). So `sigmahat^2` has bounded difference `c = (1 + 2 gamma_d) R^2 / (2n)`.
McDiarmid's inequality gives
`P(sigmahat^2 - E sigmahat^2 < -t) <= exp(-2 t^2 / (n c^2)) = exp(-8 n t^2 / ((1 + 2 gamma_d)^2 R^4))`,
i.e. with `R = 2b` the earlier form `exp(-n t^2 / (2 (1 + 2 gamma_d)^2 b^4))`. One-sided slack at level
`delta`: `t = (1 + 2 gamma_d) R^2 sqrt(log(1/delta) / (8 n))`.
**Correction recorded:** the atomless assumption is necessary. With all `x_i` equal and index
tie-breaking, one point is the neighbour of all others, and changing its label changes `n - 1`
summands, so no bounded difference of order `1/n` holds (the test shows a violation).
Also, the identity is stated for the average over `i`, not for `i = 1`, because index tie-breaking is
not exchangeable.
Combined (atomless `X`, `Y` in an interval of length `R`, support of `X` of diameter `Delta`): with
probability at least `1 - delta`, `sigma^2 <= sigmahat^2 + t`, with no smoothness, where `t` is the
one-sided slack at level `delta/3`. If `f*` is `L`-Lipschitz, the same replacement argument bounds the
mean squared nearest-neighbour distance `D = (1/n) sum_i ||X_i - X_{N(i)}||^2`: a replacement changes
at most `1 + 2 gamma_d` summands, each by at most `Delta^2`, so `E D <= D + t_D` with
`t_D = (1 + 2 gamma_d) Delta^2 sqrt(log(3/delta) / (2n))` except with probability `delta/3`. Then, with
probability at least `1 - delta` in total, `sigmahat^2 - t - (L^2/2)(D + t_D) <= sigma^2 <= sigmahat^2 + t`
(both `t` and the upper deviation of `sigmahat^2` use level `delta/3`). This interval is conditional on
the Lipschitz constant `L`, which cannot be checked from data (Theorem A). This matches the minimax picture of Shen, Gao, Witten and Han (2020), who give
random-design minimax rates in `d = 1`.

## Phase 2: a three-way verdict and the assumptions each verdict needs

Fix a model (a predictor fitted on the sample) with excess risk `E(model) = R - sigma^2`, where `R` is
its fresh-point risk, and a tolerance `tau > 0`. The verdicts are `misspecified` (`E > tau`),
`noise_limited` (`E <= tau`) and `undetermined`.

**T0 (misspecification is certifiable without assumptions).** For any predictor `g` independent of a
fresh pair, `sigma^2 <= R(g)` (Lemma 0). So `E(model) >= R(model) - R(g)` for every such `g`, for
instance a second bank's leave-one-out (LOO) predictor. A paired test that `mean(e_model^2 - e_g^2)`
exceeds `tau` therefore certifies `E > tau`. The nearest-neighbour or matched-pair upper bound `U` on
`sigma^2` (D3, T3) gives the same: `R_lo - U > tau`.

**T1 (noise-limited is not certifiable without further assumptions; exact, bounded noise).** Use the
sign-mixture family of Theorem A: `P_0` (pure `+-b` noise, `f* = 0`) and `P_theta`
(`f*_theta = a_f theta_c`, `a_f = b(2q-1)`). Let `n < M` and let the model be any procedure fitted
on the sample (cells, labels and bank draws). Call a rule *sound* if, for every `theta`,
`P_theta(rule says noise_limited and E_theta(model) > tau) <= delta`. If `tau < a_f^2 (M-n) / (4M)`
then every sound rule satisfies
`P_0(noise_limited) <= delta + exp(-(M-n)/8) + n(n-1)/(2M)`.
*Proof.* (1) Theorem A's claim with `A = {noise_limited}` gives `P_0(A) <= Q(A) + n(n-1)/(2M)`,
`Q = E_theta P_theta^n`. (2) Given the sample, `theta_c` for the `u >= M-n` unseen cells are i.i.d.
uniform signs, because labels at seen cells depend only on `theta` at seen cells. For an unseen cell
`c` and any value `fhat(c)`, with probability at least 1/2 over `theta_c` we have
`|f_theta(c) - fhat(c)| >= a_f` (one of the two signs is at distance at least `a_f` from `fhat(c)`).
So the number `N` of unseen cells with this property stochastically dominates `Bin(u, 1/2)`, and
`P(N < u/4) <= exp(-u/8)` (Hoeffding). On `N >= u/4` the excess risk (a mean over the `M` equally
likely cells) is at least `a_f^2 u / (4M) >= a_f^2 (M-n)/(4M) > tau`. (3) Hence
`E_theta P_theta(A) <= E_theta P_theta(A and E_theta > tau) + exp(-(M-n)/8) <= delta + exp(-(M-n)/8)`.
QED. *Reading.* When `M >> n^2` a rule that is sound on this family almost never says `noise_limited`
even in the pure-noise world `P_0`, where that verdict is correct. So software must not output
`noise_limited` without extra assumptions (T3) or extra data (T5). The one exception is trivial: if
the risk itself is at most `tau`, then `E <= R <= tau` with no assumption. (The Gaussian-prior
version in Theorem A's first draft is superseded by this bounded version.)

**T3 (conditional two-sided certificate from matched pairs).** Assume homoscedastic noise
`Var(Y|X) = sigma^2`, `Y` in an interval of length `R`, and that `f*` is `L`-Lipschitz in the
Euclidean metric on the inputs. Choose disjoint pairs `(a_j, b_j)`, `j = 1..K`, as a function of
`X_1..X_n` only (for example greedily by distance, ties by index), and put
`q_j = (y_{a_j} - y_{b_j})^2 / 2`, `rho_j = |X_{a_j} - X_{b_j}|`, `qbar = mean q_j`,
`S_L = (L^2 / (2K)) sum_j rho_j^2`. Then with probability at least `1 - 2 delta`,
`qbar - t - S_L <= sigma^2 <= qbar + t`, where `t = R^2 sqrt(log(1/delta) / (8K))`.
*Proof.* Given `X`, the pairs are fixed, the noises at distinct points are independent with mean zero
and variance `sigma^2`, so the `q_j` are independent, lie in `[0, R^2/2]`, and
`E[q_j | X] = sigma^2 + (f_{a_j} - f_{b_j})^2 / 2`, so
`E[qbar | X] = sigma^2 + m(X)` with `0 <= m(X) <= S_L`. Hoeffding with range `R^2/2` gives both
deviation bounds conditionally on `X`, hence unconditionally. QED.
No distinctness of the inputs is needed (duplicates give `rho_j = 0`), because the pairing is disjoint
and chosen from `X`, which removes the nearest-neighbour counting argument of D3 (iii). The exact
conditional mean and the Hoeffding tails are checked by enumeration in the test. **Critical constant.**
`S_L <= budget` iff `L <= L_crit := sqrt(2 K budget / sum_j rho_j^2)`; the certificate reads
"valid if the true Lipschitz constant is below `L_crit`". **T4.** `L` cannot be bounded above from
data: Theorem A's family has `L` as large as the cell resolution allows and the same observable law
as a smooth `P_0` up to the collision probability; a stated `L` can be falsified by a large
difference quotient but not confirmed. The sensible output is the curve `S_L` against `L` and `L_crit`.

**T5 (replicates: a lower bound with no smoothness).** Suppose the model's input is `X = g(I)` for
an item `I`, and `B` items drawn at random from the sample are relabelled once more, giving two
conditionally independent labels `y, y'` with the same item. Let `q = (y - y')^2 / 2`. Then
`E q = E Var(Y | I) <= E Var(Y | g(I)) = sigma_X^2` (law of total variance), and with probability at
least `1 - delta`, `sigma_X^2 >= qbar - R^2 sqrt(log(1/delta) / (8B))` (Hoeffding, `q` in
`[0, R^2/2]`). No smoothness is used. The difference `sigma_X^2 - E Var(Y|I)` is the loss of the
representation `g`. Both the identity and its inequality are checked exactly on a finite law.

**T6 (replicate planning).** With i.i.d. noise of kurtosis `kappa`, `Var(q) = sigma^4 (kappa+1)/2`
(for `kappa = 3`, `2 sigma^4`). An asymptotic two-sided interval of relative half-width `w` at level
`1 - alpha` therefore needs `B = ((kappa+1)/2) (z / w)^2` pairs, `z = Phi^{-1}(1 - alpha/2)`; 193 pairs for
`w = 0.2`, Gaussian noise, 95%. This is a normal approximation, not a finite-sample bound.
Whether pairs (two labels) are the best use of a fixed label budget is a claim from a seeded
simulation only; it is not proved here.

**T7 (decision rule).** Let `R_lo, R_up` be bounds on the risk `R` of the model, `U` an upper bound
on `sigma^2` (T0, D3, T3 upper end) and `Lo` a lower bound on `sigma^2` (T3 lower end if `L` is
supplied, T5 if replicates are supplied, else 0). Say `misspecified` if `R_lo - U > tau`,
`noise_limited` if `R_up - Lo <= tau`, else `undetermined`. If all four bounds hold, a returned
verdict is correct, since `E = R - sigma^2` lies in `[R_lo - U, R_up - Lo]`. Allocating `delta/3` to
each of the four bounds in the way used by the implementation gives error at most `delta` for the
joint event actually needed (two bounds per verdict). The bounds on `sigma^2` here are Hoeffding
(finite sample) or normal approximations. **Update 2026-12-07:** the bounds `R_lo, R_up` on the risk `R`
now have two finite-sample, distribution-free sources: Result L1 below (ridge LOO errors; valid but
vacuous at realistic penalties) and the holdout Hoeffding interval of L1 (viii) (exact, usable, costs
data). Normal approximations of the LOO errors (an average of dependent terms) remain only
heuristics and must not back a `misspecified` or `noise_limited` verdict. With a holdout interval `[R_lo, R_up]` for a
fit that is independent of the held-out points, `R` is the risk of that fit, `E = R - sigma^2` is its excess
risk, and the T7 error allocation is unchanged (each bound is a one-sided or two-sided Hoeffding event at its
own level). If both rules fire, a stated
assumption is contradicted by the data, and the right output is `inconsistent`.
Simulations (not in this repository) with valid assumptions gave no wrong verdicts; a wrong `L`
(a hashed fine-scale component) gave false `noise_limited` certificates, as T1 and T4 predict.

**Result L1 (a finite-sample, distribution-free interval for the risk of ridge from its LOO errors; 2026-12-07).**
*Setting.* A finite bank is an explicit feature map `phi : X -> R^m` (`phi = psi_m / sqrt(m)`, so the kernel is
`phi . phi'`) with `|phi(x)|^2 <= kappa`, fixed independently of the data; everything below holds for every
bank draw (no randomness of the bank is used or averaged). Labels lie in `[c, c + R]`; put `c0 = c + R/2`,
`b = R/2`. On `N` points the ridge weights `w` minimise `(1/N) sum_j (phi(x_j).w - (y_j - c0))^2 + lam |w|^2`
(total penalty `N lam`, the convention of Theorem C), the predictor is `c0 + tau(phi(x).w)` with `tau = id` or
`tau` = clipping to `[-b, b]` (`M = F` resp. `M = b`). Constants: `F = sqrt(kappa b^2 / (4 lam))`,
`B = (M + b)^2` (`= R^2` when clipped), `sigma_g = 2(M + b)`, `Q = sigma_g * 2(F + b) kappa / lam`. `n = N + 1`
points, `LOO_n = (1/n) sum_i (y_i - yhat_{-i}(x_i))^2` with every LOO fit on `n - 1` points.

*(i) Norm bound.* If `w` solves the normal equations on labels with `|y_j - c0| <= b` then `|w|^2 <= b^2/(4 lam)`
and `|phi(x).w| <= F` for every `x`. *Proof.* Test the normal equation against `v = w`:
`N lam |w|^2 = sum_j a_j (y_j - c0 - a_j)`, `a_j = phi(x_j).w`; and `a(y' - a) <= y'^2/4 <= b^2/4`. Then
Cauchy-Schwarz. QED.
*(ii) Uniform stability.* If two samples of `N` points differ only in point `k`, then for every `x`,
`|phi(x).(w - w')| <= 2(F + b) kappa / (N lam)`. *Proof.* Subtract the two normal equations tested against
`D = w - w'`: `N lam |D|^2 + sum_{j != k} (phi_j.D)^2 = -[r_k (phi_k.D) - r'_k (phi'_k.D)]` with residuals
`|r_k|, |r'_k| <= F + b` by (i) (for `j != k` the residual difference is `phi_j.D`, so those terms are squares).
Hence `N lam |D|^2 <= 2(F + b) sqrt(kappa) |D|`, `|D| <= 2(F + b) sqrt(kappa)/(N lam)`, and
`|phi(x).D| <= sqrt(kappa) |D|`. QED. (This is the Bousquet-Elisseeff scaling `kappa/(lam N)`; here it is
re-derived with explicit constants, and a random search over small instances attained 0.535 of the bound, so the
constant is within a factor 2 of sharp for uniform stability.)
*(iii) Bounded differences.* Replacing one of the `n` points changes `LOO_n` by at most `(B + Q)/n`.
*Proof.* The term of the replaced point lies in `[0, B]` on both samples and its fit is unchanged, so it
changes by at most `B`. Each of the other `n - 1` terms changes through a fit on `N = n - 1` points that
differ in one point; by (ii) and since `tau` is 1-Lipschitz the prediction moves by at most
`2(F + b) kappa/(N lam)`, and a squared error with prediction in `[-M, M]` is `sigma_g`-Lipschitz in the
prediction. Total `B + N sigma_g 2(F+b) kappa/(N lam) = B + Q`. QED.
*(iv) Theorem L1 (formalized).* For every law of `(X, Y)` with `Y` in `[c, c + R]`, every `t >= 0`,
`P( |LOO_n - E R(ghat_{n-1})| >= t ) <= 2 exp( -2 n t^2 / (B + Q)^2 )`,
equivalently, with probability at least `1 - delta`,
`|LOO_n - E R(ghat_{n-1})| <= (B + Q) sqrt( log(2/delta) / (2 n) )`. *Proof.* McDiarmid (two-sided) with `n` equal
bounded differences `(B + Q)/n` from (iii). No atomless assumption is needed: the formalization derives the
two-sided inequality from the injective-domain McDiarmid of D3 (iii) by adjoining an independent uniform
coordinate. QED.
*(v) Which risk.* `E LOO_n = E R(ghat_{n-1})`, the expected risk of the fit on `n - 1` points (each LOO term is a
fresh-point error of a fit on the other `n - 1` points; Lemma 0 then gives `sigma^2 + E||ghat_{n-1} - f*||^2`).
So `LOO_n` is centred at the expected risk of an `(n-1)`-sample fit, not at `R(ghat_n)`, the risk of the fit
actually deployed (Bates, Hastie and Tibshirani 2023 make the same point in general). Lean: `loo_expectation_eq_risk`.
*(vi) The risk of the fit on all `n` points (formalized in `LOORiskFull.lean`: `ridge_remove_stab`, `fitRisk_bdd_diff`, `fitDiff_bdd_diff`, `fitDiff_mean_le`, `fit_risk_ci`, `fit_risk_ci_delta`; also checked by exact enumeration in the tests).*
Let `ghat_S` be the fit on `S` and `R(S)` its risk. (a) *Removal stability:* the fit on `N + 1` points and the fit on
its first `N` points differ in prediction by at most `beta_rm(N) = sqrt(kappa)(b sqrt(lam)/2 + (F + b) sqrt(kappa))/(N lam)`.
(Subtract the two normal equations tested against `D = w - w'`:
`sum_{j<=N} (phi_j.D)^2 + N lam |D|^2 = -lam w.D - r_{N+1} (phi_{N+1}.D)`, `lam |w| <= b sqrt(lam)/2`, `|r_{N+1}| <= F + b`.)
(b) `D(S) = R(S) - LOO(S)` over `n` points has bounded differences `(B + 2Q)/n` (`R(S)` moves by at most
`sigma_g * 2(F+b) kappa/(n lam) = Q/n` by (ii)). (c) `|E D| = |E R(ghat_n) - E R(ghat_{n-1})| <= sigma_g beta_rm(n-1)`
(couple the `n`-point fit to its first `n - 1` points and use (a)). So with probability at least `1 - delta`,
`|R(ghat_n) - LOO_n| <= (B + 2Q) sqrt(log(2/delta)/(2n)) + sigma_g beta_rm(n-1)`. The tests check (a), (b)
and (c) by exact enumeration of every sample of size 3 from a finite law (clipped and unclipped).
*(vii) How wide this is (computed, `R = 1`, `kappa = 1`, `delta = 0.05`, clipped; `solved.noise_confounding`).*
`Q = 3, 12.75, 51.6, 1200` for `lam = 1, 0.3, 0.1, 0.01`. Half-width of (iv):

| `n` | `lam = 1` | `lam = 0.3` | `lam = 0.1` | `lam = 0.01` | normal approx. (sd `0.1 R^2`) | holdout, `n/5` test points |
| --- | --- | --- | --- | --- | --- | --- |
| 1e3 | 0.17 | 0.59 | 2.26 | 51.6 | 0.0062 | 0.096 |
| 1e4 | 0.054 | 0.19 | 0.71 | 16.3 | 0.0020 | 0.030 |
| 1e5 | 0.017 | 0.059 | 0.23 | 5.2 | 0.0006 | 0.0096 |
| 1e6 | 0.0054 | 0.019 | 0.071 | 1.6 | 0.0002 | 0.0030 |

A risk lies in `[0, R^2] = [0, 1]`, so entries above 1 are vacuous. Samples needed for half-width `0.05`:
11 805 (`lam = 1`), 139 536 (`0.3`), 2 043 017 (`0.1`), about `1.06e9` (`0.01`); a holdout needs 738. The rigorous
interval is 28 to 8000 times wider than the normal approximation. In a seeded one-off simulation (random Fourier
features, `m = 20`, `kappa = 2`, `n = 100`, `lam = 0.1`, 400 replicates; not in this repository) the realized
`|LOO - R(ghat_n)|` was 0.0016 on average (max 0.0059) against a rigorous half-width of 17.7, and the normal interval
covered `E R(ghat_{n-1})` in 96.8% and `R(ghat_n)` in 90.7% of replicates (the latter below 95%, consistent with
Bates, Hastie and Tibshirani). **Verdict:** L1 is a correct finite-sample guarantee but is only informative for strong
regularization (`lam kappa^{-1}` of order 1) and very large `n`; at the penalties at which ridge is usually run it is
vacuous. The loss is intrinsic to uniform stability (the stability constant is attained within a factor 2); a
distribution-free LOO interval cannot do much better without a variance-aware or data-dependent stability argument,
which is not provided here.
*(viii) The usable alternative: a holdout, and the trade-off (proved).* Fit on `n_1 = n - n_2` points, evaluate
the clipped squared error (range `[0, R^2]`) on `n_2` independent points. Hoeffding gives, with probability at
least `1 - delta`, `|MSE_test - R(ghat_{n_1})| <= R^2 sqrt(log(2/delta)/(2 n_2))` (exact, the fit is independent of the
test points; Result D1). Comparison with (iv) at the same `n`: with `rho = n_2/n`, the holdout half-width is
`B sqrt(log(2/delta)/(2 rho n))`, so it is at most the L1 half-width iff `rho >= rho* := (B/(B + Q))^2`
(`1/16` for `lam = 1`; `5.3e-3` for `0.3`; `3.6e-4` for `0.1`). Equivalently L1 needs `(1 + Q/B)^2` times
as many points as a holdout needs test points for the same width. Price: the certified model is the `n_1`-point
fit. Transfer to the `n`-point fit goes through removal stability (vi)(a) and costs
`|R(ghat_n) - R(ghat_{n_1})| <= sigma_g sum_{N = n_1}^{n-1} beta_rm(N) ~ (sigma_g C/lam) ln(n/n_1)`
with `C = sqrt(kappa)(b sqrt(lam)/2 + (F+b) sqrt(kappa))`, which does not vanish as `n` grows for a fixed
fraction (0.45 for `lam = 1`, 6.1 for `lam = 0.1`, at `n = 10^4`, `n_1 = 8000`). So the usable recipe is to
deploy the model that was certified. Use `holdout_risk_interval`.
*(ix) What was not obtained.* The sharper high-probability stability theorems (Feldman and Vondrak 2019;
Bousquet, Klochkov and Zhivotovskiy 2020) bound `R(ghat_S) - R_emp(ghat_S)` (training error, not LOO) by
`gamma log n log(1/delta) + L sqrt(log(1/delta)/n)` up to an unspecified universal constant (their Corollary 8 uses
`<~`; their moment bound, Theorem 4, has explicit constants that were not unrolled here), so the `Q` term would enter at order
`Q log^2 n / n` instead of `Q/sqrt(n)`. That could shrink the vacuous regime by one to two orders of magnitude, but
without explicit constants no interval can be stated, and it would centre on the (optimistic) training error, not on
LOO. Open. The CLT and Berry-Esseen results for cross-validation (Austern and Zhou) and the CV
confidence-interval work (Bayle, Bayle, Janson and Mackey; Bates, Hastie and Tibshirani; nested CV) are asymptotic or
coverage-heuristic, not finite-sample guarantees; Lei (2025) is a survey whose statements were not re-checked.

**Result L2 (a sharper stability term for L1, and progressive validation: a finite-sample interval that is within a small factor of the normal one; 2026-12-07).**
Same setting and notation as L1. Status: (i) hand proof checked by exact and random search, (ii)-(iii) hand proof, scalar
inequality proved below and checked on a grid, supermartingale property checked by exact enumeration; L2 is now in Lean (see `FORMALIZATION.md`; the Lean version of (i) proves the constant `Q_cs/2`, see the note after (i)). Unreviewed.

*(i) Cauchy-Schwarz stability (valid, an improvement of `Q` by a factor `~ sqrt(lam/kappa)` for `lam < kappa`).* Replacing
point `k` of `n` by `k'` changes `LOO_n` by at most `(B + Q_cs)/n`,
`Q_cs = sigma_g (1 + kappa/(N lam)) 2 (F + b) sqrt(kappa/lam)`, `N = n - 1`. *Proof.* The term of `k` changes by at most `B`.
For `j != k` let `w, w'` be the fits on the `N` points other than `j` (before and after the replacement), `D = w - w'`.
Subtracting the normal equations, `(B_j) D = -(r_k phi_k - r'_k phi'_k)` with `B_j = sum_{i != k, j} phi_i phi_i^T + N lam I`,
`|r_k|, |r'_k| <= F + b` (L1 (i)). Put `A = sum_{i != k} phi_i phi_i^T + N lam I` (all `N` points other than `k`, so `B_j = A - phi_j phi_j^T`).
Sherman-Morrison gives `phi_j^T B_j^{-1} phi_k = u_{jk}/(1 - u_{jj})`, `u_{jk} = phi_j^T A^{-1} phi_k`, and
`u_{jj} <= |phi_j|^2/(|phi_j|^2 + N lam)`, so `1/(1 - u_{jj}) <= 1 + kappa/(N lam)`. Moreover
`sum_{j != k} u_{jk}^2 = phi_k^T A^{-1} (A - N lam I) A^{-1} phi_k <= u_{kk} <= kappa/(N lam)`, and by Cauchy-Schwarz over the `N` indices
`sum_j |u_{jk}| <= sqrt(N u_{kk}) <= sqrt(kappa/lam)`; the same for `k'`. Hence `sum_{j != k} |phi_j . D_j| <= (1 + kappa/(N lam)) 2 (F + b) sqrt(kappa/lam)`, and
the squared error is `sigma_g`-Lipschitz in the prediction. QED. The tests check the intermediate sum
and the final bound with exact Fractions on random and adversarial instances. McDiarmid then gives L1 (iv) with `Q` replaced by `min(Q, Q_cs)`.
Computed (`R = 1`, `kappa = 1`, `delta = 0.05`, clipped): `Q_cs = 3.0, 6.98, 16.3, 120` for `lam = 1, 0.3, 0.1, 0.01` at `n = 10^6`
(`Q = 3, 12.75, 51.6, 1200`). Half-widths of L1 and of the improved L1 at `n = 10^4`: `lam = 0.3`: 0.187 and 0.109; `0.1`: 0.715 and 0.236;
`0.01`: 16.3 and 1.66. *Sharpening (2026-12-07, found while formalizing, Lean `QcsSharp`, Python `loo_stability_term_cs_sharp`).* The same proof gives `sum_j u_jk^2 <= |phi_k|^2/(4 N lam)` (the quadratic form `z^T(A - N lam I)z` with `A z = phi_k` is at most `|phi_k|^2/(4 N lam)` because `s/(s + mu)^2 <= 1/(4 mu)`), a factor 4 better, hence `sum_j|u_jk| <= sqrt(kappa/lam)/2` and the valid constant is `Q_cs/2`; the tests check it by exact Fractions on random and adversarial instances (`LooRiskSharpCs`). The numbers below use `Q_cs`; `Q_cs/2` halves the second term of the width.
This is a 3x to 10x gain, still 100x to 1000x above the normal approximation at `lam <= 0.1`
(the residual bound `F + b` with `F ~ b sqrt(kappa/(4 lam))` keeps the order `kappa/lam`): **even after the improvement the half-width exceeds the whole range `[0, R^2]` for `n <= 573` at `lam = 0.1` and for `n <= 27 202` at `lam = 0.01` (`n <= 124` at `lam = 0.3`).**

*(ii) Empirical-Bernstein inequality for adapted sequences (proved).* Let `psi(l) = -log(1 - l) - l`, `0 <= l < 1`. *Scalar lemma:*
`exp(l x - psi(l) x^2) <= 1 + l x` for all `x >= -1`. Proof: `h(x) = log(1 + l x) - l x + psi(l) x^2` has `h(0) = h'(0) = 0`,
`h(-1) = 0`, `h''(x) = 2 psi - l^2/(1 + l x)^2`; since `psi >= l^2/2`, `h''(0) >= 0` and `h''` changes sign once, at some `x* <= 0`, `h` being concave on `[-1, x*]` and convex on `[x*, infinity)`;
convexity with `h'(0) = 0` gives `h >= 0` on `[x*, infinity)`, and concavity with `h(-1) = 0 <= h(x*)` gives `h >= 0` on `[-1, x*]`. (The tests also check it on a grid.)
*Theorem.* Let `Y_s in [0, 1]` be adapted to `(F_s)`, `mu_s = E[Y_s | F_{s-1}]`, `m_s in [0, 1]` `F_{s-1}`-measurable, `l in (0, 1)` fixed in advance.
Then `M_T = exp(l sum (Y_s - mu_s) - psi(l) sum (Y_s - m_s)^2)` is a supermartingale with `M_0 = 1`. *Proof.* With `xi = Y_s - m_s >= -1`,
`E[exp(l xi - psi xi^2) | F] <= 1 + l (mu_s - m_s) <= exp(l (mu_s - m_s))`. Markov: with probability at least `1 - delta'`,
`sum (mu_s - Y_s) >= -(log(1/delta') + psi(l) V)/l`, `V = sum (Y_s - m_s)^2`; the same with `Y -> 1 - Y`, `m -> 1 - m` (same `V`) for the other side. A union over a finite grid of `K` parameters fixed in advance (the code uses `l_k = 2^{-(k+1)}`, `k < K`; the Lean statement is for any finite grid in `(0,1)`) and both sides gives, with probability at least `1 - delta`,
`|mean(Y) - mean(mu)| <= min_k (log(2K/delta) + psi(l_k) V)/(l_k T)` (`eb_unit_halfwidth`). With the predictable centre `m_s` the running mean of the previous `Y` (`predictable_centres`),
`V/T` is the empirical variance and the bound is about `sqrt(2 log(2K/delta)) sd_hat/sqrt(T)`, i.e. `1.8` times the normal half-width `1.96 sd_hat/sqrt(T)` for `K = 16`, `delta = 0.05`, plus a lower-order term of order `log(2K/delta)/(0.9 T)` (about `7/T` in units of `B`).
Exact check: for an i.i.d. sample from a finite law, all `6^5` sequences, three values of `l`, the expectation of `M_T` is `<= 1` (tests, sum over every sequence), and the exact failure probability of the interval is `<= delta` at `delta = 0.9, 0.5` with `K = 3`.
Not novel in kind (Fan, Grama and Liu 2015 is the source of the form `exp(l x - psi x^2) <= 1 + l x`, which I re-proved above instead of relying on the citation; Howard, Ramdas, McAuliffe and Sekhon 2021 and Waudby-Smith and Ramdas 2024 give related time-uniform empirical-Bernstein and betting bounds; neither was re-read in full).
*(iii) Progressive validation: the interval for ridge.* Take the sample in its i.i.d. order, `t0 >= 1`, and the prefix fits `ghat_t` on the first `t` points; let
`ell_{t+1} = (y_{t+1} - ghat_t(x_{t+1}))^2 in [0, B]` (`prefix_losses`). Then `E[ell_{t+1} | F_t] = R(ghat_t)` exactly (the new point is independent of the prefix), so (ii) with `Y = ell/B` gives, with probability at least `1 - delta` and for every law with labels in an interval of length `R`,
`| (1/T) sum_{t=t0}^{n-1} ell_{t+1} - (1/T) sum_{t=t0}^{n-1} R(ghat_t) | <= B * eb_unit_halfwidth`, `T = n - t0`
(`progressive_validation_interval`). No stability, no `kappa`, no `lam` enters: the interval is built from the actual data and the actual fits. *What it certifies.* The mean risk of the prefix fits, i.e. the exact risk of the randomized predictor
"use `ghat_t` for `t` uniform in `[t0, n-1]`", and, by convexity of the squared loss, an upper bound for the risk of the average predictor `(1/T) sum ghat_t` (an ensemble of `T` ridge fits, cheap by rank-one updates). It does **not** certify `R(ghat_n)`:
passing from the prefix fits to the final fit goes through removal stability (L1 (vi)(a)) and the worst-case transfer is of constant order (L1 (viii)), not small; a data-dependent transfer was not found. The lower end is for the randomized predictor only, not the average predictor.
*(iv) Numbers (seeded; `R = 1`, labels `clip(f(x) + 0.15 eps)` on `[-0.5, 0.5]`, 500-point design with random Fourier features `m = 20`, `kappa = 1.46`, `t0 = max(20, n/10)`, `delta = 0.05`; seed `20261207 + n + int(1000 lam)`, scratch script not in the repository; the average risk is computed exactly on the design by quadrature, on every `n/300`-th prefix; coverage counts are out of the stated number of replicates, so they are crude):*

| `n`, `lam`, reps | L1 half-width | L1 with `Q_cs` | holdout (Hoeffding, `n/5` test pts) | progressive validation (EB) | normal approx. of the same mean | coverage of PV | coverage of normal approx. | normal LOO interval covers `R(fhat_n)` | normal LOO covers `E R(fhat_{n-1})` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 100, 0.1, 300 | 11.1 | 3.48 | 0.304 | 0.164 | 0.0090 | 1.00 | 0.90 | 0.91 | 0.97 |
| 100, 0.01, 300 | 251.9 | 51.4 | 0.304 | 0.164 | 0.0095 | 1.00 | 0.93 | 0.92 | 0.93 |
| 1000, 0.1, 100 | 3.69 | 1.01 | 0.096 | 0.0152 | 0.00276 | 1.00 | 0.97 | 0.97 | 1.00 |
| 1000, 0.01, 100 | 88.6 | 8.44 | 0.096 | 0.0150 | 0.0024 | 1.00 | 0.96 | 0.94 | 0.95 |
| 10000, 0.1, 30 | 1.134 | 0.311 | 0.0304 | 0.00202 | 0.00079 | 1.00 | 0.93 | 0.93 | 0.97 |
| 10000, 0.01, 30 | 28.6 | 2.40 | 0.0304 | 0.00194 | 0.00074 | 1.00 | 0.93 | 0.97 | 1.00 |

In the repository test (`test_seeded_monte_carlo_coverage_and_width`: a 3-feature finite design, `n = 2000`, `lam = 0.1`, 40 replicates, seed 2026) the PV interval had coverage 1.0 and half-width 0.0076 against 0.0014 for the normal one (ratio 5.5; asserted `< 8`).
So progressive validation is 15x to 30x narrower than the holdout at `n >= 10^3`, and ratio to the normal interval is about 18 (`n = 100`), 5 (`n = 10^3`), 2.6 (`n = 10^4`): within a small constant factor only for `n >~ 10^4` in this loss-variance regime
(the lower-order term `~ 7 B/T` dominates when the loss has a small standard deviation relative to `B`). Coverage 1.00 shows the interval is conservative, as expected from a union bound and a worst-case range; the normal approximation of the same quantity covers 90-97%.
In these runs the true standard deviation of `LOO_n` (0.0010 at `n = 1000`, `lam = 0.1`; 0.0003 at `n = 10^4`) did not exceed the naive `sd_hat/sqrt(n)`: no variance inflation was observed here, so the observed gap to L1 is the looseness of worst-case stability, not a necessary width. That does not rule out inflation near `n ~ kappa/lam` (interpolation), which was not studied.
*(v) What was not obtained (honest status).* (1) No non-vacuous, distribution-free, LOO-based interval centred at `R(ghat_n)` or `E R(ghat_{n-1})` with width near the normal approximation. The data-dependent route (Efron-Stein or exponential Efron-Stein with leverages and residuals) needs a high-probability control of the data-dependent stability quantity that is not itself worst-case; the Cauchy-Schwarz improvement (i) is the part of that programme that was made rigorous. (2) No impossibility theorem: no lower bound showing a valid LOO-based interval must be wide was proved. The only evidence is that the worst-case uniform-stability constant is within a factor 2 of attained (L1 (ii)), which says nothing about the actual variance of `LOO`; `Var LOO` of order `kappa/(lam n)` near interpolation is plausible but unproved. (3) Certifying the deployed `ghat_n`: unsolved; the usable alternatives certify a different object (holdout model, L1 (viii); prefix-ensemble, L2 (iii)).

**Result L3 (the deployed fit, the progressive-validation formalization, and what a lower bound can and cannot show; 2026-12-07).**
Same setting as L1/L2. Status: (i)-(ii) are formalized (Lean, `LOORiskL2.lean`) and tested; (iii) is a two-point lemma (formalized) applied to an exactly solvable model by exact enumeration; (iv) is a numerical search, not a proof. Unreviewed.

*(i) Transfer from the prefix fits to the deployed fit (proved, formalized: `risk_transfer`, `risk_transfer_avg`; Python `risk_transfer_bound`, `transfer_bound`, `prefix_weights`, `deployed_risk_interval`).* For any two ridge weight vectors `w, w'` (clipped, or unclipped with `|phi.w|, |phi.w'| <= F`) and every law with labels in `[c0 - b, c0 + b]`:
`|R(w) - R(w')| <= 2(M + b) sqrt(kappa) |w - w'|`. *Proof.* The squared loss is `2(M + b)`-Lipschitz in the prediction (L1 (iii), `loss_lip`), `tau` is 1-Lipschitz, and `|phi(x).(w - w')| <= sqrt(kappa)|w - w'|`; integrate. Hence, deterministically for every sample, with `w_t` the fit on the first `t` points and `w_n` the deployed fit,
`|R(ghat_n) - (1/T) sum_{t=t0}^{n-1} R(ghat_t)| <= Theta := 2(M + b) sqrt(kappa) (1/T) sum_t |w_n - w_t|`,
and with L2 (iii), with probability at least `1 - delta`, `|R(ghat_n) - mean loss| <= B * eb_unit_halfwidth + Theta`. (The squared loss of the averaged predictor is at most the mean loss, `avg_predictor_risk_le`.) `Theta` uses the observed fits, no `kappa/lam` worst case beyond the Lipschitz constant.
*Measured* (`R = 1`, labels `clip(f(x) + 0.15 eps)` on `[-0.5, 0.5]`, 500-point design, random Fourier features `m = 20`, `kappa = 1.42`, `delta = 0.05`, seed `20261207 + n + int(1000 lam)`; scratch script not in the repository; replicates 30 / 10 / 3 for `n = 100 / 1000 / 10^4`; risks exact on the design; all intervals covered `R(ghat_n)` in every replicate, which is weak evidence only). Half-widths:

| `lam` | `n` | `t0` | `Theta` | PV | total | true gap `|R(ghat_n) - mean_t R(ghat_t)|` | holdout `n/5` | L1 with `Q_cs` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0.1 | 100 | 20 | 0.148 | 0.164 | 0.312 | 0.0014 | 0.304 | 3.51 |
| 0.1 | 1000 | 500 | 0.0268 | 0.0266 | 0.0533 | 0.0002 | 0.096 | 0.990 |
| 0.1 | 10^4 | 5000 | 0.0083 | 0.0030 | 0.0113 | 0.00006 | 0.0304 | 0.309 |
| 0.01 | 1000 | 500 | 0.0748 | 0.0264 | 0.1012 | 0.00005 | 0.096 | 8.18 |
| 0.01 | 10^4 | 5000 | 0.0248 | 0.0029 | 0.0276 | 0.00002 | 0.0304 | 2.30 |

(Other `t0`: `n/10` and `9n/10`; a small `t0` makes `Theta` large, `t0` near `n` makes the PV term large; the best of those tried was `n/2` for `n >= 10^3`. `t0` must be fixed in advance.) **Verdict:** the transfer certifies `R(ghat_n)` itself at `10x` to `100x` less width than L1 with `Q_cs`, and at `n = 10^4` it beats the holdout width by a factor 1.1 to 2.7 (and the holdout certifies a different model); at `n <= 10^3` it is no better than the holdout. It is `40x` to `1000x` above the true gap (the Lipschitz constant ignores the population covariance), so it is not near-normal.

*(ii) Progressive validation and the empirical-Bernstein bound in Lean.* `EB.scalar_ineq` (`exp(l x - psi(l) x^2) <= 1 + l x`, `x >= -1`, `0 <= l < 1`, proved by the three-interval monotonicity argument of L2 (ii)); `EB.Data.integral_exp_expo_le` (`E exp(l dev - psi(l) V) <= 1`, by conditional expectations, for any filtration and conditional-mean versions); `EB.Data.eb_interval` (union over a finite grid and both sides); `EB.Data.ville` (time-uniform at fixed `l`: `P(exists t <= T0: l dev_t - psi(l) V_t >= log(1/delta)) <= delta`; Mathlib has Doob's inequality only for submartingales, so this is proved directly with a frozen process, the same exponential bound); `EB.cond_exp_new_point`, `EB.pv_interval` (progressive validation for any `[0,1]` loss and any adapted state, with the new point independent of the past and law `P`; the data need not be i.i.d. beyond this).
*(iii) Two-point lemma (formalized `two_point_length`).* If `[lo, hi]` covers `theta_0` w.p. `>= 1 - delta` under `P_0` and `theta_1` w.p. `>= 1 - delta` under `P_1`, and `P_1(A) <= P_0(A) + eps` for all `A`, then `P_0(hi - lo >= |theta_0 - theta_1|) >= 1 - 2 delta - eps`. Applied with `theta = E LOO_n = E R(ghat_{n-1})` (L1 (v)). *Exactly solvable model* (`constant_feature_loo_law`, `binomial_tv`): ridge with the constant feature `sqrt(kappa)` and labels `+-b`, `P(y = b) = p`; the fit is a shrunken mean and the exact law of `LOO_n` is a function of the count of `+b` labels. Best pair of Bernoulli laws with `TV <= 0.3` (grid `p_0` in `0.1..0.9`, step `0.1`; shift step 0.005; `R = 1`, `delta = 0.05` so the bound holds w.p. `>= 0.6`), `n = 100`: `Delta/2 = 0.0066, 0.0088, 0.0089` for `lam/kappa = 1, 0.1, 0.01` against `1.96 sd(LOO_n) = 0.036, 0.047, 0.048`; `n = 1000`: `0.0017, 0.0022, 0.0023` against `0.011, 0.015, 0.015`. **So the floor proved this way is a constant fraction (about `0.2`) of the normal half-width; it neither separates near-normal width from impossible nor comes anywhere near the L1 widths (`3.5` to `250` at `n = 100`).** The grid at `n = 10^4` was too coarse to be informative.
*(iv) Is the gap to near-normal width intrinsic? (evidence, not a theorem).* A seeded Monte Carlo search (clipped predictions, `kappa = 1`, labels `+-1/2`, 2 features, 4 atoms with random weights, features and label probabilities, random start then hill-climbing; 1500 or 600 replicates per evaluation, so the maxima are biased upward by selection) for the largest inflation `n Var(LOO_n) / (mean sample variance of the LOO losses)` found: `kappa/lam = 1`: 3.9 (`n = 50`), 3.6 (`n = 400`); `kappa/lam = 10`: 3.8 and 3.2; `kappa/lam = 100`: 22.5 at `n = 200 = 2 kappa/lam` but 3.0 at `n = 800`. So the naive normal interval undercovers by a factor of about 2 in standard deviation (the Bates-Hastie-Tibshirani effect), the inflation does not grow with `kappa/lam` once `n >~ 8 kappa/lam` in this search, and it is large only near interpolation `n ~ kappa/lam`. A heuristic Efron-Stein calculation (sketched, not proved: the signed sum `sum_j e_j phi_j` of LOO residuals is `N lam w` up to leverage corrections by the normal equations, so the first-order change of `LOO_n` under replacing one point is of order `B/n` and not `B sqrt(kappa/lam)/n` in mean square) suggests `Var(LOO_n) <~ C B^2/n` with `C` independent of `kappa/lam` for `n >> (kappa/lam)^{3/2}`. If that is right, the L1 gap is an artifact of worst-case bounded differences and a variance-aware interval (Chebyshev at `delta^{-1/2}` price, or an exponential Efron-Stein) can close it in that regime; this was **not proved here**.
*(v) Literature (searched 2026-12-07; abstracts and search snippets only, full texts not read).* Bengio and Grandvalet, "No unbiased estimator of the variance of K-fold cross-validation", JMLR 5 (2004) 1089-1105 (no universal unbiased variance estimator for K-fold CV; naive estimators underestimate); Kale, Kumar and Vassilvitskii, "Cross-validation and mean-square stability", ICS 2011 (variance reduction of K-fold CV for mean-square-stable algorithms; one search snippet said a 2026 arXiv paper finds a key identity of it false, not verified); Bayle, Bayle, Janson and Mackey, "Cross-validation confidence intervals for test error", NeurIPS 2020 (arXiv 2007.12671: CLT and variance estimators for CV under stability, asymptotic); Bates, Hastie and Tibshirani, "Cross-validation: what does it estimate and how well does it do it?", JASA 2023 (arXiv 2104.00673: naive CV intervals undercover; nested CV); Nachum, Urbanke and Weinberger, "Minimax limits of k-fold cross-validation via majority", arXiv 2605.25859 (submitted 25 May 2026, v2 19 June 2026: for ERM binary classification, minimax error of k-fold CV at least of order `sqrt(k)/n`; a different problem and setting from ridge LOO). No source found proves a finite-sample, distribution-free lower bound for LOO-based intervals of ridge risk, nor a matching positive result.
*(vi) Honest status.* (1) Proved and formalized: the transfer (i), progressive validation and Ville (ii), the two-point lemma (iii); (2) not obtained: a minimax lower bound separating near-normal width from the L1 width (the exactly solvable model gives only a floor at a constant fraction of the normal width); no positive result closing the gap either; (3) the deployed fit `ghat_n` is certified only through the transfer (i), whose width is far above the normal one.

**Why the proportional regime is a second confounder (cited, not proved).** When `n, m, d` grow
together, ridge on random features does not converge to the fixed-`d` kernel limit and the
nonlinear part of `f*` acts as extra noise (El Karoui; Mei and Montanari). None of the cited work
identifies `sigma^2` separately from that part. Not used above.

## Consequences for software that reports a noise diagnosis

May state, with these guarantees: the exact LOO surface; `best_risk` as an upper bound on
`sigma^2` in expectation (D1); a nearest-neighbour upper bound with a stated slack (D3 (i), (iii),
atomless inputs); under a user-supplied Lipschitz constant a conditional interval (D3 (ii)); and
that a significant gap between two plateaus shows the worse bank is misspecified at this `n`
(Prop E, with Lemma C0 giving the deviation scale). Must not state: that agreement of two banks
shows well-specification or noise limitation (Theorems B, C); a lower bound on `sigma^2` without a
smoothness assumption (Theorem A); that a flat plateau measures Bayes noise.

## Novelty and prior work

Novelty: **mixed**. All of Lemma 0, Prop E, Lemma C0, D1 and D3 (i) are elementary or standard.
Theorems A and B and T1 are short constructions; their value is as explicit statements about this
diagnostic. T3 and T5 are routine combinations of Hoeffding with known estimators; T0, T6 and T7
are elementary. T1 in the exact bounded sign-mixture form with the stated constants may be a new
packaging; priority is **not claimed** for any result here.

* Known: matched-pair and difference-based residual-variance estimation and its minimax rates
  (Wang, Brown, Cai and Levine, arXiv 0804.0709, for the effect of the mean on variance estimation;
  Shen, Gao, Witten and Han, arXiv 1902.10822; Devroye, Gyorfi, Lugosi and Walk 2018 for the
  nearest-neighbour estimate of the residual variance); estimating the Bayes error from the
  disagreement of repeated labels, in classification (Ishida, Yamane, Charoenphakdee, Niu and
  Sugiyama, arXiv 2202.00395, whose setting differs: binary labels and soft labels), which is the
  classification analogue of T5; the nearest-neighbour residual-variance and minimum-mean-squared-error estimators and
  their universal consistency (Devroye, Gyorfi, Schaefer and Walk 2003; Devroye, Ferrario, Gyorfi
  and Walk 2013), difference-based estimators (Rice 1984, cited from memory), minimax rates for
  the variance (Shen, Gao, Witten and Han 2020), ridge LOO identities (see also
  [split-leakage-barriers](../split-leakage-barriers/PROOF.md), Result 5), kernel-ridge rates
  (Caponnetto and De Vito 2007) and random-feature rates (Rudi and Rosasco 2017), noise and SNR
  estimation in linear models (Janson, Barber and Candes 2017) and generalized cross-validation
  (Golub, Heath and Wahba 1979; Luo, Li and Sur 2024 for rotationally invariant designs).
* Not found in the literature searched: a statement that two random-feature plateaus cannot
  identify the Bayes noise (Theorems A, B, C together). Absence from a limited search is not
  evidence of novelty.

Dated search record (2026-12-07, for Result L1; web search by title and arXiv abstracts, full texts not re-read except where noted): Bates, Hastie and Tibshirani,
"Cross-validation: what does it estimate and how well does it do it?" (arXiv 2104.00673, 2021; JASA 2023); Bayle, Bayle, Janson and Mackey, "Cross-validation Confidence Intervals for Test Error" (arXiv 2007.12671, 2020);
Austern and Zhou, "Asymptotics of Cross-Validation" (arXiv 2001.11111, 2020); Celisse and Guedj,
"Stability revisited: new generalisation bounds for the Leave-one-Out" (arXiv 1608.06412, 2016); Feldman and Vondrak, "High probability generalization bounds for uniformly stable algorithms with nearly optimal rate" (COLT 2019, arXiv 1902.10710);
Bousquet, Klochkov and Zhivotovskiy, "Sharper bounds for uniformly stable algorithms" (COLT 2020, arXiv 1910.07833; Corollary 8 read via ar5iv: constants unspecified);
Lei, "A Modern Theory of Cross-Validation through the Lens of Stability" (arXiv 2505.23592, 2025, abstract only);
O'Connell and Speiser, "A Theory of Cross-Validation Variance" (arXiv 2611.14463, November 2026, abstract only: an exact finite-sample variance identity, not a confidence interval).
Kearns and Ron (1999, "Algorithmic stability and sanity-check bounds for leave-one-out cross-validation"), Devroye and Wagner (1979) and Bousquet and Elisseeff (2002, "Stability and generalization") are cited from memory.
Second search pass (2026-12-07, Result L2): Fan, Grama and Liu, "Exponential inequalities for martingales with applications" (EJP 20, 2015, arXiv 1311.6273; only the abstract was seen, the scalar lemma was re-proved here); Blum, Kalai and Langford 1999 ("Beating the hold-out", progressive validation, cited from memory); Howard, Ramdas, McAuliffe and Sekhon 2021 ("Time-uniform, nonparametric, nonstationary inference") and Waudby-Smith and Ramdas 2024 ("Estimating means of bounded random variables by betting"), both cited from memory; Lei's monograph was confirmed to be Foundations and Trends in Statistics Vol. 1 No. 3-4 (search result, not read); the arXiv number 2611.14463 for the O'Connell and Speiser title was returned by search but its authors and abstract could not be confirmed in this pass. Nothing found gives a non-vacuous distribution-free finite-sample LOO interval for ridge.
No source found gives an explicit-constant finite-sample two-sided interval for the LOO risk of ridge; the McDiarmid argument of L1 is a standard combination of uniform stability with bounded differences
(its use for LOO is in the spirit of Celisse and Guedj and of Bousquet-Elisseeff), so priority is not claimed.
Mathlib still has no McDiarmid inequality (search of 2026-12-07); the one used is proved in this repository.

Dated search record (2026-12-06): arXiv and web searches on random-feature ridge, LOO, noise
variance estimation and identifiability, nearest-neighbour residual variance and minimum mean
squared error; Crossref and arXiv lookups confirmed the exact titles in the catalogue sources (arXiv 0804.0709, 1902.10822 and 2202.00395 and the 2018 Electronic Journal of Statistics paper were added for phase 2; their full texts were not re-read). GitHub
repository searches (three queries on noise identifiability with random features, irreducible
error by nearest neighbours, Bayes-noise plateau estimation) returned nothing. The full texts
of Caponnetto-De Vito, Rudi-Rosasco and Shen et al. were not re-read for this entry; the rate
statements are quoted from summaries and are marked as cited. Bousquet-Elisseeff 2002 and Rice 1984 are cited
from memory and are not catalogue sources. A Lean/Mathlib search was made on 2026-12-07 while formalizing: Mathlib has Hoeffding's lemma and sub-Gaussian Hoeffding bounds but no McDiarmid inequality and no product kernel, and no prior Lean formalization of this entry was found.

## Corrections recorded 2026-12-07 (found while formalizing in Lean)

* **D3 (iii).** McDiarmid cannot be applied literally: the bounded-difference constant holds only on configurations of distinct inputs. The formalization proves McDiarmid on an injective domain (atomless inputs, so inputs are a.s. distinct, and the neighbour-change counting is done for two arbitrary distinct-input configurations) and clips the labels to the interval so the estimator is bounded everywhere. The constants `(1+2γ)R²/(2n)` and `(1+2γ)Δ²/n` are unchanged; the volume bound `γ_d ≤ 3^d` is proved.
* **Theorem C.** The `n(n+1)/2` in the union bound counts unordered pairs (kernel entries are symmetric); a union over ordered pairs would exceed the budget `δ/2` per bank.
* **Theorem A and T1** hold for every `q ∈ [0,1]`, not only `q ∈ (1/2, 1]`. In T1 the fit need not be constant on cells: the cell error satisfies `e_c(+) + e_c(-) ≥ 2a²/M`, so one sign gives error `≥ a²/M`; `n < M` follows from `0 < τ < a_f²(M-n)/(4M)`.
* **Lemma 0** needs the predictor to have a finite second moment for the real-valued identity (otherwise both sides are infinite).
* **2026-12-07 (this pass): T7 and LOO bounds on `R`.** The earlier statement that bounds on `R` from LOO errors are normal approximations stands as a caveat on the old software behaviour; the finite-sample replacement is Result L1 (vacuous at realistic `lam`) and the holdout interval L1 (viii). Verdict software must use `holdout_risk_interval` (or `loo_risk_interval` when it is informative), not `z sd/sqrt(n)`.
* **T7.** Checked: for a fixed law only one kind of verdict can be wrong, so the error probability is at most `2δ/3 ≤ δ` as stated (no correction).

## Verification

* `solved/noise_confounding.py` (fractions and integers): exact ridge LOO (explicit refit and the
  closed form `e_i / (1 - H_ii)`), Lemma C0 constants, the discrete Theorem B laws, the exact
  Theorem A mixture and null laws and their total variation, the nearest-neighbour estimator and
  its exact expectation by enumeration, and the slack formulas.
* Phase 2 functions: `matched_pairs`, `pair_statistics`, `pair_bias_slack`, `pair_l_crit`,
  `pair_halfwidth`, `expected_pair_estimator` (exact law of `qbar`), `replicate_identity`,
  `plan_pairs`, `a_noise_limited_ceiling`, `decide_verdict`; tests check the pairing is disjoint and
  `X`-only (with ties and duplicates), `S_L` and `L_crit` are inverse, the exact conditional mean and
  Hoeffding tails for `qbar`, the replicate identity and its inequality, `plan_pairs(0.2) = 193`,
  `Var(q)` for Rademacher noise, the decision table, and the binomial tail used in T1.
* `tests/test_noise_confounding.py` (about 6 s): LOO closed form equals refit on 25 random
  instances; Lemma 0 and Prop E by enumerating every size-3 sample of a finite law under two
  kernels; the Lemma C0 bound on 40 random PSD pairs; Theorem B laws; Theorem A total variation for
  several `(M, n, q)` including `q = 1/2` and `M = 1`; the 1-NN identity (i) by enumeration on grids
  with ties and duplicates; the bounded-difference constant on random distinct-point
  replacements in `d = 1, 2, 3` and its failure with duplicates; edge cases (`n = 2`, constant `X`,
  ties, invalid input).
* Result L3: `solved/noise_confounding.py` functions `prefix_weights`, `risk_transfer_bound`, `transfer_bound`, `deployed_risk_interval`, `constant_feature_loo_law`, `binomial_tv`, `loo_stability_term_cs_sharp`, `loo_ci_halfwidth_cs_sharp`; `tests/test_noise_confounding.py` classes `LooRiskTransfer`, `LooRiskSharpCs`, `LooTwoPoint` (exact enumeration of every sample of a small law, exact two-point check on the constant-feature model, seeded Monte Carlo).
* Result L2: `solved/noise_confounding.py` functions `loo_stability_term_cs`, `loo_ci_halfwidth_cs`, `eb_psi`, `predictable_centres`, `eb_unit_halfwidth`, `progressive_validation_interval`, `prefix_losses`; `tests/test_noise_confounding.py` class `LooRiskSharper` (Cauchy-Schwarz bounded differences and the intermediate sum with exact Fractions, the scalar inequality on a grid, `E M_T <= 1` and the failure probability by exhaustive enumeration, a seeded Monte Carlo).
* Result L1: `solved/noise_confounding.py` functions `ridge_fit_primal`, `loo_errors_primal`, `loo_risk_primal`,
  `loo_ci_constants`, `loo_ci_halfwidth`, `loo_risk_interval`, `loo_samples_needed`, `replace_stability`,
  `removal_stability`, `fit_risk_halfwidth`, `loo_normal_halfwidth`, `holdout_halfwidth`, `holdout_risk_interval`,
  `holdout_breakeven_fraction`, `holdout_transfer_cost`; `tests/test_noise_confounding.py` (class `LooRiskInterval`): primal LOO
  equals the kernel LOO of Theorem C (exact), norm and prediction bounds, replace and removal stability on random and
  adversarial instances (worst ratio found 0.535), bounded differences over every one-point replacement, exact
  enumeration of all samples of size 3 from a 4-atom law (clipped and unclipped) confirming `E LOO_3 = E R(ghat_2)`,
  the two-sided tails with constants `B + Q` and `B + 2Q`, `|E D| <= sigma_g beta_rm`, the Hoeffding holdout coverage by exact
  binomial sums, the break-even identity, the transfer-cost sum, edge cases (`n = 2`, invalid arguments).
* Simulations (not in this repository; evidence only): two banks (Gaussian random Fourier and
  random ReLU) on 300 samples gave plateaus within about one standard error under both models of the
  Theorem B pair (0.555/0.557 versus 0.571/0.575, while the Bayes noise was 0.5 versus 0.2); on a
  smooth target in `d = 2` both plateaus and the nearest-neighbour estimate converged to the true
  0.25 from above (0.292, 0.261, 0.254 at `n = 100, 400, 1600` for one bank, 0.292, 0.262, 0.251
  for nearest neighbours).

## Scope and limitations

* Theorem C is non-asymptotic for `lam > 0` fixed; it does not cover `lam -> 0`.
* Theorem B applies to diagnostics that use `X` only through `T(X)`.
* Theorem A is uniformity over a class; it does not bound a single fixed `P`.
* T3 needs homoscedastic noise and a Lipschitz constant, which cannot be checked from data; T5
  needs genuinely independent relabelling of the same item; T7's bounds on `R` are normal
  approximations. Classification (Bayes error from replicate disagreement) is not treated.
* D1 for true LOO is in expectation only. D3 (iii) needs atomless `X`; the lower bound needs a
  smoothness assumption that cannot be checked from data (Theorem A).
* Result L1 is a correct finite-sample interval but vacuous for `lam kappa^{-1}` much below 1 at realistic `n`; it covers the
  ridge estimator on an explicit feature map with bounded labels, conditional on the bank, with the penalty `lam` fixed in
  advance (a data-selected `lam` needs a union bound over the grid). (vi) is formalized in `LOORiskFull.lean` (Result L2 and the transfer of L3 are formalized in `LOORiskL2Cs.lean`, `LOORiskL2EB.lean`, `LOORiskL2.lean`).
* The proportional regime `d ~ n` is outside this entry.

## AI disclosure

The statements, proofs and code were produced with the assistance of Anthropic Claude agents
and have not been independently reviewed. The simulations were run by an AI agent. Independent
mathematical review is pending.
