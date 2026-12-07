# Two random-feature banks cannot identify the Bayes noise: confounding, stability and what can be certified

**Status: proof draft; independent mathematical review pending. Lean formalization: covers every numbered result except the cited-only items (D2, rates, simulations), including the i.i.d.-to-kernel bridge; see [FORMALIZATION.md](FORMALIZATION.md) and `formal/Formal/Stats/NoiseConfounding.lean` (kernel-checked; review status unchanged).**
Phase 2 (T0-T7, below) was added after the first version and is equally unreviewed.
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
(2, 6, 12 for `d = 1, 2, 3`, and at most `3^d` in general by a volume argument). Replacing sample `k`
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
(finite sample) or normal approximations; the bounds on `R` from LOO errors are normal approximations
of an average of dependent terms and are not finite-sample guarantees. If both rules fire, a stated
assumption is contradicted by the data, and the right output is `inconsistent`.
Simulations (not in this repository) with valid assumptions gave no wrong verdicts; a wrong `L`
(a hashed fine-scale component) gave false `noise_limited` certificates, as T1 and T4 predict.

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
* The proportional regime `d ~ n` is outside this entry.

## AI disclosure

The statements, proofs and code were produced with the assistance of Anthropic Claude agents
and have not been independently reviewed. The simulations were run by an AI agent. Independent
mathematical review is pending.
