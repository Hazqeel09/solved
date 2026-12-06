# Log-SNR Schedules, Finite-Mixture Tweedie Identity, Gaussian-Channel Wiener Risk, and Uniform Discretization

## Setting

- Variance-preserving schedule coefficient `alpha` in `(0, 1)`; `SNR(alpha) = alpha/(1-alpha)`, log-SNR `lambda(alpha) = ln SNR(alpha)` (Kingma et al. 2021, *Variational Diffusion Models*).
- Finite Gaussian mixture, unnormalised: `p(x) = sum_i w_i exp(-(x - mu_i)^2/(2 sigma^2))`, `w_i > 0`, `sigma > 0`, `K >= 1`.
- Scalar additive-noise channel `Y = g X + N` (Gaussianity is not used; only second moments and independence) on a probability space (SNR `g^2`), `X`, `N` square-integrable and independent, `E N = 0`, `E N^2 = 1`, `E X^2 = v > 0`.
- `mmse(v, s) := v/(1 + v s)` for `v, s > 0`.

## Results

1. **Log-SNR monotonicity and logistic inverse** (elementary). For `0 < a1 < a2 < 1`: `SNR(a1) > 0`, `SNR(a1) < SNR(a2)`, `lambda(a1) < lambda(a2)`; with `sig(l) = 1/(1+e^{-l})`: `sig(lambda(a1)) = a1` and `lambda(sig(l)) = l` for all real `l`. `Formal.Physics.DiffusionSNR.vp_ve_log_snr_monotone`.
2. **Tweedie identity for finite Gaussian mixtures** (Robbins 1956; Efron 2011). With `q_i(x) = w_i g_i(x)/p(x)` (posterior weights, `sum q_i = 1`): `p` is differentiable and `p'(x)/p(x) = (sum_i q_i(x) mu_i - x)/sigma^2`. `Formal.Physics.DiffusionSNR.tweedie_gaussian_score`.
3. **Wiener MMSE envelope.** For `v, s1 > 0`, `s1 < s2`: `0 < mmse(v,s1) < v`, `mmse(v,s1) < 1/s1`, `mmse(v,s2) < mmse(v,s1)`. `Formal.Physics.DiffusionSNR.gaussian_mmse_snr_bound`.
4. **Risk of linear estimators in the additive-noise channel Y = gX + N, computed from the channel** (Wiener; Guo-Shamai-Verdu 2005, Sec. II). For every real `c`: `E (X - c Y)^2 = (1 - c g)^2 v + c^2`; at `c* = g v/(1 + g^2 v)` the risk equals `v/(1 + g^2 v) = mmse(v, g^2)`, and `risk(c*) <= risk(c)` for all `c`. `Formal.Physics.DiffusionSNR.gaussian_channel_linear_mmse`.
5. **Derivative of the Gaussian-input rate formula.** For `v > 0`, `s >= 0`: `d/dt [(1/2) ln(1 + v t)]` at `t = s` equals `(1/2) v/(1 + v s) = (1/2) mmse(v, s)`. `Formal.Physics.DiffusionSNR.gaussian_rate_deriv_half_wiener`. **This is not the I-MMSE theorem**: `(1/2) ln(1 + v s)` is taken as the known value of `I(X; sqrt(s) X + N)` for Gaussian `X` (Cover-Thomas, 2nd ed., Sec. 9.1); it is not derived from the channel here.
6. **Uniform log-SNR spacing minimises the quadratic discretization cost.** For `Delta : Fin K -> R`, `K >= 1`, `Lambda = sum Delta_k`: `sum Delta_k^2 = Lambda^2/K + sum (Delta_k - Lambda/K)^2 >= Lambda^2/K`, with equality iff `Delta_k = Lambda/K` for all `k`. (The quadratic cost is a modelling choice, not derived from a diffusion sampler error.) `Formal.Physics.DiffusionSNR.schedule_discretize_err`.

## Proofs

1. Cross-multiplication by `(1-a1)(1-a2) > 0`; `ln` is strictly increasing; the inverse identities are algebra with `exp(ln q) = q`.
2. Chain rule: `g_i' = g_i (mu_i - x)/sigma^2`; sum over `i`, divide by `p(x) > 0`, and use `sum q_i = 1`.
3. `v < v(1+vs)`, `vs < 1 + vs`, and `v(1+vs1) < v(1+vs2)`.
4. Expand `(X - cgX - cN)^2 = (1-cg)^2 X^2 - 2(1-cg)c XN + c^2 N^2`. Independence and `E N = 0` give `E[XN] = E X E N = 0` (`IndepFun.integral_mul_eq_mul_integral`). The risk minus `v/(1+g^2 v)` equals `(1+g^2 v)(c - c*)^2 >= 0`.
5. Chain rule for `ln(1 + v t)`.
6. Expanding `sum (Delta_k - bar)^2 = sum Delta_k^2 - Lambda^2/K`; a sum of squares vanishes iff every term does.

## Not formalized

- **The I-MMSE theorem** `d/dsnr I(X; sqrt(snr) X + N) = (1/2) mmse(snr)` (Guo, Shamai, Verdu 2005), including its Gaussian-input case with `I` and `mmse` defined from the channel. Needs differential entropy / KL on `R^2` and the conditional-mean estimator, which are not developed here. Result 5 plus Result 4 give only the pieces; they do not prove the identity.
- That for Gaussian `X` the best linear estimator is the conditional mean (so Result 4's minimum is the true MMSE).

## Novelty and prior work

Known. Tweedie's formula: Robbins (1956), Efron (2011); I-MMSE: Guo-Shamai-Verdu (2005); log-SNR parametrisation: Kingma et al. (2021). The results are standard and no novelty is claimed. Earlier text called Result 5 "the I-MMSE derivative identity (Guo-Shamai-Verdu)"; that wording was removed since the theorem is a calculus fact about a closed form.

## Verification

Lean: `formal/Formal/Physics/DiffusionSNR.lean`. Python `tests/test_diffusion_snr.py`: exact four-outcome enumeration of `E (X - cY)^2` for `X = +-x0`, `N = +-1` (Result 4, including the identity `risk - min = (1+g^2 v)(c-c*)^2`); central finite differences of the mixture density for Tweedie and of the rate for Result 5 (float sanity checks); brute-force search over integer step vectors showing the uniform vector is the unique minimiser (Result 6); input validation.

## Scope and limitations

Scalar channel, second-moment hypotheses only. No statement about the diffusion sampler, SDE discretization error, or learned score networks.
