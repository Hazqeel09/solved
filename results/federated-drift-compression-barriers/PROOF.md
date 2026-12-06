# Top-k contraction, error feedback, client-drift decomposition and compressed averaging

## Setting

- `E` is a real inner product space; `d = |I|` coordinates for coordinate vectors `x : I -> R`.
- **Compressors.** `C : E -> E` is `delta`-contractive (`0 < delta <= 1`) if
  `||v - C v||^2 <= (1 - delta) ||v||^2` for all `v`. An unbiased random compressor `Y` of `m` is an
  `omega`-compressor if `E Y = m` and `E||Y - m||^2 <= omega ||m||^2` (Beznosikov et al. 2020 class
  U(zeta) with `zeta = omega + 1` for this one; the `(1 - delta)` contraction form is Karimireddy et
  al. 2019, Assumption A, whereas Beznosikov et al. parametrize it as `1 - 1/delta'`).
- **Error feedback (EF).** With gradients `g_t` and residual `e_t`: `e_{t+1} = (e_t + g_t) - C(e_t + g_t)`
  (Stich et al. 2018; Karimireddy et al. 2019). The step size can be absorbed into `g_t`.
- **Probability model for averaging.** A finite probability space `(Omega, p)`; `Y_i : Omega -> E` is
  client `i`'s compressor output with mean `m_i`.
- **Modelling hypotheses**, taken as such: the compressor is `delta`-contractive (Result 4), the
  clients' compressor fluctuations are pairwise uncorrelated, e.g. independent (Result 2), and the
  communication-computation cost model `t_comm/H + c H` (Result 5) is a stylized cost, not
  derived.

## Results

1. **Top-k contraction** (Stich, Cordonnier and Jaggi 2018). If `S` is a set of coordinates with
   `x_j^2 <= x_i^2` for all `i in S`, `j not in S` (so `S` indexes `|S| = k` largest entries), then
   `sum_{j not in S} x_j^2 <= (1 - k/d) sum_i x_i^2`; i.e. Top-k is `k/d`-contractive. Lean:
   `Formal.Stats.FedCompress.topk_contraction`.
2. **Variance of compressed averaging.** Assume (var) `E||Y_i - m_i||^2 <= omega ||m_i||^2`,
   `||m_i||^2 <= G2`, `omega >= 0`, and (unc) `E<Y_i - m_i, Y_j - m_j> = 0` for `i != j`. With
   `M = |I|` clients,
   `E||(1/M) sum Y_i - (1/M) sum m_i||^2 = (1/M^2) sum_i E||Y_i - m_i||^2 <= (omega/M) G2`.
   Lean: `Formal.Stats.FedCompress.parallel_compression_variance`.
3. **Client-drift (bias-variance) decomposition.** For `g_1..g_M` in `E` with mean `gbar`,
   `sum ||g_i||^2 = M ||gbar||^2 + sum ||g_i - gbar||^2`, hence `M ||gbar||^2 <= sum ||g_i||^2`.
   Lean: `Formal.Stats.FedCompress.client_drift_decomp`. (An elementary identity; "client drift"
   as in Karimireddy et al. 2020 is the heterogeneity term `sum ||g_i - gbar||^2`.)
4. **Error-feedback residual bound.** Let `C` be `delta`-contractive, `e` follow the EF recursion
   with `||g_t|| <= G`, `rho = sqrt(1 - delta)`, and `||e_0|| <= rho G/(1 - rho)` (e.g. `e_0 = 0`).
   Then `||e_t|| <= rho G/(1 - rho)` for all `t`. Lean:
   `Formal.Stats.FedCompress.error_feedback_residual_bound`. (Since `1 - rho = delta/(1 + rho)`,
   this is at most `2G/delta`.)
5. **AM-GM for the cost model `t_comm/H + c H`.** For `t_comm, c, H > 0`,
   `2 sqrt(c t_comm) <= t_comm/H + c H`, with equality iff `H = sqrt(t_comm/c)`. Lean:
   `Formal.Stats.FedCompress.comm_comp_amgm`.

## Proofs

1. Let `T = S^c`, `k = |S|`. Each entry of `S` is at least each entry of `T` in square, so
   `k * sum_T x^2 <= |T| * sum_S x^2`. Then `d sum_T = k sum_T + |T| sum_T <= |T| (sum_S + sum_T) =
   (d - k) sum_i x_i^2`.
2. Write `a_i = Y_i - m_i`. Then `(1/M) sum Y_i - (1/M) sum m_i = (1/M) sum a_i`, and
   `||sum a_i||^2 = sum_i sum_j <a_i, a_j>`. Taking `E` and using (unc), the cross terms vanish,
   leaving `(1/M^2) sum_i E||a_i||^2`, which is `<= (1/M^2) M omega G2` by (var).
3. `||g_i - gbar||^2 = ||g_i||^2 - 2<g_i, gbar> + ||gbar||^2` and `sum_i g_i = M gbar` give
   `sum ||g_i - gbar||^2 = sum ||g_i||^2 - M||gbar||^2`.
4. `||C v - v|| <= rho ||v||` (take square roots in the contraction). Hence
   `||e_{t+1}|| <= rho ||e_t + g_t|| <= rho (||e_t|| + G)`. If `||e_t|| <= rho G/(1 - rho)` then
   `rho(rho G/(1-rho) + G) = rho G/(1 - rho)`; induct on `t`.
5. `t/H + cH - 2 sqrt(c t) = (cH - sqrt(ct))^2/(cH) >= 0`, zero iff `cH = sqrt(ct)`, i.e.
   `H^2 = t/c`.

## Novelty and prior work

Known. Result 1: Stich, Cordonnier and Jaggi, *Sparsified SGD with Memory* (NeurIPS 2018). Result 4 is a
deterministic variant derived here from the same EF rule; those papers prove second-moment bounds
(e.g. Karimireddy et al. Lemma 3) rather than this statement;
Karimireddy, Rebjock, Stich and Jaggi, *Error Feedback Fixes SignSGD and other Gradient Compression
Schemes* (ICML 2019); compressor classes: Beznosikov, Horvath, Richtarik and Safaryan, *On Biased
Compression for Distributed Learning* (2020). Result 3 is the elementary parallel-axis identity;
client drift as a concept: Karimireddy et al., *SCAFFOLD* (ICML 2020). Result 2 is the variance of a
mean of uncorrelated variables. Result 5 is AM-GM. The earlier version of this entry assumed the
recursion `e_{t+1} <= (1 - delta)(e_t + G)`, which is a different (norm-contractive) model from the one
EF uses and was not derived from the update rule; Result 4 replaces it. Literature check
(2026-12-06): arXiv titles of 1809.07599, 1901.09847, 1910.06378 and 2002.12410 verified; lemma and
theorem numbers in those papers were not checked. No GitHub tracker search; the search may be
incomplete. No novelty is claimed.

## Verification

- Lean: `formal/Formal/Stats/FedCompress.lean` (kernel-checked, standard axioms only).
- Python (`tests/test_fed_compress.py`): actual Top-k compression, with the discarded energy compared
  against the minimum over all `k`-subsets (so Top-k is optimal and obeys the bound exactly) and
  equality for constant vectors; the exact law of the unbiased rand-k compressor, with exact
  enumeration of the full product space of `M` independent compressors to check
  `E||avg error||^2 = (1/M^2) sum var_i <= (omega/M) G2` (equality-case structure, `k = d` zero error,
  `M` clients divide the single-client error by `M` for identical inputs); the drift identity on
  random rational gradients; simulated EF runs with Top-k compared against `rho G/(1-rho)` with
  `mpmath.iv`; zero residual without compression; and a grid check for AM-GM uniqueness.

## Scope and limitations

- Deterministic inequalities and one finite-probability variance identity; no convergence rate of
  compressed or federated SGD is proved.
- Result 2 assumes uncorrelated fluctuations (implied by, but weaker than, independence), and the
  `omega`-compressor property as a hypothesis (rand-k satisfies it, checked in the tests).
- Result 4 uses a norm bound on the (scaled) gradients; stochastic-gradient variance terms and the
  `1/delta^2` second-moment bounds of Karimireddy et al. are not formalized.
- The cost model in Result 5 is not derived from a communication/optimization analysis.
