# Structured state-space recurrences: discretization stability, BIBO envelope, memory horizon, state-dimension bounds

## Setting

- Scalar channel, step `Delta > 0`. Real results use a decay rate `lambda > 0` (continuous dynamics `x' = -lambda x + b u`): ZOH `exp(-lambda Delta)`, forward Euler `1 - lambda Delta`, bilinear/Tustin `(1 - lambda Delta/2)/(1 + lambda Delta/2)`. Complex results use an eigenvalue `lambda` with `Re lambda < 0` (`x' = lambda x + b u`): ZOH `exp(Delta lambda)`, Tustin `(1 + Delta lambda/2)/(1 - Delta lambda/2)` (Gu, Goel, Re 2022).
- Scalar recurrence `h_{t+1} = a h_t + b u_t`, real `a, b`.
- Linear SSM over `R`, S4 convention: `x_t = A x_{t-1} + b u_t`, `y_t = c . x_t`, `x_0 = 0`, `A` an `N x N` real matrix, `b, c` in `R^N` (single input, single output; the state dimension is `N`). Markov parameters `h_k = c . A^k b` (the output `k` steps after a unit impulse, so `y_t = sum_k h_k u_{t-k}`; a pure delay `y_t = u_{t-k0}` has `h_k = [k = k0]`); Hankel matrix `H = [h_{i+j}]`; controllability matrix `K_L = [b, Ab, ..., A^{L-1} b]` (`N x L`).
- No spectral-radius hypothesis is made on `A` in the realization results (Results 6 to 8). Stability statements (Results 1 to 4) are scalar; no statement about the spectral radius of a general matrix is made.

## Results

1. (Elementary.) For `lambda, Delta > 0`: `0 < exp(-lambda Delta) < 1` and `2 <= lambda Delta -> 1 <= |1 - lambda Delta|`. `Formal.Physics.SSMStability.zoh_vs_euler_stab`. Moreover `|1 - lambda Delta| < 1 iff lambda Delta < 2`: `Formal.Physics.SSMStability.euler_stable_iff` (at `lambda Delta = 2` the factor has modulus 1: marginal, not growing).
2. (A-stability of the bilinear rule; Gu et al. 2022.) For `lambda, Delta > 0`: `|(1 - lambda Delta/2)/(1 + lambda Delta/2)| < 1` (`Formal.Physics.SSMStability.bilinear_tustin_stab`). For complex `lambda` with `Re lambda < 0` and `Delta > 0`: `|exp(Delta lambda)| < 1` (`Formal.Physics.SSMStability.zoh_complex_stab`) and `|(1 + Delta lambda/2)/(1 - Delta lambda/2)| < 1` (`Formal.Physics.SSMStability.tustin_complex_stab`).
3. (BIBO envelope.) If `|a| < 1`, `U >= 0`, `|u_t| <= U` for all `t`, then for every `T`: `|h_T| <= |a|^T |h_0| + |b| U (1 - |a|^T)/(1 - |a|) <= |a|^T |h_0| + |b| U/(1 - |a|)`. `Formal.Physics.SSMStability.ssm_bibo_l1_gain`.
4. (Attainment.) If `0 <= a < 1`, `b >= 0`, `U >= 0`, `h_0 >= 0` and `u_t = U` for all `t`, equality holds in the finite-horizon bound of Result 3: `|h_T| = a^T h_0 + b U (1 - a^T)/(1 - a)`. `Formal.Physics.SSMStability.ssm_bibo_attained`. (Attainment for other signs of `a, b` is not claimed.)
5. (Memory horizon.) If `0 < a < 1`, `0 < eps < 1`, `eps <= a^L`, then `L <= ln(1/eps)/ln(1/a) <= ln(1/eps)/(1 - a)`. `Formal.Physics.SSMStability.ssm_memory_horizon`.
6. (Hankel rank; Ho and Kalman 1966.) For every `N x N` matrix `A`, `b, c`, and all sizes `m, n`: `rank(H_{m,n}) <= N`, because `H_{m,n} = O_m K_n` with `O_m` having rows `c A^i`. `Formal.Physics.SSMStability.ssm_hankel_rank_le_state_dim` (factorization: `Formal.Physics.SSMStability.hankel_eq_obs_mul_ctrl`).
7. (A delay `y_t = u_{t-k0}` needs `N >= k0 + 1`.) If `h_{k0} = 1` and `h_k = 0` for the other `k <= 2 k0`, then `N >= k0 + 1`. `Formal.Physics.SSMStability.ssm_delay_kernel_state_dim`. This lower bound is a consequence of Result 6 (the Hankel block is the `(k0+1) x (k0+1)` anti-identity, of rank `k0 + 1`). That `N = k0 + 1` suffices (shift register) is checked in the Python tests only and is not formalized, so no tightness claim is made in Lean.
8. (Recall bottleneck.) If `L > N`, there is a nonzero `u in R^L` with `K_L u = 0`: the state `x_L = sum_j u_j A^j b` reached from `0` (where `u_j` is the input `j` steps before the end) is the same as for the zero window, so `L` real inputs cannot all be recovered from an `N`-dimensional state. `Formal.Physics.SSMStability.ssm_recall_not_injective` (existence only; no specific `u` is named).

## Proofs

1. `exp(-x) in (0, 1)` for `x > 0`. If `x >= 2`, `1 - x <= -1`. `|1 - x| < 1 iff -1 < 1 - x < 1 iff 0 < x < 2`.
2. Real: for `x = lambda Delta > 0` the denominator `1 + x/2 > 0` and `|1 - x/2| < 1 + x/2`. Complex: `|exp z| = exp(Re z)` and `Re z < 0`. For `z = Delta lambda/2` with `Re z < 0`, `|1 + z|^2 - |1 - z|^2 = 4 Re z < 0`, and `1 - z != 0` since `Re(1 - z) > 1`.
3. Induction: `|h_{t+1}| <= |a||h_t| + |b|U`, and the bound's right side `B_t` satisfies `|a| B_t + |b| U = B_{t+1}`. The second inequality is `1 - |a|^T <= 1`.
4. With the sign hypotheses all terms are nonnegative and `h_{t+1} = a h_t + b U` gives the closed form by induction (the geometric sum).
5. `eps <= a^L` gives `ln eps <= L ln a`, i.e. `L ln(1/a) <= ln(1/eps)`; and `ln(1/a) >= 1 - a` from `ln y <= y - 1`.
6. `(O_m K_n)_{ij} = (c A^i) . (A^j b) = c . A^{i+j} b = h_{i+j}`. `rank(O K) <= rank(O) <= N` since `O` has `N` columns.
7. The anti-identity is the identity with rows reversed, so has rank `k0 + 1`; apply Result 6 with `m = n = k0 + 1`.
8. `u -> K_L u` is a linear map from `R^L` to `R^N` with `N < L`, so its kernel is nontrivial (rank-nullity).

## Novelty and prior work

Known. Results 1, 2 are standard discretization facts used in S4 (Gu, Goel, Re 2022, Sec. 2-3). Result 3 is the textbook BIBO bound for a stable scalar recurrence (cf. Chen, *Linear System Theory and Design*, BIBO stability chapter) proved by induction; Result 4 is its geometric-sum equality case; Result 5 is the elementary log inequality `ln y <= y - 1` (Hardy, Littlewood, Polya, *Inequalities*). Result 6 is the easy direction of Ho-Kalman realization theory (Ho and Kalman 1966). Results 7 and 8 are immediate consequences. The converse (Hankel rank equals minimal realization dimension) is classical and is not formalized. Relevance to Mamba-type models (Gu and Dao 2023) is motivation only: those models have input-dependent `A, b`, which Result 6 to 8 do not cover.

## Verification

Lean module `formal/Formal/Physics/SSMStability.lean`. Python (`solved/ssm_stability.py`, `tests/test_ssm_stability.py`): exact `Fraction` Gaussian-elimination ranks of Hankel matrices of random systems, equality `H = O K`, shift-register realization of delay kernels (rank `k0 + 1`) and a random spot-check (not a proof; the proof is Result 6) that no small random system reproduces a lag-3 delay kernel, exact null vectors of `K_L` for `L > N`, exhaustive sign-input search for the BIBO envelope (attained for `a, b >= 0`), brute-force memory-horizon search, exact Euler stability region; float sampling checks for complex ZOH/Tustin (labelled non-certificates).

## Scope and limitations

Scalar-channel stability only (no statement on general `A`, on spectral radius of a matrix, or on selective/time-varying SSMs). Linear time-invariant, single-input single-output, real field. The previous "squared recall error `L - N`" counting identity has been removed because it did not involve an SSM operator.
