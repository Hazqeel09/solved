# Aliasing, jitter attenuation, Poisson clutter, and Wald's identity with the SPRT sample-size bound

Motivation only: asynchronous event streams are sometimes compared with frame sampling for frequency discrimination. Nothing below is a performance claim about any device.

## Setting

- Aliasing: `N > 0` uniform samples; frequencies are integers `k` (complex case) or reals with sampling rate `f_s > 0` (cosine case).
- Jitter: timestamp error `ε ~ N(0, σ²)`.
- Sequential sampling (Wald): i.i.d. draws from a probability vector `q` on a finite set `X`; a deterministic (non-randomised) stopping rule is any `stop : List X → Bool` of the history (newest first), with forced stop at horizon `T`. `seqE q stop n h F` is the expectation of `F(stopped history)` by backward induction over the sampling tree.
- Identification with the product space (modelling definition, not proved in Lean): a bounded stopping time `τ` of the coordinate filtration on `X^T` has `{τ = n}` determined by the first `n` coordinates, so a rule `stop(h)` reproducing it exists. Summing out the coordinates after `τ` (their probabilities sum to 1) turns `E[F(X_1..X_τ)]` into the nested sum defining `seqE`. The Python tests check this against brute-force enumeration of `X^T`.
- SPRT bound: `q1` (alternative), `q0` (null) with full support; `A` is a decision event determined by the stopped history; `KL(q1‖q0) = Σ q1 log(q1/q0)`.

## Results

1. (Elementary; Shannon 1949) For `f_s>0`, integers `k,n`: `cos(2π(f+k f_s)n/f_s) = cos(2π f n/f_s)` and the folding identity; if `f_s/2 < f_max < f_s` then `f_s-f_max ∈ (0, f_s/2)` has identical samples. `nyquist_aliasing_wall`.
2. (Elementary) For `N>0`, integers `k,k'`: `exp(2πi k n/N) = exp(2πi k' n/N)` for all integers `n` iff `k ≡ k' (mod N)`. `dft_alias_iff`.
3. (Characteristic function of the normal law, e.g. Mathlib `charFun_gaussianReal`) `E exp(2πi f ε) = exp(-2π² f² σ²)` for `ε ~ N(0,σ²)`. `jitter_phasor_gaussian`.
4. (Elementary algebra) `A = exp(-2π²f0²σt²) ∈ (0,1)` and `1-δ ≤ A ⇔ σt ≤ √(-ln(1-δ))/(√2 π f0)`. `poisson_jitter_atten`.
5. (Elementary calculus) For `λ1,λ0,c>0`: `D(a,b)=a ln(a/b)-a+b` is `≥0`, zero iff `λ1=λ0`, and `λ1≠λ0 ⇒ D(λ1+c,λ0+c) < D(λ1,λ0)`. `poisson_kl_clutter_degradation`. (`D(a,b)` is the KL rate of Poisson processes of rates `a,b`; that interpretation is not formalized.)
6. **Wald's identity** (Wald 1944; it also follows from Doob optional stopping, Williams, *Probability with Martingales*, 10.10): for any `z : X → ℝ`, stopping rule and horizon `T`, `E[S_τ] = μ E[τ]` with `S_n = Σ z(X_i)`, `μ = Σ q z`. `wald_identity`.
7. **Wald's lower bound on the expected sample size** (Wald 1945, in the discussion of the average sample number; section and equation numbers not verified here), proved without assuming Wald's identity: `binKL(P1(A), P0(A)) ≤ KL(q1‖q0) · E1[τ]`. `sprt_asn_lower_bound`.
8. For `a,b ∈ (0,1)`: `a ln(1/b) - ln 2 ≤ binKL(a,b)`. `binKL_floor`.
9. If `P0(A)=α`, `P1(A)=1-β` with `α,β ∈ (0,1)` and `KL(q1‖q0)>0`, then `E1[τ] ≥ ((1-β) ln(1/α) - ln 2)/KL(q1‖q0)`. `sprt_asn_lower_bound_error_form`.

## Proofs

1. Arguments differ from the frequency-shift/folding by integer multiples of `2π`; `cos` is `2π`-periodic and even.
2. If `k = k' + mN` then the arguments differ by `m n · 2πi`. Conversely, `n=1` and `exp x = exp y ⇔ x-y ∈ 2πiℤ` give `k/N - k'/N ∈ ℤ`.
3. Mathlib's characteristic function of the Gaussian, `t ↦ exp(itμ - vt²/2)`, at `t = 2πf`.
4–5. Monotonicity of `exp`/`log`; `ln x ≤ x-1` with equality only at 1 for nonnegativity and rigidity; for degradation, `g(t)=(λ1+t)ln((λ1+t)/(λ0+t))-(λ1-λ0)` has `g'(t)=ln r+1-r<0` with `r=(λ1+t)/(λ0+t)≠1`.
6. Let `M_g = S(g) - μ|g|`. By induction on the remaining fuel `n`, `seqE n h M = M(h)` for every history `h`: at a stopped state both sides equal `M(h)`; otherwise `Σ_x q(x) M(x::h) = M(h) + Σ q z - μ Σ q = M(h)`. At `h=[]`, `M([])=0`. Linearity of `seqE` in `F` (with no constant term) gives `E[S]-μE[τ]=0`.
7. Induction over the tree shows that, for `a_i(h) = Ei_h[1_A]`, the invariant `0≤a_i≤1, (a1=0⇔a0=0), (a1=1⇔a0=1)` holds (full support) and `binKL(a1(h),a0(h)) ≤ E1_h[S] - S(h)` with `S` the log-likelihood-ratio sum. The step is the chain rule: `Σ_x q1(x)[log(q1/q0)(x)+binKL(a1(x),a0(x))]` equals the sum of two log-sum expressions with weights `(q1 a1, q0 a0)` and `(q1(1-a1), q0(1-a0))`, which the log-sum inequality bounds below by `binKL(Σq1a1, Σq0a0)`. Combine with Result 6 (`E1[S_τ] = KL·E1[τ]`).
8. `binKL(a,b) = [a ln a + (1-a)ln(1-a)] + a ln(1/b) + (1-a) ln(1/(1-b))`; the bracket is `≥ -ln 2` (from `ln x ≤ x-1` at `1/(2a)`, `1/(2(1-a))`), the last term is `≥0`.
9. Results 7 and 8 and `KL>0`.

## Novelty and prior work

Known. Results 1–5 are textbook; Wald's identity is due to Wald (1944) and the lower bound on the expected sample size to Wald (1945). The only addition is the Lean formulation. Search (2026-12-06): Mathlib grep for "Wald" (no hits), one web search for a Lean/Mathlib formalization of Wald's identity or the SPRT sample-size bound (none found), arXiv API query (no relevant hit). No earlier Lean treatment found; the search may be incomplete. No novelty is claimed.

A previous version of this entry stated a closed-form "frequency CRLB" expression with no intensity model and no source. An independent check against the exact Poisson Fisher information for intensity `λb + λs(1 + m cos 2πft)` showed that it does not match that model, including its clutter dependence. It was removed; no Cramér–Rao result is claimed.

## Verification

Lean: `formal/Formal/Stats/EventSpectral.lean` (1–5), `formal/Formal/Stats/WaldSequential.lean` (6–9). Python (`tests/test_event_spectral.py`): DFT aliasing against numerical complex exponentials; the Gaussian jitter factor against numerical quadrature (non-certificate); the tree expectation against brute-force enumeration of `X^T`; Wald's identity in exact rationals for random laws, increments and rules, plus a clairvoyant (non-stopping) rule where it fails; the SPRT bound on exact enumerations with `mpmath.iv` intervals (strict separation where the bound is not an equality; interval overlap in the one case where it is exact).

## Scope and limitations

- No Cramér–Rao or Poisson Fisher-information statement is made or formalized.
- Finite alphabet, bounded horizon, i.i.d. samples, deterministic stopping rules; unbounded stopping times and general measure spaces are not covered.
- The bound is not claimed to be attained in general.
- No operational claim is made.
