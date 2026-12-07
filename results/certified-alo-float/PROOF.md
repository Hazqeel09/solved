# A verified floating-point path for the certified ALO theorem: a-posteriori verification of float64 approximations

**Status: proof draft; independent mathematical review pending; Theorem 1 formalized in Lean 4 / Mathlib (see [FORMALIZATION.md](FORMALIZATION.md)).**
The real-number theorem of [`certified-alo-multinomial`](../certified-alo-multinomial/PROOF.md) says nothing about a program that
evaluates it in float64. This entry closes that gap without trusting any floating-point computation: floating-point
approximations are only *candidates*, and a checker that uses exact rational arithmetic on the IEEE values decides whether the
hypotheses of the real theorem hold. The checker's code (`solved/certified_alo_float.py`) was tested, not verified; the
statement it implements is proved and formalized (Theorem 1).

## Setting

As in the base entry: `A_j in R^{K x m}` (`j = 1..n`), labels `y_j`, diagonal `Lam = diag(lam) >= 0`, objective
`F(phi) = sum_j [lse(A_j phi) - (A_j phi)_{y_j}] + (1/2) phi' Lam phi`, a point `phi_hat`, `H = Hess F(phi_hat)`, a sample `i`,
`S_j = diag(pi_j) - pi_j pi_j'` with `pi_j = softmax(A_j phi_hat)`, `N = H - A_i' S_i A_i`, `eta_i`, `d = N^{-1} A_i' g_i`,
`phi~ = phi_hat + d`, `g^ = grad G(phi~)`, `gamma, rho, q, a, tau` and `M = A_i N^{-1} A_i'` exactly as there.

*Exact data.* `x`, `phi_hat`, `lam` are IEEE binary64 values (or integers), hence **rationals**; the designs `A_j` are built from
`x` and an integer zero-sum basis, so they are exact rational matrices. Every real quantity above is therefore a well-defined real
number (only `exp`, `log` and square roots are not rational).

*Untrusted floating-point candidates* (any matrices/vectors of IEEE values, produced in any order of operations, by any library,
in any rounding mode): `R` (meant to be `chol(H)^{-1}`), `Rb` (meant to be `chol(eta_B H - A_i' S_i A_i)^{-1}`), `dt` (meant to be `d`),
and a number `eta_B in [0,1)`.

## The checks

All checks are inequalities between explicit real numbers built from the data by `+ - * /`, `|.|`, finite sums, and enclosures of
`exp`; on IEEE inputs they are exact rational computations. Write `|R|` for the entrywise absolute value, `sqrt^+` for any rational
upper bound of a square root, and for the `exp` enclosure data: shifts `s_j`, rationals `elo_{jc}, ehi_{jc}`.

* **C0 (softmax at `phi_hat`).** `0 <= elo`, `elo_{jc} <= exp((A_j phi_hat)_c - s_j)`, `exp((A_j phi_hat)_c - s_j) <= ehi_{jc}`,
  `sum_c elo_{jc} > 0`; rounded values `plo_{jc} <= elo_{jc}/sum_d ehi_{jd}`, `plo >= 0`, `phi_{jc} >= ehi_{jc}/sum_d elo_{jd}`.
  Define the enclosure of `S_j`: `Slo_{cc} = plo_c - phi_c^2`, `Shi_{cc} = phi_c - plo_c^2`,
  `Slo_{cd} = -phi_c phi_d`, `Shi_{cd} = -plo_c plo_d` (`c != d`), `Sc = (Slo+Shi)/2`, `Sr = (Shi-Slo)/2`; and
  `Hc = sum_j A_j' Sc_j A_j + Lam`, `Hr = sum_j |A_j|' Sr_j |A_j|`.
* **C1 (`H > 0`).** With `Z = R Hc R'`, `E = |R| Hr |R'|`: `delta := min_l (Z_ll - E_ll - sum_{k != l} (|Z_lk| + E_lk)) > 0`.
* **C2 (`eta_i <= eta_B < 1`).** With `Mc = eta_B Hc - A_i' Sc_i A_i`, `Mr = |eta_B| Hr + |A_i|' Sr_i |A_i|`: the same margin
  computed with `Rb` in place of `R` is `delta_b > 0`.
* **C3 (the float direction `dt`; exact residual).** `r := N dt - A_i' g_i` is enclosed by `rc = Hc dt - A_i'(Sc_i A_i dt) - A_i' gc`
  (`gc = (plo_i + phi_i)/2 - e_{y_i}`) and `rr = Hr |dt| + |A_i|'(Sr_i |A_i dt|) + |A_i|'(phi_i - plo_i)/2`. Put
  `p := delta (1 - eta_B)`, `rho_l := |(R rc)_l| + (|R| rr)_l`, `eps >= sqrt^+(sum_l rho_l^2)/p`.
* **C4 (box constants).** `nuR_{jc} >= ||R A_j' e_c||`, `nuP_{jcc'} >= ||R A_j'(e_c - e_{c'})||`, `nuC_a >= ||R e_a||`.
* **C5 (softmax at the box around the ALO point).** For `j != i`, with `zc = A_j (phi_hat + dt)` and `zeta = nuR_{j.} eps`: exp enclosures
  of `zc - zeta - s_j'` and `zc + zeta - s_j'`, and rounded `p1lo <= elo'/sum ehi'`, `p1hi >= ehi'/sum elo'`.
* **C6.** `rhoB >= (A_j dt)_c - (A_j dt)_{c'} + nuP_{jcc'} eps` for all `j != i`, `c, c'`, `rhoB >= 0`; `E >= exp(rhoB)`;
  `qB >= 0` with `||R A_j'(e_c - e_{c'})||^2 <= p qB^2` (`j != i`); `gcen = sum_{j != i} A_j'((p1lo_j+p1hi_j)/2 - e_{y_j}) + Lam (phi_hat + dt)`,
  `grad = sum_{j != i} |A_j|'(p1hi_j - p1lo_j)/2 + |Lam| nuC eps`, `gammaB >= 0` with `sum_l (|(R gcen)_l| + (|R| grad)_l)^2 <= gammaB^2 p`;
  `LB >= 0` with `||R A_i'||_F^2 <= p LB`; `aB := qB gammaB E < 1`; `TB >= gammaB E (1 + aB/2 + aB^2/(1 - aB))`;
  `XiB >= 0` with `sum_c (nuR_{ic} eps)^2 <= XiB^2`.

## Results

1. **(Theorem 1, verification theorem; proved below and formalized.)** If C0-C6 hold, then for the exact data: `H` is positive
   definite; `eta_i <= eta_B < 1`; `a < 1` (so the hypotheses of the real theorem hold); the leave-`i`-out objective `G` has a
   unique minimiser `phi*`; and `||A_i phi* - A_i (phi_hat + dt)||_2 <= XiB + sqrt(LB) TB`. Nothing is assumed about how `R, Rb, dt, eta_B`
   were computed; bad candidates make a check fail.
2. **(Lemma A, a-posteriori inverse bound; Rump-style, known in substance.)** Let `M` be symmetric with `|M - Mc| <= Mr` entrywise, `R`
   arbitrary, and `Z = R Mc R'`, `E = |R| Mr |R|'`. If `delta <= Z_ll - E_ll - sum_{k != l}(|Z_lk| + E_lk)` for all `l`, with `delta > 0`, then
   `R M R' >= delta I`; hence `R` is invertible, `M > 0`, and `x' M^{-1} x <= ||R x||^2 / delta`. With `delta >= 0` (and `R` known
   invertible) `M >= 0`.
3. **(Lemma B, `N^{-1}` and the exact Newton direction.)** Under C1-C2, `N^{-1} <= R'R/(delta(1 - eta_B))` in the Loewner order; for every `u`
   with `||Ru|| <= nu` and `r` with `||Rr|| <= eps p`: `|u' N^{-1} r| <= nu eps`. Since `d - dt = -N^{-1} r`, every linear functional
   of `d` is known to `+- nu eps`.
4. **(Float evaluation of `exp`.)** `exp` is enclosed by the degree-23 Taylor polynomial of `t = x/2^s` (`|t| <= 1/4`) with the remainder of
   `Real.exp_bound`, followed by `s` outward-rounded squarings (Lean: `exp_taylor_enclosure`, `exp_square_chain`); arguments below `-200`
   use monotonicity. Softmax coordinates are enclosed by `elo_c/sum ehi`, `ehi_c/sum elo` (Lean: `sm_box`).
5. **(Implementation statement; evidence only.)** `certify_float` in `solved/certified_alo_float.py` computes the candidates in numpy and
   performs C0-C6 with `fractions.Fraction` on the exact IEEE values; it reports a certificate only if every check passes. The correspondence
   between the code and C0-C6 is by inspection and tests, not by proof (see Scope).

## Proofs

**Proof of Lemma A.** The true `Z' = R M R'` is symmetric and `|Z' - Z| <= |R| |M - Mc| |R|' <= E` entrywise (expand the triple
product; Lean `encl_triple`). So `Z'_ll >= Z_ll - E_ll` and `sum_{k != l}|Z'_lk| <= sum_{k != l}(|Z_lk| + E_lk)`, i.e. each row of `Z'`
has diagonal margin `>= delta`. For symmetric `Z'` with margins `>= delta`: `u'Z'u >= sum_l Z'_ll u_l^2 - sum_{l != k}|Z'_lk| (u_l^2 + u_k^2)/2 =
sum_l (Z'_ll - sum_{k != l}|Z'_lk|) u_l^2 >= delta |u|^2` (`2|u_l u_k| <= u_l^2 + u_k^2` and symmetry of `|Z'|`; Lean `gersh_psd`). If `R' u = 0` then
`0 = (R'u)' M (R'u) = u' Z' u >= delta|u|^2`, so `R'` is injective and `R` is invertible; every `x` is `R'u`, so `x' M x = u'Z'u > 0` for
`x != 0`. For the inverse: with `w = M^{-1}x`, `u` with `R'u = w`, `Q := x'w = w'Mw = u'Z'u >= delta |u|^2` and `Q = (Rx)'u`, so
`Q^2 <= |Rx|^2 |u|^2 <= |Rx|^2 Q/delta`, i.e. `Q <= |Rx|^2/delta`. ∎

**Proof of Lemma B.** By Lemma 3(a) of the base entry (`N >= (1 - eta_i) H`, hence `(1 - eta_i) x'N^{-1}x <= x'H^{-1}x`; Lean `Ninv_le_Hinv`),
Lemma A for `H` and `eta_i <= eta_B`: `x'N^{-1}x p <= |Rx|^2`. Cauchy-Schwarz in the `N` geometry (`(u'N^{-1}r)^2 <= (u'N^{-1}u)(r'N^{-1}r)`) gives
`(u'N^{-1}r)^2 <= (nu^2/p)(eps^2 p^2/p) = nu^2 eps^2`. ∎

**Proof of Theorem 1.**
*Step 1 (enclosures).* If `plo <= pi <= phi` and `plo >= 0` then `Slo <= S <= Shi` (the diagonal `pi - pi^2` is bounded using `pi >= plo >= 0`,
`pi^2 <= phi^2`, `pi^2 >= plo^2`; off-diagonal likewise), so `|S_j - Sc_j| <= Sr_j`; because `A_j` and `Lam` are exact, `|H - Hc| <= Hr`,
`|(eta_B H - A_i'S_iA_i) - Mc| <= Mr`, and `|r - rc| <= rr` componentwise (the three parts of `r = H dt - A_i'(S_i A_i dt) - A_i'g_i`
are enclosed separately; Lean `Hfull_encl`, `Mb_encl`, `r_encl`). `pi_j` is enclosed by C0 and `sm_box`.
*Step 2 (`H > 0`, `eta_i <= eta_B`).* C1 and Lemma A give `H > 0` and the congruence `R H R' >= delta I`. C2 and Lemma A (with `Rb`) give
`Rb(eta_B H - A_i'S_iA_i)Rb' >= delta_b I`, hence `eta_B H - A_i' S_i A_i >= 0`, i.e. `(A_i v)'S_i(A_i v) <= eta_B v'Hv` for all `v`, which is
`eta_i <= eta_B` (`eta_i` is the supremum of these ratios; Lean `eta_le_of_Mb`).
*Step 3 (the exact direction).* `dstep - dt = -N^{-1} r` (`N^{-1}(N dt - A_i'g_i) = dt - d`). By Step 1, `|(Rr)_l| <= |(R rc)_l| + (|R| rr)_l`, so C3 gives
`|Rr|^2 <= (eps p)^2`; by Lemma B, `|u'(d - dt)| <= nu eps` whenever `|Ru| <= nu`. With `u = A_j' e_c`: `A_j phi~` lies in the box
`A_j (phi_hat + dt) +- nuR eps`; softmax is enclosed on the box by C5 and `sm_box` (monotonicity of `exp`, shift invariance of softmax).
With `u = e_a`: `|phi~_a - (phi_hat + dt)_a| <= nuC_a eps`.
*Step 4 (the certificate quantities).* `rho = max_{j != i} range(A_j d)`: with `u = A_j'(e_c - e_{c'})`,
`(A_j d)_c - (A_j d)_{c'} = (A_j dt)_c - (A_j dt)_{c'} + u'(d - dt) <= rhoB` (C6). `q`: `q_j^2 = max (e_c - e_{c'})' A_j H^{-1} A_j' (e_c - e_{c'}) <=
|R A_j'(e_c - e_{c'})|^2/delta <= (1 - eta_B) qB^2`, so `q_j/sqrt(1 - eta_i) <= qB`. `gamma`: `g^ = grad G(phi~)` is enclosed componentwise by `gcen +- grad`
(each `softmax(A_j phi~)` by C5, `phi~_a` by the box; Lean `g_encl`), so `|R g^|` is bounded by `|R gcen| + |R| grad`, and
`gamma^2 = g^' N^{-1} g^ <= |R g^|^2/p <= gammaB^2` (Lean `gam_le`). `lambda_max(M)`: `b'Mb = (A_i'b)' N^{-1} (A_i'b) <= |R A_i' b|^2/p <= ||R A_i'||_F^2 |b|^2/p <= LB |b|^2`.
Hence `a = q gamma e^rho <= qB gammaB E = aB < 1`.
*Step 5 (conclusion).* `eta_i <= eta_B < 1`, `H > 0`, `a < 1` are the hypotheses of the base theorem (`certified_alo`), which gives the unique minimiser and
`||A_i phi* - A_i phi~|| <= sqrt(lambda_max(M)) tau`. From `-ln(1 - a) <= a + a^2/2 + a^3/(1 - a)` (`Real.abs_log_sub_add_sum_range_le`) and monotonicity,
`tau <= gammaB E (1 + aB/2 + aB^2/(1 - aB)) <= TB` (also if `q = 0`, where `tau = gamma e^rho`). Finally
`||A_i (phi~ - phi_hat - dt)||_2 <= XiB` by the box (`|(A_i (phi~ - phi_hat - dt))_c| <= nuR_{ic} eps`) and the triangle inequality gives the claim. ∎

## Verification (evidence, not proof)

Reproduce: `python -m pytest tests/test_certified_alo_float.py -q` (24 tests).

* *Soundness sweep* (a one-off run, not stored): 10 random problems, `n = 10..20`, `p = 2..4`, `K = 2..4`, `lam in {0.1, ..., 3}`, one with a scaled
  (high-leverage) row; 146 samples, 119 certified, 27 refused by `a < 1`; for 30 certified samples the exact leave-one-out minimiser was computed
  independently by 40-digit Newton (`solved.certified_alo.exact_loo_logits`) and compared: **0 violations**, bound / true error 3.1 (min), 7.1 (median), 1.5e3 (max).
* *Agreement with the mpmath path.* On a `n = 16, p = 2, K = 3` problem the certified sets agree and the ALO logits agree to 1e-9; the float-path logit
  bound is looser (the test asserts a ratio below 50; spot runs gave 2 to 4) (this certificate bounds `sqrt(lambda_max(M)) tau`, the mpmath path `||c|| + r2`; and `eta_B` is a rounded-up proved bound).
* *Adversarial.* Singular `H` (`p > n`, `lam = 0`, no intercept) is refused; `lam = 1e-14` is refused or sound; hostile `R` (zero, identity, 1e-3 I, random,
  1e6 I, a good `R` scaled by 0.9 or 1.01), hostile `Rb`, hostile `dt` (zero, random, 1e3), hostile `eta` (0, 0.999999, 5, NaN) never produce a bound that
  the exact refit violates; zero `R`, `eta >= 1`, `NaN` directions certify nothing. `NaN`/`inf` anywhere in `x`, `phi_hat`, `lam`, negative `lam`, bad labels, `K = 1`,
  ragged `x`, wrong lengths raise `FloatInputError`. `K = 2`, `intercept = "none"`, a single sample, and a near-`1` leverage case are covered.
* *Cost.* About 0.5 s for `n = 12`, `m = 11` (all samples), all in `Fraction` arithmetic with dyadic outward rounding; the cost is `O(n m^3)` exact operations
  per fit plus `O(m^3)` per sample and `eta_B` candidate, i.e. orders of magnitude above float64. This is a verifier for moderate `m`, not a drop-in speedup.

## Novelty and prior work

Search date 2026-12-07. Sources were read at abstract or snippet level only (web search results; the PDFs were not read in full): the statements below about their content
should be checked against the papers.

* *Verified numerics in floating point.* Rump, "Verification methods: Rigorous results using floating-point arithmetic" (Acta Numerica 19, 2010, pp. 287-449): a-posteriori
  verification of linear systems and eigenproblems from an approximate inverse and a residual, with INTLAB. Rump, "Verification of positive definiteness" (BIT 46, 2006) and
  Rump and Ogita, "Super-fast validated solution of linear systems" (J. Comput. Appl. Math. 199, 2006): verifying `A > 0` from a floating-point Cholesky factor of `A - cI` for a computed
  shift `c` (INTLAB `isspd`). Higham, *Accuracy and Stability of Numerical Algorithms* (SIAM, 2nd ed. 2002): backward-error bounds for Cholesky and linear solves; **not read here**, and not used:
  this entry never bounds floating-point errors, it checks the result.
* *Formal floating point.* Flocq (Coq) and Lean projects that port it (Flean, FloatSpec) formalize IEEE rounding; Lean's `Float` is documented as having a logical model
  not intended for such libraries; Mathlib has no binary64 theory. This entry needs none: the checks are rational, so Lean only formalizes the real-number implication (Theorem 1).

**What is known.** Lemma A is the standard technique of the Rump line of work (approximate inverse/Cholesky factor `R`, residual `R M R' - I`, Gershgorin or norm bound). I do not claim Lemma A or
the exp-by-Taylor-and-squaring enclosure as new.

**What I did not find, and claim as new in this form (a literature gap, not a proof of priority).** A rigorous float-path certificate for the *ALO error certificate of the base entry*: the
combination (1) `eta_i <= eta_B` through a separate congruence factor `Rb` (PSD of `eta_B H - A_i'S_iA_i` by interval Gershgorin), (2) `N^{-1}` obtained from the single factor of `H` and `eta_B`
(Lemma B) rather than a second factorisation, (3) the exact Newton direction replaced by an arbitrary float direction `dt` with a residual-based enclosure of `d - dt` in the `N^{-1}` geometry,
(4) an enclosure of the exact leave-`i`-out gradient `g^` at the unknown exact ALO point from a coordinate box, and (5) a machine-checked proof of the whole implication. The mathematical
validity does not depend on this. The search was not exhaustive (Google Scholar, MathSciNet and the INTLAB source were not consulted), so a prior verified-ALO or verified-softmax-regression statement may exist.

## Scope and limitations

* Proved for the exact real data defined by the IEEE inputs, for both model instances of the base entry (zero-sum intercept, all penalised) and unit sample weights; the weights/offset remark is not covered.
* The bound is for the **ALO-1 logits** only. No loss bound and no second-step (ALO-2) bound are produced by this path (the base theorem has them; porting them needs the same box argument for `c` and `r2`).
* The tightness is worse than the mpmath path (median bound/true error 7 versus 2 in the base entry's runs), and the certificate refuses when `cond(H)` is too large for float64 `R` to give `delta > 0`, when the leverage
  is too close to 1 for any `eta_B` in the search list, or when `a >= 1` is not proved. It never returns a number in those cases.
* **Trusted base.** (1) CPython exact `int`/`Fraction` arithmetic and `math.isqrt` (no floating point is used in the checker; `float -> Fraction` is exact). (2) The checker code
  (`_Exact`, `_Shared`, `_eta_margins`, `_verify_sample`, `exp_lo/exp_hi`, `_sqrt_up`, `_round_up/_round_down`) implements C0-C6 faithfully: **by inspection and tests only**, no machine-checked
  correspondence between the Python and the Lean `FloatCert` fields. (3) Lean's kernel and Mathlib for Theorem 1. (4) The modelling assumption that the designs `A_j` are those of the base entry. Not trusted: numpy,
  BLAS, the Cholesky/eig/solve routines, the rounding mode, the quality of `R`, `Rb`, `dt`, `eta_B`.
* The loop that computes the Taylor polynomial (`term = term t/(k+1)`) and the squaring chain are not formalized as programs; Lean proves the per-step lemmas (`exp_taylor_enclosure`, `exp_square_chain`, `sm_box`) for arbitrary sequences,
  and the Python is their instance.
* Not a statement about the arah code itself, which is outside this repository: it gives a route (compute in numpy, hand `R`, `Rb`, `dt` to the checker) that makes its outputs trustworthy.

## Disclosure

Drafted with AI assistance (Claude). The theorem, proofs, Lean development, code and tests were written and run by the assistant; the literature reading was limited to web search results.
No independent human or tool review of the proofs has taken place beyond the Lean kernel check of Theorem 1.
