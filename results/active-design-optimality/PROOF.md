# Rank-one precision updates, Gaussian information gain as a submodular set function, Kiefer–Wolfowitz equivalence, and greedy selection

("Information-geometric" in earlier versions of the title was decoration; no information-geometric
result is used or proved.)

## Setting

- `n` is a finite index type, `d = |n| ≥ 1`. `A ∈ ℝ^{n×n}` is symmetric positive definite (`A ≻ 0`), read as the
  precision of a Gaussian prior (or posterior) on a parameter in `ℝ^n`; a candidate measurement is a vector
  `v ∈ ℝ^n` (already scaled by the noise level), and observing it replaces `A` by `A + v vᵀ`. This
  Gaussian reading is *motivation*; every theorem below is a statement about matrices.
- Notation: `q_A(u, v) = uᵀ A⁻¹ v`; `ΔI(A → B) = ½ ln(det B / det A)` (the Gaussian mutual-information gain
  when `B` is the precision after the observation; this is the definition used in Lean, `mutualInfoGain`).
- For a finite index set `ι` of candidates `v : ι → ℝ^n` and `S ⊆ ι`: `A_S = A + Σ_{i∈S} v_i v_iᵀ` and
  `f(S) = ΔI(A → A_S) = ½ ln(det A_S / det A)`.
- A *design space* is a finite nonempty set `α` with feature map `φ : α → ℝ^n`; a *design* is
  `w : α → ℝ_{≥0}` with `Σ w = 1`; `M(w) = Σ_x w(x) φ(x) φ(x)ᵀ`.
  `w` is *D-optimal* if `det M(w') ≤ det M(w)` for every design `w'`.
- No modelling assumption other than the above is used.

## Results

1. **Sherman–Morrison update** (Sherman–Morrison 1950; Bartlett 1951). For `A ≻ 0`, `v, u ∈ ℝ^n`, `s = vᵀA⁻¹v`:
   `(A + vvᵀ)⁻¹ = A⁻¹ − (1+s)⁻¹ (A⁻¹v)(A⁻¹v)ᵀ` and
   `uᵀA⁻¹u − uᵀ(A+vvᵀ)⁻¹u = (uᵀA⁻¹v)²/(1+s) ≥ 0`. Lean: `sherman_morrison_update`.
2. **Matrix determinant lemma.** For all `u, v`: `det(I + u vᵀ) = 1 + vᵀu`; for `A ≻ 0`:
   `det(A + vvᵀ) = det A · (1 + vᵀA⁻¹v)`, hence `ΔI(A → A+vvᵀ) = ½ ln(1 + vᵀA⁻¹v)`. Lean: `matrix_det_lemma`.
3. **One-step comparison of two marginal gains** (elementary consequence of 1, 2). For `A ≻ 0`, `v, w`:
   `0 ≤ ΔI(A → A+vvᵀ)`; `ΔI(A+wwᵀ → A+wwᵀ+vvᵀ) ≤ ΔI(A → A+vvᵀ)`; and equality in the second iff
   `vᵀA⁻¹w = 0`. Lean: `mi_monotone_submodular`. (This is the one-step statement only; the set-function
   statement is result 3'.)
3'. **`f` is a normalized, monotone, submodular set function** (stated for Gaussian processes in Srinivas et al.
   2012, §2 and §5.1, citing Krause–Guestrin 2005; here a self-contained matrix proof). For `A ≻ 0`
   and `v : ι → ℝ^n` on a finite (decidable) index type: `f(∅) = 0`; `S ⊆ T ⇒ f(S) ≤ f(T)`; and
   `S ⊆ T ⇒ f(T ∪ {x}) − f(T) ≤ f(S ∪ {x}) − f(S)` for every `x`. Lean:
   `gaussian_mi_set_function_monotone_submodular`.
4. **Two-candidate determinant.** `det(A + v₁v₁ᵀ + v₂v₂ᵀ)/det A = (1+s₁)(1+s₂) − c²` with `s_i = v_iᵀA⁻¹v_i`,
   `c = v₁ᵀA⁻¹v₂`; hence `ΔI(A → A+v₁v₁ᵀ+v₂v₂ᵀ) ≤ ½ln(1+s₁) + ½ln(1+s₂)`. Lean: `two_candidate_corr_loss`.
5. **Batch subadditivity** (Hadamard–Fischer type inequality). For `A ≻ 0` and any `k` vectors,
   `ΔI(A → A + Σ v_i v_iᵀ) ≤ ½ Σ ln(1 + v_iᵀA⁻¹v_i)`. Lean: `batch_mi_subadditive`.
6. **Equicorrelated batches.** For `K(s, ρ) = (1−ρ)s·I_k + ρs·𝟙𝟙ᵀ`, `s > 0`, `1 + (1−ρ)s > 0`:
   `det(I_k + K(s,ρ)) = (1+(1−ρ)s)^{k−1}(1+(1+(k−1)ρ)s)`; for `k ≥ 2` and `0 ≤ ρ₁ < ρ₂ ≤ 1` the determinant
   strictly decreases from `ρ₁` to `ρ₂`. Lean: `equicorrelated_batch_mi`.
7. **Kiefer–Wolfowitz equivalence on a finite design space** (Kiefer–Wolfowitz 1960). For a design `w` with
   `M = M(w) ≻ 0` and `q(x) = φ(x)ᵀM⁻¹φ(x)`: (a) `Σ_x w(x) q(x) = d`, hence `max_x q(x) ≥ d`;
   (b) `(d/dt) ln det((1−t)M + tφ(x)φ(x)ᵀ)|_{t=0} = q(x) − d`; (c) `w` is D-optimal among designs with
   `M(w') ≻ 0` iff `max_x q(x) ≤ d` (so `= d`). Lean: `kiefer_wolfowitz_equiv`.
7'. **Existence of a D-optimal design.** If some design has `M ≻ 0`, there is a design `w*` with `M(w*) ≻ 0`
   and `det M(w) ≤ det M(w*)` for **all** designs `w`. Lean: `exists_d_optimal_design`. Combined with 7 this
   gives a design with `max_x q(x) = d`.
8. **A-, D-optimality and trace chain** (AM–GM on eigenvalues; Pukelsheim 2006). For `Λ ≻ 0` of dimension `d`:
   `((1/d) tr Λ)⁻¹ ≤ (det Λ)^{−1/d} ≤ (1/d) tr(Λ⁻¹)`. Lean: `a_opt_d_opt_trace_chain`.
9. **Greedy guarantee for monotone submodular functions** (Nemhauser–Wolsey–Fisher 1978). If `f` is a
   normalized monotone submodular set function (`f ∅ = 0`), `O ⊆ U`, `k = |O| ≥ 1`, and `S_0 = ∅` with every
   step choosing an element of maximal marginal gain over `U` (formally: the gain of every `x ∈ U` is at most
   the gain actually realised), then `f(O) − f(S_{t+1}) ≤ (1 − 1/k)(f(O) − f(S_t))`,
   `f(S_m) ≥ (1 − (1−1/k)^m) f(O)` for all `m`, and `f(S_k) ≥ (1 − 1/e) f(O)`. Lean:
   `greedy_submodular_ratio`.
9'. **Greedy guarantee for Gaussian information gain.** Result 9 applies to `f(S) = ΔI(A → A_S)` by result 3'.
   Lean: `greedy_gaussian_mi_ratio`.

## Proofs

1. Let `R = A⁻¹ − (1+s)⁻¹(A⁻¹v)(A⁻¹v)ᵀ`. Then `(A + vvᵀ)R = I + vvᵀA⁻¹ − (1+s)⁻¹ v vᵀA⁻¹ − (1+s)⁻¹ s
   v vᵀA⁻¹ = I + (1 − (1+s)(1+s)⁻¹) vvᵀA⁻¹ = I`, so `R = (A+vvᵀ)⁻¹`.
   The variance identity follows by applying
   `uᵀ·u` to `R` and noting `(uᵀA⁻¹v)² ≥ 0`, `1 + s > 0` (as `A⁻¹ ≻ 0`).
2. Apply Schur complements to `[[1, −vᵀ],[u, I]]` in both orders to get `det(I + uvᵀ) = 1 + vᵀu`. Then
   `A + vvᵀ = A(I + (A⁻¹v)vᵀ)` and multiplicativity of `det`. The gain formula is `ln(det(A+vvᵀ)/det A)`.
3. By 2, the gain of `v` at `A` is `½ln(1+q_A(v,v))` and at `A + wwᵀ` is `½ln(1+q_{A+wwᵀ}(v,v))`. By 1,
   `q_{A+wwᵀ}(v,v) = q_A(v,v) − q_A(v,w)²/(1+q_A(w,w))`. So the second gain is no larger (log is monotone),
   with equality iff `q_A(v,w)² = 0`.
3'. With `P_S = A_S ≻ 0` (induction using `vvᵀ ⪰ 0`): for `x ∉ S`, 2 gives
   `f(S ∪ {x}) − f(S) = ½ ln(1 + q_{P_S}(v_x,v_x)) ≥ 0`. Monotonicity follows by adding the elements of
   `T \ S` one at a time. For submodularity, take `S ⊆ T`; if `x ∈ T` the left difference is `0` and the right
   is `≥ 0` by monotonicity. If `x ∉ T`, adding the elements of `T \ S` to `A_S` one at a time lowers
   `q(v_x, v_x)` at each step by result 1 (the drop is `≥ 0`), so `q_{P_T}(v_x,v_x) ≤ q_{P_S}(v_x,v_x)`, and
   the logarithm is monotone.
4. Expand `det(A + [v₁ v₂][v₁ v₂]ᵀ) = det A · det(I₂ + G)` with the Gram matrix `G` in the `A⁻¹` inner product;
   `det(I₂ + G) = (1+s₁)(1+s₂) − c²`. Since `c² ≥ 0`, the ratio is at most `(1+s₁)(1+s₂)`.
5. With `G = Vᵀ A⁻¹ V` (PSD), `det(A + VVᵀ)/det A = det(I + G) ≤ Π (1 + G_ii)` (Hadamard–Fischer);
   (the Lean proof is by induction on `k` using 2).
6. `K(s,ρ)` has eigenvalue `(1−ρ)s` with multiplicity `k−1` and eigenvalue `(1+(k−1)ρ)s`, which gives the
   determinant. Writing `φ(ρ) = (1+(1−ρ)s)^{k−1}(1+(1+(k−1)ρ)s)`, `φ'(ρ) = −k(k−1)s²ρ(1+(1−ρ)s)^{k−2} < 0`
   for `ρ ∈ (0,1]`, so `φ` is strictly decreasing on `[0,1]`.
7. (a) `Σ w(x) q(x) = tr(M⁻¹ Σ w(x)φφᵀ) = tr(I) = d`, and a weighted average is at most the maximum.
   (b) For small `t`, `(1−t)M + tφφᵀ = (1−t)M(I + (t/(1−t))(M⁻¹φ)φᵀ)`, so
   `ln det = ln det M + d ln(1−t) + ln(1 + (t/(1−t)) q(x))`, with derivative `q(x) − d` at `0`.
   (c) If `w` is D-optimal then moving mass toward `x` cannot increase `ln det`, so the derivative in (b) is
   `≤ 0`: `q(x) ≤ d`. Conversely, if `q ≤ d` everywhere, for any design `w'` with `M' ≻ 0`, the inequality
   `ln det(M⁻¹M') ≤ tr(M⁻¹M') − d` (`ln λ ≤ λ − 1` on the eigenvalues of `M^{-1/2}M'M^{-1/2}`) gives
   `ln det M' − ln det M ≤ Σ w'(x) q(x) − d ≤ 0`.
7'. The set `K` of designs is closed and bounded in `ℝ^α`, hence compact; `w ↦ det M(w)` is continuous (a
   polynomial in the entries of `w`). It attains a maximum at some `w*` on `K`. Because a design `w₀` with
   `M(w₀) ≻ 0` exists, `det M(w*) ≥ det M(w₀) > 0`; `M(w*) ⪰ 0` as a nonnegative combination of `φφᵀ`, and a
   positive semidefinite matrix with nonzero determinant is positive definite.
8. With `λ_i` the eigenvalues of `Λ`: `(Πλ_i)^{1/d} ≤ (Σλ_i)/d` (AM–GM) gives the left inequality
   after inverting; AM–GM for `λ_i⁻¹` gives the right one.
9. Telescoping with submodularity: `f(O) − f(S_t) ≤ f(S_t ∪ O) − f(S_t) ≤ Σ_{x∈O}(f(S_t ∪ {x}) − f(S_t))
   ≤ k (f(S_{t+1}) − f(S_t))`; rearrange to the contraction, iterate with `f(S_0)=0`, and use `1 − 1/k ≤ e^{−1/k}`.
9'. Hypotheses of 9 for `f` are results 3' (and `f(∅) = 0`).

## Novelty and prior work

Status: **known**. Every result is classical or a direct combination of classical results:

- Sherman–Morrison (doi:10.1214/aoms/1177729893), Bartlett (doi:10.1214/aoms/1177729698); matrix determinant lemma;
  Hadamard–Fischer inequality: standard matrix analysis.
- Kiefer–Wolfowitz, *Canad. J. Math.* 12 (1960) 363–366 (doi:10.4153/CJM-1960-030-4); existence of optimal
  designs and the criteria chain: Pukelsheim, *Optimal Design of Experiments*, SIAM 2006
  (doi:10.1137/1.9780898719109).
- Submodularity of Gaussian information gain: Srinivas, Krause, Kakade, Seeger, *IEEE Trans. Inf. Theory* 58 (2012)
  3250–3265 (doi:10.1109/TIT.2011.2182033), §2 and §5.1, who attribute it to Krause and Guestrin (UAI 2005; not
  independently checked). (Krause–Singh–Guestrin 2008 treat a different, non-monotone criterion and are not used.)
- Greedy `(1 − (1−1/k)^k)` bound: Nemhauser, Wolsey, Fisher, *Math. Programming* 14 (1978) 265–294
  (doi:10.1007/BF01588971).

Search record (2026-12-06): Crossref DOI/title lookups for all of the above; arXiv text of Srinivas et al.
(arXiv:0912.3995) checked for the placement of the submodularity statement. No search of GitHub or of
Lean/Mathlib trackers for a prior formalization of the Kiefer–Wolfowitz theorem was performed beyond a
grep of the pinned Mathlib. Nothing here is claimed to be new.

## Verification

Lean module `formal/Formal/Stats/ExperimentalDesign.lean` (namespace `Solved.Stats.Design`) proves results
1–9'. The Python tests (`tests/test_experimental_design.py`) use exact `Fraction` arithmetic and independent
oracles:

- exhaustive enumeration of all pairs `S ⊆ T` and elements `x` on random positive-definite instances to check
  monotonicity and diminishing returns of `det(A + Σ_S v vᵀ)/det A`, via exact ratio comparison (no logarithms);
- exact brute-force optimal `k`-subsets versus greedy, checking the greedy ratio bound as the exact integer
  inequality `R(S_m)^{k^m} ≥ R(O)^{k^m − (k−1)^m}`;
- an exact rational grid search over designs on `{−1, 0, 1}` for the quadratic model, finding the D-optimum
  `(1/3,1/3,1/3)` with exact maximum leverage `3 = d`, and comparison of a floating-point solver with a
  grid maximum on random feature sets (float sanity check, not a certificate);
- the closed forms of results 1, 2, 4, 6 against direct determinant and inverse computations.

## Scope and limitations

- Results are for finite design spaces and finite-dimensional parameters. The Gaussian interpretation of
  `ΔI` is motivation only: no statement about a Gaussian process, or about the performance of an experiment
  campaign, is proved.
- Result 7 concerns the finite-space Kiefer–Wolfowitz theorem as stated; the continuous-design theory
  (Kiefer–Wolfowitz for compact design spaces) is not formalized. Uniqueness of the D-optimal information
  matrix is not claimed.
- The greedy result 9 requires the greedy step to attain the maximal marginal gain over `U`; approximate
  greedy and lazy greedy are not treated.
