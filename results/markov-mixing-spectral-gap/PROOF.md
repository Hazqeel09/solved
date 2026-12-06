# Finite reversible Markov chains: L²(π) contraction, total-variation mixing bound and Cheeger inequality

## Setting

A **finite reversible chain** consists of

* a row-stochastic matrix `P = (P_ij)` on the states `{0, …, n−1}` (`P_ij ≥ 0`, `Σ_j P_ij = 1`),
* a probability vector `π` with every `π_i > 0`, and
* detailed balance `π_i P_ij = π_j P_ji` for all `i, j`.

(Detailed balance implies `Σ_i π_i P_ij = π_j`, so `π` is stationary.)  Notation:

* `⟨f, g⟩ = Σ_i π_i f_i g_i`, `‖f‖² = ⟨f, f⟩`, `π f = Σ_i π_i f_i`, `Var f = ‖f − π f‖²`.
* `(P f)_i = Σ_j P_ij f_j`; `P^t(x, y)` is the `t`-step transition probability.
* Dirichlet form `ℰ(f) = ½ Σ_{i,j} π_i P_ij (f_i − f_j)²`.
* **Variational gap** `γ = inf { ℰ(f)/‖f‖² : π f = 0, ‖f‖ > 0 }` (value `0` if the set is empty, i.e. `n = 1`).
* **Variational spectral bound.** A real `c ≥ 0` satisfies `(H_c)` if `|⟨g, P g⟩| ≤ c ‖g‖²` for every `g` with `π g = 0`.
  `(H_c)` says that the spectral radius of the self-adjoint operator `P` on the mean-zero subspace is at most `c`; it is *defined* by this inequality, and its identification with `max{|λ| : λ ≠ 1 an eigenvalue}` (Courant–Fischer) is not used and not formalized.
* `P` is **lazy** if `P_ii ≥ ½` for all `i`.
* Edge measure `Q(i,j) = π_i P_ij`; for a set `S`, `Q(S, Sᶜ) = Σ_{i∈S, j∉S} Q(i,j)`; **bottleneck ratio** `Φ* = inf { Q(S,Sᶜ)/π(S) : 0 < π(S) ≤ ½ }`.

No modelling assumptions are made beyond these definitions.

## Results

All statements are for a fixed finite reversible chain.

1. **L²(π) contraction** (Levin–Peres–Wilmer, *Markov Chains and Mixing Times*, 2nd ed., Ch. 12; for (b) see (12.8) / Exercise 12.4.)
   If `c ≥ 0` satisfies `(H_c)`, then
   (a) `‖P g‖² ≤ c² ‖g‖²` for every `g` with `π g = 0` (`l2_step_contraction`); and
   (b) `Var(P^t f) ≤ (c²)^t Var f` for every `f` and `t ∈ ℕ`, i.e. `‖P^t f − π f‖ ≤ c^t ‖f − π f‖` (`l2_contraction_pow`).
2. **Total variation via Cauchy–Schwarz.**
   (a) For `π > 0` summing to 1 and any `μ`: `(Σ_i |μ_i − π_i|)² ≤ Σ_i π_i (μ_i/π_i − 1)²`, i.e. `(2 TV)² ≤ χ²(μ‖π)` (`tv_l2_cauchy_schwarz`).
   (b) If `c ≥ 0` satisfies `(H_c)`, then for every start `x` and every `t`: `(Σ_y |P^t(x,y) − π_y|)² ≤ (c²)^t (1/π_x − 1)` (`tv_bound_pow`). (Levin–Peres–Wilmer, 2nd ed., Lemma 12.18(i) and the proof of Thm 12.4.)
3. **Mixing-time ceiling.**
   (a) For `γ, p, ε > 0`: `exp(−tγ)/(2√p) ≤ ε ⇔ ln(1/(2ε√p))/γ ≤ t` (`mixing_time_ceiling`; real-variable algebra).
   (b) If `0 < γ ≤ 1`, `(H_{1−γ})` holds, `0 < p ≤ π_x` for all `x`, `ε > 0` and `t ≥ ln(1/(2ε√p))/γ`, then `TV(P^t(x,·), π) = ½ Σ_y |P^t(x,y) − π_y| ≤ ε` for every `x` (`tv_mixing_time`).
4. **Lazy chains: spectral bound from the variational gap.**
   (a) `ℰ(f) = ‖f‖² − ⟨f, P f⟩` for every `f` (`dirichlet_eq`).
   (b) If `P` is lazy then `⟨g, P g⟩ ≥ 0` for every `g` (`lazy_ip_nonneg`).
   (c) `γ ‖f‖² ≤ ℰ(f)` whenever `π f = 0` (`gapVar_le_dirichlet`), and `γ ≥ 0` (`gapVar_nonneg`).
   (d) If `P` is lazy and `γ'` satisfies `γ' ‖g‖² ≤ ℰ(g)` for all mean-zero `g`, then `(H_{1−γ'})` holds: `|⟨g,Pg⟩| ≤ (1−γ')‖g‖²` (`lazy_spectral_bound`).
   (e) If `P` is lazy, `0 < γ ≤ 1` (`γ` the variational gap), `0 < p ≤ π_x`, `ε > 0` and `t ≥ ln(1/(2ε√p))/γ`, then `TV(P^t(x,·), π) ≤ ε` (`lazy_tv_mixing_time`).
5. **Two-state chain.** For `0 < p ≤ ½` let `P = [[1−p, p],[p, 1−p]]`, `π = (½, ½)` (`twoState`).
   (a) `P (1,1) = (1,1)` and `P (1,−1) = (1−2p)(1,−1)` (`two_state_eigen`); (informal remark, not proved in Lean: as `tr P = 2 − 2p`, the spectrum is `{1, 1−2p}`).
   (b) The variational gap equals `2p` exactly (`two_state_gap`).
6. **Cheeger inequality for chains** (Levin–Peres–Wilmer Thm 13.10; Lawler–Sokal 1988; Sinclair–Jerrum 1989; the weighted-graph form is Alon–Milman 1985 / Chung 1997 Thm 2.2).
   Let `n ≥ 2`.
   (a) The variational gap `γ` equals `lambda2` of the weighted graph `w_ij = π_i P_ij` (`gapVar_eq_lambda2`).
   (b) `γ/2 ≤ Φ*`, `Φ*²/2 ≤ γ` and `Φ* ≤ √(2γ)` (`chain_cheeger`).
   (c) If `Φ* > 0` and `γ > 0` then `1/(2Φ*) ≤ 1/γ ≤ 2/Φ*²` (`chain_relaxation_sandwich`).

## Proofs

**1(a).** Let `B(g,h) = ⟨g, P h⟩`.  Detailed balance gives `⟨P f, g⟩ = ⟨f, P g⟩` (swap the summation indices and use `π_j P_ji = π_i P_ij`), so `B` is symmetric.  `P` preserves means: `π(P f) = Σ_j (Σ_i π_i P_ij) f_j = π f`, since `Σ_i π_i P_ij = π_j`.  Fix `g` with `π g = 0`; put `a = ‖P g‖²`, `b = ‖g‖²`, and for real `s` let `h = s P g` (mean zero) and `u = g + h`, `v = g − h` (mean zero).  Then `B(u,u) − B(v,v) = 4 B(g,h) = 4 s ⟨g, P P g⟩ = 4 s ⟨P g, P g⟩ = 4 s a`, and `‖u‖² + ‖v‖² = 2b + 2 s² a`.  By `(H_c)` applied to `u` and `v`, `B(u,u) ≤ c‖u‖²` and `−B(v,v) ≤ c‖v‖²`, so `4 s a ≤ c (2b + 2 s² a)`, i.e. `2 s a ≤ c (b + s² a)` for all real `s`.  If `c = 0`, take `s = 1`: `a ≤ 0`, so `a = 0 ≤ c² b`.  If `c > 0`, take `s = 1/c`: `2a/c ≤ c b + a/c`, so `a ≤ c² b`.

**1(b).** `P` maps constants to constants (`Σ_j P_ij = 1`), so `P f − π f = P(f − π f)`, and `π(P^k f) = π f`.  Applying 1(a) to `g = P^k f − π f` gives `Var(P^{k+1} f) ≤ c² Var(P^k f)`; induct on `t`.

**2(a).** Write `|μ_i − π_i| = √π_i · (√π_i |μ_i/π_i − 1|)` and apply the Cauchy–Schwarz inequality `(Σ x_i y_i)² ≤ (Σ x_i²)(Σ y_i²)` with `x_i = √π_i`, `Σ x_i² = 1`.

**2(b).** By induction on `t` from detailed balance, `π_x P^t(x,y) = π_y P^t(y,x)`.  Let `f = 𝟙_x/π_x`.  Then `π f = 1`, `Var f = π_x(1/π_x − 1)² + (1 − π_x) = 1/π_x − 1`, and `(P^t f)(y) = P^t(y,x)/π_x = P^t(x,y)/π_y`.  By 2(a) with `μ = P^t(x,·)`, `(Σ_y |P^t(x,y) − π_y|)² ≤ Σ_y π_y ((P^t f)(y) − 1)² = Var(P^t f)`, because `π(P^t f) = 1`.  Apply 1(b).

**3(a).** Take logarithms (`exp` is increasing and `exp(log y) = y` for `y > 0`), and rearrange `exp(−tγ) ≤ 2ε√p`.

**3(b).** `1 − γ ≤ e^{−γ}` gives `(1−γ)^t ≤ e^{−tγ}`; `1/π_x − 1 ≤ 1/p`.  By 2(b), `(Σ_y|·|)² p ≤ e^{−2tγ}`, hence `Σ_y|·| ≤ e^{−tγ}/√p`, and `½Σ_y|·| ≤ e^{−tγ}/(2√p) ≤ ε` by 3(a).

**4(a).** Expand `(f_i − f_j)² = f_i² − 2 f_i f_j + f_j²` and use `Σ_j π_i P_ij = π_i`, `Σ_i π_i P_ij = π_j`.

**4(b).** `Q = 2P − I` is again a reversible chain with the same `π` (its entries are `2P_ij ≥ 0` off the diagonal and `2P_ii − 1 ≥ 0` by laziness; rows sum to 1).  For any reversible chain, `0 ≤ Σ_{i,j} π_i P_ij (g_i + g_j)² = 2‖g‖² + 2⟨g, P g⟩`, so `⟨g, P g⟩ ≥ −‖g‖²`.  For `Q` this reads `2⟨g,Pg⟩ − ‖g‖² ≥ −‖g‖²`.

**4(c).** If `‖f‖ = 0` the claim is `0 ≤ ℰ(f)`.  Otherwise `f` is admissible, so `γ ≤ ℰ(f)/‖f‖²` (infimum bound); `γ ≥ 0` since all quotients are `≥ 0`.

**4(d).** By 4(a), `⟨g,Pg⟩ = ‖g‖² − ℰ(g) ≤ (1−γ')‖g‖²`, and `⟨g,Pg⟩ ≥ 0` by 4(b).

**4(e).** 4(c) and 4(d) give `(H_{1−γ})`; apply 3(b).

**5.** Direct computation of the matrix products.  For (b): a mean-zero `f` is `(a, −a)`; then `‖f‖² = a²` and `ℰ(f) = ½·2·(½ p)(2a)² = 2p a²`, so every quotient equals `2p` (with `a ≠ 0`), the set of quotients is `{2p}` (attained by `(1,−1)`), and its infimum is `2p`.

**6(a).** With `w_ij = π_i P_ij` (symmetric, nonnegative) the degree is `Σ_j w_ij = π_i`, the weighted Dirichlet energy is `ℰ`, the degree-weighted norm is `‖·‖²`, and the orthogonality constraint `Σ d_i x_i = 0` is `π x = 0`; the two infima are over the same set of quotients.

**6(b).** `vol(S) = π(S)`, `cut(S) = Q(S,Sᶜ)`, so the weighted-graph conductance is `Φ*`.  A set with `0 < π(S) ≤ ½` exists for `n ≥ 2` (of two distinct states `a, b`, `π_a + π_b ≤ 1`, so one has `π ≤ ½`).  The Cheeger inequality `λ₂/2 ≤ h ≤ √(2λ₂)` for symmetric nonnegative weighted graphs (module `Formal.Geometry.SpectralCheeger`; Alon–Milman 1985, Dodziuk 1984, Chung 1997 Thm 2.2) gives the claim; `Φ*²/2 ≤ γ` follows by squaring.

**6(c).** Invert the two inequalities of 6(b) (`γ/2 ≤ Φ*` gives `1/(2Φ*) ≤ 1/γ`; `Φ*²/2 ≤ γ` gives `1/γ ≤ 2/Φ*²`).

## Novelty and prior work

Known.  Every result is a textbook statement (items 1–4: Levin–Peres–Wilmer Ch. 12; item 5: elementary; item 6: Levin–Peres–Wilmer Thm 13.10, after Lawler–Sokal 1988, Sinclair–Jerrum 1989 and Sinclair 1992).  The contribution is a machine-checked formalization in an explicit finite setting; no new mathematics is claimed.  Prior formalization search (2026-12-06): Mathlib has no finite Markov-chain mixing theory (`grep -i` for `spectral gap`, `mixing time`, `reversible` over `Mathlib` finds only `Quiver/Symmetric.lean` and `Probability/Kernel/Invariance.lean`, neither a mixing result); the repository module `Formal.Geometry.SpectralCheeger` supplies the weighted-graph Cheeger inequality used in item 6.  The search of arXiv / GitHub for Lean or Isabelle/Coq formalizations of the spectral mixing bound was not exhaustive and may be incomplete.

## Verification

Lean modules `formal/Formal/Stats/MarkovMixing.lean` (items 1–5) and `formal/Formal/Stats/MarkovCheeger.lean` (item 6, importing `Formal.Geometry.SpectralCheeger`).  `tests/test_markov_mixing.py` checks, with exact `Fraction` arithmetic on actual chains (two-state, 3-cycle, 4-cycle, a birth–death chain, whose spectra are rational and confirmed by `sympy`): preservation of means, the one-step and `t`-step variance contraction, `(2TV)² ≤ (c²)^t(1/π_x − 1)` for all starts and `t ≤ 8` (with equality for the symmetric two-state chain), the Dirichlet identity and self-adjointness on random reversible chains, the variational gap `1 − λ₂` against the exact spectrum, and brute-force `Φ*` over all subsets with `γ/2 ≤ Φ* ≤ √(2γ)`.  Random chains with irrational spectra use `mpmath` eigenvalues and are labelled non-certificate.

## Scope and limitations

* Finite state space, discrete time, `n ≥ 2` for the Cheeger part.
* `(H_c)` and `γ` are variational; the equality with eigenvalues, the fact that `γ > 0` iff `P` is irreducible, and aperiodicity/convergence of `P^t(x,·)` are not formalized.  Statement 6(c) assumes `Φ* > 0` and `γ > 0`.
* No claim of sharpness is made for the TV bound; the two-state chain attains it numerically (see tests) but this is not proved in Lean.
* Non-lazy chains: items 1–2 hold with any valid `c` (including the absolute spectral radius); only item 4 uses laziness.
