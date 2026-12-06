# Walsh–Hadamard Epistasis: Additive Approximation, Wild-Type Extrapolation Error, Dirichlet Energy, and Peaks versus Sign Epistasis

**Status:** proof-draft (Lean-checked; independent mathematical review pending).

## Setting

`Q_L = {0,1}^L` (Lean: `Fin L → Bool`), `f : Q_L → ℝ`, characters `χ_S(x) = Π_{i∈S}(−1)^{x_i}`,
`f̂(S) = 2^{−L} Σ_x f(x)χ_S(x)`, `‖f‖² = 2^{−L}Σ f²`. `V_epi = Σ_{|S|≥2} f̂(S)²`,
`V_add = Σ_i f̂({i})²`, `V = Σ_{S≠∅} f̂(S)²`. `Δ_i f(x) = f(x⊕e_i) − f(x)`,
`I_i(f) = (4·2^L)^{−1} Σ_x Δ_i f(x)²`, `E(f) = Σ_i I_i(f)`.
`g_WT(x) = f(0) + Σ_{i: x_i=1}(f(e_i) − f(0))` (wild-type single-mutant additive extrapolation).
Locus `i` has *strict sign epistasis* if `Δ_i f` takes a strictly positive and a strictly negative
value (on backgrounds with `x_i = 0`); it is *sign-epistasis-free* if `Δ_i f` has a constant weak
sign. A *strict local maximum* is a genotype strictly above all `L` neighbours. *Reciprocal sign
epistasis* (RSE) at `i ≠ j` and background `z`: `Δ_if(z)·Δ_if(z⊕e_j) < 0` and
`Δ_jf(z)·Δ_jf(z⊕e_i) < 0`. `f` has *no neutral edges* if `f(x⊕e_i) ≠ f(x)` for all `x, i`.

## Results

1. **(Parseval; additive approximation)** `‖f‖² = Σ_S f̂(S)²`; for every additive
   `g = c_0 + Σ c_i χ_{i}`: `‖f−g‖² = V_epi + (f̂(∅)−c_0)² + Σ_i(f̂({i})−c_i)²`, so `‖f−g‖² ≥ V_epi`
   with equality iff `c_0 = f̂(∅)` and `c_i = f̂({i})`.
   `Formal.Biophysics.Epistasis.walsh_parseval_additive_floor`.
2. **(wild-type extrapolation error)**
   `‖f − g_WT‖² = V_epi + (Σ_{|S|≥2}(|S|−1)f̂(S))² + Σ_i(Σ_{|S|≥2, i∈S} f̂(S))²`; for `f = χ_T`,
   `|T| = k ≥ 2`: `‖f − g_WT‖² = k² − k + 2` while `V_epi = 1`.
   `Formal.Biophysics.Epistasis.wt_vs_bg_epistasis_penalty`.
3. **(total influence identity; sandwich; attainment)** `E(f) = Σ_S |S| f̂(S)²`,
   `E − V = Σ_{|S|≥2}(|S|−1)f̂(S)²`, and for `L ≥ 1`: `V_epi ≤ E − V ≤ (L−1)V_epi`.
   `Formal.Biophysics.Epistasis.spectral_dirichlet_epi_gap`. For `f = χ_T`, `2 ≤ |T|`:
   `V_epi = 1` and `E − V = |T| − 1`, so the lower inequality is an equality for `|T| = 2` and the
   upper one for `T = [L]`. `Formal.Biophysics.Epistasis.sandwich_extremal`.
4. **(sign-epistasis-free ceilings)** If locus `i` is sign-epistasis-free and `|Δ_if| ≤ M_i`
   on `{x_i=0}` then `I_i ≤ (M_i/2)|f̂({i})|`. If all loci are sign-epistasis-free and `|Δ_if| ≤ M`
   then `E ≤ (M/2)Σ_i|f̂({i})| ≤ (M√L/2)√V_add`. Hence `I_i > (M_i/2)|f̂({i})|` certifies
   sign epistasis at `i`. `Formal.Biophysics.Epistasis.dirichlet_sign_epistasis_cert`.
   (Tightness is not claimed.)
5. **(two peaks force single-locus sign epistasis; `Q_2`)** If `x, y` are strict local maxima then
   every locus `i` with `x_i ≠ y_i` has strict sign epistasis; so a sign-epistasis-free landscape has
   at most one strict local maximum, and two distinct maxima force at least `d_H(x,y)`
   sign-epistatic loci. On `Q_2`, two distinct strict local maxima exist iff an antipodal pair of
   strict local maxima exists. `Formal.Biophysics.Epistasis.multipeak_sign_epistasis`.
   **This is weaker than the Poelwijk et al. theorem (Result 6) and is not a strengthening of it.**
6. **(Poelwijk–Tănase-Nicola–Kiviet–Tans 2011, hypercube version)** If `f` has no neutral edges and
   `x ≠ y` are strict local maxima, then some square has reciprocal sign epistasis.
   `Formal.Biophysics.Epistasis.two_peaks_force_reciprocal_sign_epistasis`
   (proved from the face version `two_peaks_in_face_force_rse`.) The hypothesis "no neutral edges" is needed:
   `f = 10` on `0^3, 1^3` and `1` elsewhere has two strict maxima, neutral edges, and no
   reciprocal sign epistasis. `Formal.Biophysics.Epistasis.neutral_edges_counterexample` (Lean,
   by finite decision on `Fin 3 → Bool`; also re-checked in Python).

## Proofs

1. Orthonormality `2^{−L}Σ_xχ_Sχ_T = [S=T]` (since `χ_Sχ_T = χ_{S△T}` and `Σ_xχ_U = 0` for `U≠∅`),
   Fourier inversion, Parseval; the additive model has coefficients `c_0` at `∅`, `c_i` at `{i}`,
   zero elsewhere, so the error decomposes coefficientwise.
2. `g_WT` is a combination of the characters `∅` and `{i}` with coefficients determined by values
   `f(0)` and `f(e_i)`, which in the spectrum are `Σ_S f̂(S)` and `Σ_{S∋i}`-signed sums; subtract the
   best additive fit (Result 1) and collect the offsets. For `χ_T`, `f(0) = 1`, `f(e_i) = −1` for
   `i∈T`, giving `k² − k + 2`.
3. `Δ_iχ_S = −2χ_S` if `i ∈ S` and `0` otherwise, so `I_i = Σ_{S∋i} f̂(S)²`, and summing over `i`
   gives `Σ|S|f̂²`. Then `E − V = Σ_{|S|≥1}(|S|−1)f̂²` (this is the known total-influence identity,
   O'Donnell, *Analysis of Boolean Functions*, Ch. 2). The sandwich follows from `1 ≤ |S|−1 ≤ L−1`
   for `2 ≤ |S| ≤ L`. Attainment: `χ_T` has a single non-zero coefficient.
4. If `Δ_if` has constant sign on `{x_i=0}`: `Σ_{x_i=0}Δ_i f² ≤ M_iΣ_{x_i=0}|Δ_if| =
   M_i|Σ_{x_i=0}Δ_if|`, and `f̂({i}) = −2^{−L}Σ_{x_i=0}Δ_if`; with `I_i = (2·2^L)^{−1}Σ_{x_i=0}Δ_i f²`
   this gives `I_i ≤ (M_i/2)|f̂({i})|`. Sum over `i` and Cauchy–Schwarz for `ΣL`.
5. If `x_i ≠ y_i`, say `x_i=0`: `Δ_if(x) < 0` (peak `x`) and, at the background `flip y i` with
   `i`-th bit `0`, `Δ_if(flip y i) = f(y) − f(flip y i) > 0`; the other case is symmetric. Two maxima
   differing at `i` thus give both signs. On `Q_2` two adjacent maxima are impossible
   (`f(x)>f(y)>f(x)`), so they are antipodal.
6. Strong induction on the dimension of a face `F = {z : z_k = b_k, k ∉ D}` containing two distinct
   maxima `x, y` of `f|_F` (strict for flips in `D`). (a) If `x_k = y_k` for some `k ∈ D`, restrict to
   the face `D∖{k}`. (b) Otherwise `y` is `x` flipped on all of `D`. `|D| = 1`: adjacent maxima,
   contradiction. `|D| = 2`, `D = {i,j}`: `Δ_if(x) < 0`, `Δ_if(x⊕e_j) = f(y) − f(x⊕e_j) > 0`, same for
   `j`: RSE at `(i,j,x)`. `|D| ≥ 3`: let `w` maximize `f` on `F∖{x,y}`. If `w` is a maximum of `F` it
   agrees with `x` at some locus (else `w = y`), giving case (a). Otherwise `w` has a strictly better
   neighbour (no neutral edges), which must be `x` or `y`; say `w = x⊕e_i`. In the face
   `D∖{i}` through `w`, both `w` and `y` are maxima (the neighbours of `w` there lie in `F∖{x,y}`
   because `|D| ≥ 3`, so are below `w`), and `w ≠ y`; induction gives RSE.

## Novelty and prior work

* 1, 3 (identity): standard Fourier analysis on the cube (Weinberger 1991; O'Donnell). Known.
* 2: a closed-form identity from Result 1. Reference-based (wild-type) versus background-averaged
  epistasis is discussed by Poelwijk–Krishna–Ranganathan 2016 and Park–Metzger–Thornton 2024; the
  explicit `k²−k+2` error formula was not found stated. Elementary, not a research-level claim.
* 3 (sandwich, attainment), 4: elementary consequences of Result 1; not found stated in this form.
* 5: elementary; weaker than Result 6.
* 6: **known** (Poelwijk et al. 2011, J. Theor. Biol. 272, 141–144; extensions: Crona–Greene–Barlow
  2013; Saona–Kondrashov–Khudiakova 2022 on the number of peaks versus the number of RSE squares;
  the necessity of "no neutral edges" is proved here by an explicit example). The Lean proof above is an independent formalization.
* Search record (2026-12-06; web search): queries on "reciprocal sign epistasis necessary condition
  multi-peaked", "Walsh-Hadamard epistasis wild-type extrapolation closed form background-averaged".
  Further queries: "Fourier/Walsh transform fitness landscape wild-type reference extrapolation
  error" (found Faure et al./Park et al. 2024 on background-averaged versus reference-based
  epistasis, no closed-form WT error identity); GitHub/Lean search for "reciprocal sign epistasis"
  and Lean formalizations in biology: none found. arXiv API query (all:"reciprocal sign epistasis",
  top 5): only unrelated or later papers on sign epistasis and local optima, none containing
  Results 2-4. Google Scholar itself was not queried.
  No source with Results 2, 3 (attainment) or 4 in this form was found; the search may be
  incomplete. Classification: **mixed** (6 and 3's identity known; 2, 4 and the attainment
  elementary and not located).

## Verification

* Lean: `formal/Formal/Biophysics/Epistasis.lean` (Results 1–5) and
  `formal/Formal/Biophysics/EpistasisPoelwijk.lean` (Results 3 attainment and 6).
* Python (`solved/epistasis.py`, `tests/test_epistasis.py`), all in exact rational arithmetic:
  Walsh transform, Parseval, WT error identity, `k²−k+2`; extremal pure interactions for the
  sandwich; certificates on monotone and purely epistatic landscapes; exhaustive enumeration of
  all orderings of `Q_2` and `Q_3` (24 and 40320 landscapes) checking that two strict maxima imply a
  reciprocal square; randomized `Q_4` landscapes with non-adjacent ties; the tie counterexample; the
  `Q_2` characterization by brute force; additive and `L = 1` edge cases; input validation.

## Scope and limitations

* Boolean (biallelic) hypercube only. Result 6 needs no neutral edges; with neutral edges it fails
  (counterexample above).
* The converse of Result 6 is false (RSE does not imply two peaks) and is not claimed.
* No claim about empirical fitness landscapes or any biological application.
