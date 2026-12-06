# Welch coherence bound, Gershgorin lower frame bound, and regular-simplex attainment in R^d

## Setting

All vectors lie in `R^d` (Lean: `Fin d -> R`) with the Euclidean inner product `<x, y> = sum_k x_k y_k`. A vector is *unit* if `<v, v> = 1`. `d >= 1`; `n` and `k` are numbers of vectors. No modelling assumption is made; the "superposition" reading (features as unit vectors, readout by inner product) is motivation only.

## Results

1. **Welch bound** (Welch 1974; see also Strohmer and Heath 2003, Thm 2.3). For unit `v_1..v_n` in `R^d`, `n >= 2`: (a) `sum_{i,j} <v_i,v_j>^2 >= n^2/d`; (b) `sum_{i != j} <v_i,v_j>^2 >= n(n-d)/d`; (c) if `<v_i,v_j>^2 <= mu2` for all `i != j`, then `(n-d)/(d(n-1)) <= mu2`. Lean: `Formal.Geometry.WelchSuperpos.welch_coherence_lb`.
2. **Gershgorin lower frame bound** (Gershgorin discs, Horn and Johnson, *Matrix Analysis*, Thm 6.1.1; used for sparse recovery by Donoho and Elad 2003). For unit `v_1..v_k` with `|<v_i,v_j>| <= mu` (`i != j`, `mu >= 0`), every `x in R^k` has `(1-(k-1)mu) sum x_i^2 <= ||sum x_i v_i||^2`. Lean: `Formal.Geometry.WelchSuperpos.gershgorin_frame_lower_bound`.
3. **Readout interference** (triangle inequality). Under the hypotheses of 2, for each `i0`, `|sum_j <v_j, v_{i0}> - 1| <= (k-1) mu`. Lean: `Formal.Geometry.WelchSuperpos.superpos_readout_err`.
4. **Regular simplex.** (a) For `d >= 1` there exist `d+1` unit vectors in `R^d` with all pairwise inner products `-1/d` (existence, by an explicit construction below). (b) The vectors can be chosen so that, with `n = d+1`, every off-diagonal squared inner product equals `(n-d)/(d(n-1)) = 1/d^2` and the off-diagonal Gram energy equals `n(n-d)/d`; hence the bounds of Result 1(b),(c) are attained with equality for `n = d+1`. Lean: `Formal.Geometry.WelchSuperpos.regular_simplex_exists`, `Formal.Geometry.WelchSuperpos.regular_simplex_attains_welch`. (Equality in Welch's bound holds exactly for equiangular tight frames, Strohmer and Heath 2003; that characterization is not formalized.)
5. **Capacity ceiling.** For `d >= 1`, `n >= 2` unit vectors with `<v_i,v_j>^2 <= mu^2` (`i != j`) and `d mu^2 < 1`: `n <= d(1-mu^2)/(1-d mu^2)`. Lean: `Formal.Geometry.WelchSuperpos.sae_coherence_cap` (derived from `welch_coherence_lb`; Welch's bound is not an assumption).

## Proofs

**1.** Let `F = sum_i v_i v_i^T`. Then `sum_{i,j} <v_i,v_j>^2 = ||F||_F^2 >= sum_a F_aa^2 >= (sum_a F_aa)^2/d = n^2/d` (Cauchy-Schwarz; `tr F = n`). The diagonal terms `i = j` contribute `n`, giving (b). If every off-diagonal term is `<= mu2` the off-diagonal sum is `<= n(n-1) mu2`; combine with (b) and divide by `n(n-1) d`.

**2.** `||sum x_i v_i||^2 = sum x_i^2 + sum_{i != j} x_i x_j <v_i,v_j> >= sum x_i^2 - mu sum_{i != j} |x_i||x_j|`, and `|x_i||x_j| <= (x_i^2 + x_j^2)/2` gives `sum_{i != j} |x_i||x_j| <= (k-1) sum x_i^2`.

**3.** The `j = i0` term is `1`; the other `k-1` terms have absolute value `<= mu`.

**4.** Let `1 = (1,..,1) in R^{d+1}`, `u_i = e_i - 1/(d+1)` and `c = sqrt((d+1)/d)`. Then `<1, u_i> = 0`, so `c u_i` lies in the hyperplane `W = 1^perp`, which has dimension `d`. `<e_i - 1/(d+1), e_j - 1/(d+1)> = delta_ij - 1/(d+1)`, so `<c u_i, c u_j> = (d+1)/d (delta_ij - 1/(d+1))` equals `1` for `i = j` and `-1/d` for `i != j`. An orthonormal basis of `W` gives a linear isometry `W -> R^d`; the coordinates of the images are the required vectors. For (b): `(-1/d)^2 = 1/d^2` and `(n-d)/(d(n-1)) = 1/(d*d)` for `n = d+1`; each of the `d+1` rows has `d` off-diagonal entries, total `(d+1) d / d^2 = n(n-d)/d`.

**5.** Result 1(c) gives `(n-d) <= mu^2 d (n-1)`, i.e. `n (1 - d mu^2) <= d (1 - mu^2)`; divide by `1 - d mu^2 > 0`.

## Novelty and prior work

Known; no novelty is claimed. Results 1 and 4: Welch 1974; Strohmer and Heath 2003 (simplex and equiangular tight frames). Results 2, 3: Gershgorin discs applied to the Gram matrix as in Donoho and Elad 2003. Result 5 is an algebraic consequence of Welch. This is a Lean formalization and re-derivation; the explicit isometric simplex construction is routine.

## Verification

Lean module `formal/Formal/Geometry/WelchSuperpos.lean`. Python (`solved/welch_superpos.py`, `tests/test_welch_superpos.py`) checks, with exact `Fraction` arithmetic on seeded random rational unit vectors, that Welch's inequalities hold; that the regular-simplex Gram matrix attains the bound for `d = 1..8`; independently, with sympy, an explicit simplex in `R^d` built by Gram-Schmidt on the sum-zero hyperplane (`d = 2,3,4`); the Gershgorin bound on random instances, its equality for a two-vector example, and a vacuous case; and input validation.

## Scope and limitations

Real vectors only. The characterization of equality in Welch's bound (equiangular tight frames) and the existence of such frames for other `(d, n)` are not claimed. Nothing about neural-network feature superposition is claimed.
