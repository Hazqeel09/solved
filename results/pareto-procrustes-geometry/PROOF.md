# Pareto scalarization, 2D hypervolume, and superposition-RMSD / dRMSD geometry

## Setting

- Multi-objective part: objectives are minimized. `f : X → Fin m → ℝ`; `x*` is *weakly Pareto*
  if no `x` has `f x i < f x* i` for all `i`; *strictly Pareto* if no `x` has `f x i ≤ f x* i` for
  all `i` with some strict inequality. Weighted Chebychev objective
  `T_w(x) = max_i w_i (f_i(x) − z_i)` with a utopia point `z < f(x)` componentwise; augmented
  objective `T_{w,ε}(x) = T_w(x) + ε Σ_i w_i (f_i(x) − z_i)`.
- Hypervolume: a front `(a_i, b_i)_{i<k}` with `a` strictly increasing, `b` strictly decreasing,
  inside the box `(r₁, r₂)`; `HV = Σ_i (nextX_i − a_i)(r₂ − b_i)` with `nextX_i = a_{i+1}`
  (`= r₁` for the last strip).
- Alignment part: `E` a real inner-product space, `X, Y : Fin N → E`, weights `w_i ≥ 0` with
  `Σ w_i = 1`, `centroid = Σ w_i X_i`, `RMSD_w(X,Y)² = Σ w_i ‖X_i − Y_i‖²`,
  `dRMSD_w(X,Y)² = Σ_{i,j} w_i w_j (‖X_i − X_j‖ − ‖Y_i − Y_j‖)²`, and for a subgroup `G` of linear
  isometries `d_G(X,Y) = inf_{R∈G} RMSD_w(X, R Y)` (no translation part: translations are removed
  by centring, Result 4). Off-diagonal uniform
  `dRMSD_off² = (1/(N(N−1))) Σ_{i,j} (‖X_i − X_j‖ − ‖Y_i − Y_j‖)²`.

## Results

1. (Linear-scalarization blindness on a three-point front; the phenomenon is classical, e.g.
   Boyd-Vandenberghe 2004 §4.7; this explicit front and threshold `t = 1/2` are elementary.)
   Front `F_t = {(0,1), (t,t), (1,0)}`; linear scalarization `w₁ f₁ + w₂ f₂` with `w > 0`.
   (a) `w₁ t + w₂ t − min(w₂, w₁) = (2t−1) min(w₁, w₂) + t |w₁ − w₂|` for all real `t, w₁, w₂`.
   (b) If `0 < t < 1`, `(t,t)` is strictly Pareto-optimal in `F_t`.
   (c) If `t > 1/2` and `w₁, w₂ > 0`, some other point of `F_t` has strictly smaller
   scalarization than `(t,t)`; with the margin in (a) at least `(2t−1) min(w₁, w₂)`.
   (d) If `t ≤ 1/2`, `(t,t)` minimizes the scalarization with weights `(1,1)` over `F_t`.
   `Formal.Geometry.ParetoRMSD.linear_scalarization_blindness`.
   (Earlier statement (2) of this theorem was vacuous for `t < 1`; it is replaced by (b), a
   statement about the front, and (c) is now the existence of a better point.)
2. (Chebychev scalarization; Bowman 1976; Steuer and Choo 1983.) Assume `z_i < f_i(x)` for all
   `x, i`, and `m ≥ 1`.
   (a) If `x*` is weakly Pareto, with `w_i = (f_i(x*) − z_i)⁻¹ > 0`: `T_w(x*) = 1` and
   `T_w(x) ≥ 1` for all `x`.
   (b) If `w > 0`, `ε > 0` and `x*` minimizes `T_{w,ε}` over `X`, then `x*` is strictly Pareto.
   (c) If `x*` has inverse-margin weights `w`, and `T_w(x) ≥ 1 + γ` (`γ > 0`) whenever
   `f(x) ≠ f(x*)`, then every `0 < ε ≤ γ/m` gives `T_{w,ε}(x*) < T_{w,ε}(x)` for all such `x`.
   (`ε ≤ γ/m` is a sufficient condition; no necessity is claimed.)
   `Formal.Geometry.ParetoRMSD.chebychev_pareto_completeness`.
3. (2D hypervolume arithmetic; Zitzler and Thiele 1999 for the indicator.) For a valid front
   `(a, b)` of `k ≥ 1` points in the box:
   (a) `0 < HV ≤ (r₁ − a₀)(r₂ − b_{k−1})`;
   (b) for the strip sum `hv2D` (the formal sum `Σ_i (nextX_i − a_i)(r₂ − b_i)` over the arrays,
   with no sortedness assumed for the updated arrays), replacing point `j` by `(a', b')`
   (`Function.update`) changes `hv2D` by
   `(a_j − a')(prevB − b_j) + (nextX_j − a')(b_j − b')`, where `prevB = b_{j−1}` (`= r₂` if
   `j = 0`); the sorted-front hypotheses are on the original front only. This is `> 0` when
   `a' ≤ a_j`, `b' ≤ b_j` with one strict. **Caveat:** `hv2D` of the updated arrays equals the
   true hypervolume (area of the union of dominated rectangles) only when the updated front is
   still sorted, i.e. `a_{j−1} < a'` (if `j > 0`) and `b_{j+1} < b'` (if `j + 1 < k`); without
   these the formula is the strip-sum change, not the hypervolume change. Counterexample:
   front `(0,1), (1/2,1/2)`, reference `(1,2)`, replace point 1 by `(−1, 1/2)`: the formula gives
   `3/4` but the true area goes from `5/4` to `3`, a gain of `7/4` (tested in Python);
   (c) strip splitting: for `a_j < a* < nextX_j` and `b* < b_j`,
   `(a* − a_j)(r₂ − b_j) + (nextX_j − a*)(r₂ − b*) − (nextX_j − a_j)(r₂ − b_j) = (nextX_j − a*)(b_j − b*) > 0`.
   Part (c) is the arithmetic of strip `j`; it equals the true hypervolume gain of the front with
   `(a*, b*)` inserted when `b* > b_{j+1}` (new point keeps the front sorted), which is checked in
   the Python tests (against an independent union-of-rectangles area) but is not a Lean statement.
   `Formal.Geometry.ParetoRMSD.hypervolume_strict_monotonicity`.
4. (Centroid decomposition; Kabsch 1976; triangle inequality for superposition RMSD.)
   For every `t ∈ E`: `RMSD_w(X, Y+t)² = RMSD_w(X−X̄, Y−Ȳ)² + ‖t − (X̄ − Ȳ)‖²`. `RMSD_w` satisfies
   the triangle inequality. For any subgroup `G` of linear isometries, `d_G ≥ 0`, `d_G` is
   symmetric and satisfies `d_G(X,Z) ≤ d_G(X,Y) + d_G(Y,Z)`.
   (`d_G(X,Y) = 0` does not in general imply `X = Y` and is not claimed.)
   `Formal.Geometry.ParetoRMSD.centroid_and_rmsd_triangle`.
5. (dRMSD versus RMSD.) With the setting above:
   (a) `Σ_{i,j} w_i w_j ‖(X_i−Y_i) − (X_j−Y_j)‖² = 2 RMSD_w(X,Y)² − 2 ‖X̄ − Ȳ‖²` and
   `dRMSD_w(X,Y)² ≤` this quantity; hence `dRMSD_w(X,Y) ≤ √2 RMSD_w(X,Y)` and
   `dRMSD_w(X,Y) ≤ √2 d_G(X−X̄, Y−Ȳ)` for every subgroup `G`.
   (b) For `N ≥ 2` and uniform weights: `dRMSD_off(X,Y)² ≤ (2N/(N−1)) RMSD(X−X̄, Y−Ȳ)²`.
   (c) For every `k ≥ 1`, `N = 2k`, `X_i = 0` (`i < k`), `X_i = 2` (`i ≥ k`), `Y_i = 1` in `E = ℝ`:
   `RMSD² = 1`, `dRMSD² = 2 RMSD²` and `dRMSD_off² = (2N/(N−1)) RMSD²`. So the constants `√2`
   and `2N/(N−1)` cannot be lowered for even `N` (the witness has equal centroids, so its
   uncentred RMSD equals the centred RMSD of (a), (b), and Result 4 gives equality of the two) (for odd `N` this witness is strictly below the
   ceiling; sharpness for odd `N` is not claimed).
   (d) The regular tetrahedron `X = r{(1,1,1),(1,−1,−1),(−1,1,−1),(−1,−1,1)}`, `r > 0`, and `Y = −X`
   (its mirror image): all pairwise distances agree (`dRMSD = 0`); for every `R ∈ SO(3)`
   (`RᵀR = I`, `det R = 1`) and `t ∈ ℝ³`, `RMSD(X, R Y + t)² ≥ 4 r²`, with equality for
   `R = diag(1, −1, −1)`, `t = 0`. Hence the optimal proper-rotation superposition RMSD is `2r`
   while `dRMSD = 0`. The chirality here depends on the fixed vertex correspondence `i ↦ i`: the
   unlabelled regular tetrahedron is achiral (some proper rotation maps `X` onto the vertex set of
   `−X` as a set, with a different labelling); the statement is about labelled point sets.
   `Formal.Geometry.ParetoRMSD.drmsd_sqrt2_and_chiral_gap`.

## Proofs

**1.** (a) Case split `w₁ ≤ w₂`. (b) Another point weakly better than `(t,t)` in both coordinates
would need to be `≤ t` in both coordinates; `(0,1)` has second coordinate `1 > t` and `(1,0)` has first
coordinate `1 > t`, so no point other than `(t,t)` itself weakly dominates it. (c) The scalarizations
of `(0,1), (t,t), (1,0)` are `w₂, t(w₁+w₂), w₁`; by (a) and `t > 1/2`, `t(w₁+w₂) > min(w₁,w₂)`.
(d) For `w = (1,1)` the values are `1, 2t, 1` and `2t ≤ 1`.

**2.** (a) `T_w(x*) = max_i 1 = 1`. If some `x` had `T_w(x) < 1` then `w_i(f_i(x) − z_i) < 1`, i.e.
`f_i(x) < f_i(x*)` for every `i`, contradicting weak Pareto optimality. (b) If `x` weakly improves
every objective and strictly improves one, every term `w_i(f_i − z_i)` weakly decreases and one
strictly, so both the max (weakly) and the sum (strictly) decrease, and `T_{w,ε}(x) < T_{w,ε}(x*)`
as `ε > 0`: contradiction. (c) `T_{w,ε}(x*) = 1 + ε m ≤ 1 + γ`, while `T_{w,ε}(x) ≥ 1 + γ + ε Σ_i w_i(f_i(x) − z_i) > 1 + γ`.

**3.** `Σ_i (nextX_i − a_i) = r₁ − a₀` (telescoping); each width is positive, each `r₂ − b_i > 0`, and
`r₂ − b_i ≤ r₂ − b_{k−1}`. (b) Only strips `j−1`'s height and `j`'s width and height depend on
`(a', b')`; expand. (c) Expand the three products.

**4.** With `u_i = (X_i − X̄) − (Y_i − Ȳ)` one has `Σ w_i u_i = 0` and
`X_i − (Y_i + t) = u_i − (t − (X̄ − Ȳ))`; expanding the square, the cross term vanishes. The
triangle inequality for `RMSD_w` is Minkowski's inequality (Cauchy-Schwarz on `√w_i ‖·‖`). For
`d_G`: `RMSD_w(X, RY) = RMSD_w(R⁻¹X, Y)` is invariant under isometries, giving symmetry (using
`R ↦ R⁻¹` in the group); for the triangle inequality choose `R₁, R₂ ∈ G` with
`RMSD(X, R₁Y) ≤ d_G(X,Y) + ε` etc. and use `RMSD(X, R₁R₂ Z) ≤ RMSD(X, R₁Y) + RMSD(R₁Y, R₁R₂Z)`.

**5.** (a) Expanding, `Σ w_i w_j ‖u_i − u_j‖² = 2 Σ w_i ‖u_i‖² − 2‖Σ w_i u_i‖²` for `u_i = X_i − Y_i`.
The reverse triangle inequality gives `(‖X_i−X_j‖ − ‖Y_i−Y_j‖)² ≤ ‖(X_i−X_j) − (Y_i−Y_j)‖²`. Applying
this to the centred clouds `X_c, R Y_c` (dRMSD is invariant under translations and isometries; the
centroids of centred clouds are 0) gives `dRMSD² ≤ 2 RMSD(X_c, R Y_c)²` for every `R ∈ G`; take
the infimum. (b) `Σ_{i,j} (…)² = N² dRMSD_{unif}² ≤ 2 N² RMSD_c²`, divide by `N(N−1)`.
(c) Distances: `|X_i − X_j| = 2` exactly for the `2k²` ordered mixed pairs, `|Y_i − Y_j| = 0`;
so `dRMSD² = 8k²/(4k²) = 2`, `RMSD² = 1`, and `Σ = 8k²`, `8k²/(2k(2k−1)) = 2N/(N−1)`.
(d) `Σ_i x_i = 0`, `Σ_i x_i x_iᵀ = 4 r² I`, `Σ‖x_i‖² = 12 r²`. Hence
`RMSD(X, R(−X) + t)² = (1/4) Σ ‖x_i + R x_i − t‖² = (6 + 2 tr R) r² + ‖t‖²`. For `R ∈ SO(3)`,
`tr R = 1 + 2 cos θ ≥ −1`; the Lean proof derives this from `RᵀR = I`, `det R = 1`,
`adj R = Rᵀ` and the identity `(R₁₁+R₂₂)² + (R₁₂−R₂₁)² = (1+R₀₀)²`. `tr diag(1,−1,−1) = −1`.
Mirror pairs `X`, `−X`: `‖x_i − x_j‖ = ‖−x_i + x_j‖`.

## Novelty and prior work

Known: linear scalarization misses non-supported Pareto points (Boyd-Vandenberghe 2004, §4.7;
Ehrgott 2005, Ch. 3); Chebychev completeness (Bowman 1976, doi:10.1007/978-3-642-87563-2_5) and
the augmented Chebychev scalarization (Steuer and Choo 1983, doi:10.1007/BF02591870); the
hypervolume indicator (Zitzler and Thiele 1999, doi:10.1109/4235.797969; Fleischer 2003,
doi:10.1007/3-540-36970-8_37); Procrustes/Kabsch superposition (Kabsch 1976,
doi:10.1107/S0567739476001873; 1978, doi:10.1107/S0567739478001680; Schönemann 1966,
doi:10.1007/BF02289451; Gower 1975, doi:10.1007/BF02291478). Results 1 to 4 are
textbook-level and are formalizations. Result 5: recorded searches on 2026-12-06 (web search, standard mode): (i) "dRMSD distance matrix RMSD versus coordinate RMSD inequality bound proof"; (ii) "dRMSD ≤ sqrt(2) RMSD distance matrix RMSD upper bound coordinate RMSD superposition inequality proof arxiv"; hits included arXiv:1302.2322, arXiv:0803.0040, arXiv:physics/0601104 and a Penn State paper on the difference distance matrix (Chebyshev-norm superposition); no GitHub or Scholar-specific search beyond these. They gave general discussions of dRMSD versus RMSD but no statement of the inequality `dRMSD ≤ √2 RMSD`, the weighted
variance identity with the even-`N` equality witness, or the tetrahedron example; the search may be
incomplete. The inequality itself follows in two lines from the reverse triangle inequality and the
variance identity, so it is recorded as `mixed` (known tools, no earlier statement found), not as
a significant new result. Chirality blindness of distance matrices (a structure and its mirror
image share all distances) is classical.

## Verification

`formal/Formal/Geometry/ParetoRMSD.lean`, see `FORMALIZATION.md`. Python
(`solved/pareto_procrustes.py`, `tests/test_pareto_procrustes.py`) uses exact `Fraction` arithmetic and
independent oracles: direct evaluation of weighted sums on the three-point front over a weight grid
(no gap formula); hypervolume against a unit-cell count of the dominated region on integer fronts;
the tetrahedron against exact rational rotations from random integer quaternions (every sampled
`SO(3)` element gives `≥ 4r²`, the half-turn gives equality, the point inversion gives 0); the
even-`N` witness by direct pair sums, and its strict slack for odd `N`; a float sanity check
(non-certificate) of `dRMSD² ≤ 2 RMSD²` on random clouds with random rotations.

## Scope and limitations

Not claimed: any statement about practical multi-objective optimization or protein structure
comparison; sharpness of `√2` for odd `N`; the `dRMSD` constants for non-uniform weights beyond the
inequality (c holds for uniform weights only); that `d_G` separates points.
