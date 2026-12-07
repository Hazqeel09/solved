# Formalization notes: `kissing-number-three`

- **Modules** (all in `formal/Formal/Geometry/Kissing/`, e.g. [`KissingTwelve.lean`](../../formal/Formal/Geometry/Kissing/KissingTwelve.lean)): `KissingHarmonics.lean` (generated), `KissingDelsarte.lean`, `KissingSector.lean`, `Kissing.lean`, `KissingTwelveDelsarte.lean`, `KissingTwelveNumeric.lean` (generated), `KissingTwelveGeom.lean`, `KissingTwelve.lean`. Bridge to the noise entry: [`formal/Formal/Stats/NoiseConfounding/KissingBridge.lean`](../../formal/Formal/Stats/NoiseConfounding/KissingBridge.lean) (not part of this entry).
- **Namespace:** `Formal.Geometry.Kissing` (submodules `KissingHarmonics`, `KissingDelsarte`, `KissingSector`, `KissingTwelve`).
- **Generators:** `python -m scripts.lean_kissing` (from `solved/lean_kissing.py`) writes `KissingHarmonics.lean`; `python -m scripts.lean_kissing_three` (from `solved/kissing_three.py`) writes `KissingTwelveNumeric.lean`. Both support `--check` and run in CI. Lean re-checks every generated identity and inequality.
- **Toolchain:** Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`.

All theorems below are in `Formal.Geometry.Kissing` unless a sub-namespace is shown. `E` is a real inner product space; `IsKissingSet S` means `S : Finset E`, `∀ u ∈ S, ‖u‖ = 1` and `∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖`.

## PROOF.md results and Lean statements

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| 1 (upper bound) | `kissing_le_twelve` | `finrank ℝ E = 3`, `IsKissingSet S` ⇒ `S.card ≤ 12`. |
| 1 (attained) | `kissing_attained_twelve` | `finrank ℝ E = 3` ⇒ there is a kissing set with `12` elements (cuboctahedron, via `cubo_kissing`, `cubo_card`, transported by an isometry). |
| 1 (value) | `kissing_number_three` | `finrank ℝ E = 3` ⇒ `IsGreatest {n \| ∃ S, IsKissingSet S ∧ S.card = n} 12`. |
| 1 (core, `ℝ³`) | `KissingTwelve.card_le_twelve` | `S : Finset (EuclideanSpace ℝ (Fin 3))` of unit vectors with pairwise distances `≥ 1` has `S.card ≤ 12`. |
| 2 | `kissing_le_thirteen` (`KissingDelsarte.card_le_thirteen` in `ℝ³`) | Delsarte bound: `S.card ≤ 13`; `KissingDelsarte.delsarte_aux`: `22405/98304 · N² ≤ N · F(1)`; `KissingDelsarte.Fc_expand`: the Legendre expansion of `F = (t-1/2)(t+7/8)²(t+5/16)²` with positive coefficients; `KissingDelsarte.Fc_nonpos`. |
| 2 | `kissing_le_fourteen` (`KissingSector.card_le_fourteen` in `ℝ³`) | Sector bound: `S.card ≤ 14`; `KissingSector.sector_disjoint` (sectors of a kissing set are disjoint), `KissingSector.vol_sector_e3` (volume `π(2-√3)/3`). |
| 2 | `kissing_number_three_mem_Icc` | `12` attained and every kissing set has at most `13` elements. |
| 3 ($d=1$) | `kissing_le_two`, `kissing_attained_two`, `kissing_number_one` | `finrank ℝ E = 1`: at most `2`, attained, `IsGreatest … 2`. |
| 3 ($d=2$) | `kissing_le_six`, `kissing_attained_six`, `kissing_number_two` | `finrank ℝ E = 2`: at most `6` (`kissing_le_six_complex` by six argument arcs), attained (`hexPts_kissing`, `hexPts_card`), `IsGreatest … 6`. |
| 1 §1 (PSD) | `KissingDelsarte.psd1` … `psd5`, `KissingTwelve.psd9` | `0 ≤ ∑ u ∈ S, ∑ v ∈ S, P_k ⟪u, v⟫` for unit vectors in `ℝ³`, from the generated addition theorems `KissingHarmonics.addition1` … `addition5`, `addition9` (coefficients positive: `coef9_pos`; `KissingDelsarte.psd_sum`). |
| 1 §1 (reduction) | `KissingTwelve.sum_ff_lower`, `KissingTwelve.card_le_twelve_of_local` | `c₀ N² ≤ ∑∑ ff` with `c₀ = 1183/12500`; local bound `∑_v ff ⟪u, v⟫ ≤ 12303/10000` for all `u ∈ S` ⇒ `S.card ≤ 12`. `ff` is the exact rational certificate polynomial. |
| 1 §1 (local bound) | `KissingTwelve.local_bound`, `KissingTwelve.cap_sum_le` | Every `u ∈ S` has local sum `≤ 12303/10000`; the cap sum is `≤ RR = 1439501/6250000`. |
| 4, §3 (i) | `KissingTwelve.parseval`, `KissingTwelve.cap_not_four` | Binet--Cauchy identity in `x^⊥`; no four cap points (`⟪x,·⟫ < -70711/100000`, pairwise `⟪·,·⟫ ≤ 1/2`). |
| 4, §3 (ii) | `KissingTwelve.cap_two` | `t² - ts + s² ≤ 3/4` for two cap points. |
| 4, §3 (iii) | `KissingTwelve.three_alg`, `KissingTwelve.cap_three` | Monotonicity of `D` in the `hᵢⱼ` given the Gram relation; `t² + s² + r² - (t+s+r)²/4 ≤ 1/2` for three cap points. |
| 4, §4 (a) | `KissingTwelve.ff_nonpos` | `ff t ≤ 0` for `-70711/100000 ≤ t ≤ 1/2` (Bernstein pieces). |
| 4, §4 (b) | `KissingTwelve.ff_one`, `KissingTwelve.ff_one_val` | `ff (-x) ≤ RR` on `[7071/10000, 1]`; `ff 1 = 3124937/3125000`. |
| 4, §4 (c) | `KissingTwelve.gg_mono`, `KissingTwelve.two_le_hi`, `KissingTwelve.two_pt` | `g` monotone on `[7071/10000, 483/500]`; both `τ ≤ 483/500`; `τ₁² - τ₁τ₂ + τ₂² ≤ 3/4` ⇒ `ff(-τ₁) + ff(-τ₂) ≤ RR` (40-cell grid `two_cell_k`). |
| 4, §4 (d) | `KissingTwelve.maj_nn`, `KissingTwelve.three_pt` | Quadratic majorant; `Q(τ) ≤ 1/2` ⇒ `ff(-τ₁) + ff(-τ₂) + ff(-τ₃) ≤ RR`. |
| noise-entry interface | `kissing_hyp_1`, `kissing_hyp_2`, `kissing_hyp_3` | The hypothesis `hγ` of `Formal.Stats.NoiseConfounding.indeg_le_of_kissing` with `γ = 2, 6, 12` in dimensions `1, 2, 3` (`kissing_hyp_3_thirteen`, `kissing_hyp_3_fourteen` for `13`, `14`). |

The theorems registered in the catalogue for this entry (and audited by `formal/FormalTests/Axioms.lean`) are those named in `catalogue.json`; the other declarations above are supporting lemmas in the same modules.

## Modelling assumptions taken as hypotheses

- None beyond the statements: `E` is any real inner product space with `finrank ℝ E = d`; kissing sets are finite (`Finset`). The reduction to `EuclideanSpace ℝ (Fin d)` uses an isometry (`isometryEuclidean`, `kissing_le_of_isometry`, `kissing_attained_of_isometry`).
- The choice of cap threshold `-70711/100000` and the other rational constants are data of the proof, not hypotheses.

## Differences from the manuscript

- PROOF.md Section 4(c) describes the grid as `40` cells; the Lean file has one lemma per cell (`two_cell_0` … `two_cell_39`) plus the glue.
- PROOF.md calls the Bernstein pieces for `ff_nonpos` nine intervals; the Lean file has one auxiliary lemma per piece, generated.

## Not formalized

- Infinite configurations (not needed in finite dimension; `IsKissingSet` is for `Finset`).
- The addition theorem for spherical harmonics in general: only the explicit identities for degrees `1`-`5` and `9` are formalized (generated and checked by `ring`).
- Any statement in dimension other than `1`, `2`, `3`.

## Trust

Kernel-checked; no `sorry`/`axiom`/`native_decide`/`implemented_by`/`extern`/`unsafe`. `decide +kernel` is used only for the finite cuboctahedron separation (`cuboInt_card`, `cuboInt_sep`). Axiom audit: `#print axioms` of the main theorems lists only `propext`, `Classical.choice`, `Quot.sound`; the registered theorems are audited in `formal/FormalTests/Axioms.lean` (generated by `python -m scripts.lean_registry`).
