# Formalization notes: `certified-alo-float`

- **Module:** [`formal/Formal/Stats/CertifiedALOFloat.lean`](../../formal/Formal/Stats/CertifiedALOFloat.lean) (imports the seven files in `formal/Formal/Stats/CertifiedALOFloat/`)
- **Namespace:** `Formal.Stats.CertifiedALOFloat` (reuses `Formal.Stats.CertifiedALO`)
- **Toolchain:** Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`.

## PROOF.md results and Lean statements

Common setting: `n, m`, `K >= 1` (`[NeZero K]`), `A : Fin n → Matrix (Fin K) (Fin m) ℝ`, `y`, `lam ≥ 0`, a sample `i`, a point `φh` (all reals; in practice IEEE values, hence rationals; the statement is over `ℝ`).
`FloatCert A y lam i φh` is a structure whose data fields are the candidates and rounded constants of PROOF.md (`R, Rb, dt, δ, δb, etaB, εp, e0lo, e0hi, s0, e1lo, e1hi, s1, p0lo, p0hi, p1lo, p1hi, nuR, nuP, nuC, qB, γB, ρB, E, LB, TB, XiB`)
and whose proof fields are the checks C0-C6 (`hδ, hδb, hηB0, hηB1, hε, hexp0, hpos0, hp0, hH, hMb, hr, hexp1, hpos1, hp1, hnuR, hnuP, hnuC, hρ, hq, hγ, hL, hE, ha, hT, hXi`).

| PROOF.md result | Lean declaration | Exact content |
| --- | --- | --- |
| Theorem 1 | `certified_alo_float` | `hlam`, a `FloatCert` ⇒ `(Hfull A lam φh).PosDef ∧ eta A lam i φh ≤ C.etaB ∧ acert A y lam i φh < 1 ∧ ∃ φs`, `φs` minimises `Gobj`, is the unique minimiser, and `l2 (A i *ᵥ φs - A i *ᵥ (φh + C.dt)) ≤ C.XiB + √C.LB * C.TB`. The first three conjuncts are exactly the hypotheses of `Formal.Stats.CertifiedALO.certified_alo`, which is applied in the proof. |
| Lemma A | `ipd_psd`, `gersh_psd`, `encl_triple`, `isUnit_of_cong`, `posDef_of_cong`, `psd_of_cong`, `inv_bound` | `ipd_psd`: enclosure `|M - Mc| ≤ Mr`, `Mᵀ = M`, row margins `ddChk ≥ δ` ⇒ `δ u'u ≤ u'(R M R')u`. `gersh_psd`: the Gershgorin step for a symmetric `Z`. `encl_triple`: `|X M Y - X Mc Y| ≤ |X| Mr |Y|`. Consequences for `δ > 0`: `IsUnit R.det`, `M.PosDef`, `x'M⁻¹x ≤ (Rx)'(Rx)/δ`; and `0 ≤ x'Mx` from a PSD congruence with unit `R`. |
| Lemma B | `Ninv_bound`, `func_bound`, `dstep_sub` | `qf N⁻¹ x * (δ(1-etaB)) ≤ (Rx)'(Rx)`; `|u' N⁻¹ r| ≤ ν εp` from `(Ru)'(Ru) ≤ ν²` and `(Rr)'(Rr) ≤ (εp δ(1-etaB))²`; `dstep - dt = -N⁻¹(N dt - A_i' g_i)`. |
| Step 1 (enclosures) | `covMat_encl`, `Hfull_encl`, `Mb_encl`, `r_encl`, `g_encl` | Entrywise/componentwise enclosures of `S_j`, `H`, `η_B H - A_i'S_iA_i`, the residual `N dt - A_i'g_i` and the exact gradient `ghat A y lam i φh` at `phiT`. Helper lemmas `encl_sum`, `encl_mulVec`, `encl_mulVec'`. |
| Step 2 | `eta_le_of_Mb` | `Mb ⪰ 0` ⇒ `eta A lam i φh ≤ etaB`. |
| Step 4 | `qbar_le`, `lmax_le`, `gam_le`, `maxRng_le` (existing) | `qbar ≤ qB`, `lmax (Mmat) ≤ LB`, `gam ≤ γB`; `rho ≤ ρB` is proved inside `certified_alo_float` with `maxRng_le`, `rng_le`, `diff_eq_dot`. |
| Step 5 | `neg_log_le`, `tau_le`, `l2_triangle`, `l2_le_of_abs` | `-log(1-a) ≤ a + a²/2 + a³/(1-a)`; `tau ≤ γB E (1 + aB/2 + aB²/(1-aB))` for `aB = qB γB E < 1` (also for `qbar = 0`); triangle inequality for `l2`. |
| exp / softmax enclosures | `exp_taylor_enclosure`, `exp_square_chain`, `sm_shift`, `sm_box`, `smLo`, `smHi` | `Real.exp_bound`-based Taylor enclosure for `|t| ≤ 1`; for sequences `lo, hi` with `lo 0 ≤ exp t ≤ hi 0`, `lo (k+1) ≤ lo k²`, `hi k² ≤ hi (k+1)`, `0 ≤ lo`: `lo s ≤ exp(t 2^s) ≤ hi s`; softmax of any `z` in a box lies between `elo_c/Σehi` and `ehi_c/Σelo`. |

The definitions the checks refer to (`Hc, Hr, Sc, Sr, Slo, Shi, Mbc, Mbr, ddChk, rcen, rrad, gcen, grad`) are explicit; the Python checker implements the same formulas (`sc_sr`, `_Shared`, `_eta_margins`, `_verify_sample`).

## Modelling assumptions taken as hypotheses

- `lam ≥ 0` (`hlam`). The checks of `FloatCert` are hypotheses of the theorem; Lean does not execute them.
- `exp`-enclosure and rounded-softmax data are *given* with the inequalities they must satisfy (`hexp0`, `hp0`, `hexp1`, `hp1`); how the numbers are obtained is not formalized.

## Not formalized

- The Python checker (`solved/certified_alo_float.py`) and the statement that it implements C0-C6; the computation of the Taylor sum and of the squaring chain as a program (only the per-step lemmas and the induction `exp_square_chain` are proved); numpy.
- The IEEE-to-rational conversion (it is exact; no IEEE model is needed because every check is a rational computation).
- The sample-weight remark, the loss and ALO-2 bounds of the base theorem (this entry's Theorem 1 gives the ALO-1 logit bound only).
- Novelty and prior-art claims; the empirical sweep.

## Errors found in PROOF.md

None found while formalizing. Two design changes were made while formalizing, both strengthening the checks and already reflected in PROOF.md: (i) `η_i ≤ η_B` is checked with a second congruence factor `Rb`, because
Gershgorin with the factor of `H` cannot certify a rank-`K` perturbation `η_B I - X` (not diagonally dominant although positive semidefinite); (ii) rounded softmax bounds `p0lo ≤ smLo`, `smHi ≤ p0hi` are data, so the checker can keep dyadic denominators.

## Trust

Kernel-checked; no `sorry`/`axiom`/`native_decide`/`implemented_by`/`extern`/`unsafe`. `#print axioms` for `certified_alo_float`, `exp_square_chain`, `exp_taylor_enclosure`, `sm_box`: `propext`, `Classical.choice`, `Quot.sound` only. The theorem needs `maxHeartbeats` at its default.
