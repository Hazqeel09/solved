# Formalization notes: `online-elond-barriers`

- **Module:** [`formal/Formal/Stats/OnlineELOND.lean`](../../formal/Formal/Stats/OnlineELOND.lean)
- **Namespace:** `Formal.Stats.OnlineELOND`
- **Toolchain:** Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`.

## PROOF.md results and Lean statements

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Stats.OnlineELOND.elond_online_fdr_control` | Finite `Ω` with weights `p ≥ 0` (not required to sum to 1), `γ ≥ 0`, `∑ γ ≤ 1`, `E ≥ 0`, `∑ p E_t ≤ 1` for `t ∈ H₀`, `α > 0`, any `rej` with `rej ω t → 1 ≤ α γ_t (R_prev + 1) E_t ω`: `∑ω p ω · |R ∩ H₀| / max 1 |R| ≤ α ∑_{H₀} γ_t ≤ α`. |
| 2 | `Formal.Stats.OnlineELOND.elond_dominates_bonferroni` | `α, γ > 0`, `R_prev : ℕ`: `1/(αγ(R+1)) ≤ 1/(αγ)`, monotone in the e-value, strict for `1 ≤ R`. |

## Modelling assumptions taken as hypotheses

- The rejection rule is any rule rejecting only when the e-LOND inequality holds; e-values are arbitrary with null mean at most 1.

## Not formalized

- The pathwise lemma as a separate theorem (it is inlined in the proof of Result 1); that the e-LOND rule (rejection iff) is an instance; power.

## Trust

Kernel-checked; no `sorry`/`axiom`/`native_decide`. Axiom audit: `formal/FormalTests/Axioms.lean` (generated).
