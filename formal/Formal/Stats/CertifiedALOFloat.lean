import Mathlib
import Formal.Stats.CertifiedALOFloat.Gershgorin
import Formal.Stats.CertifiedALOFloat.Exp
import Formal.Stats.CertifiedALOFloat.Enclose
import Formal.Stats.CertifiedALOFloat.Bounds
import Formal.Stats.CertifiedALOFloat.Resid
import Formal.Stats.CertifiedALOFloat.Tau
import Formal.Stats.CertifiedALOFloat.Main

/-!
# A verified floating-point path for the certified ALO theorem

Formalization of `results/certified-alo-float/PROOF.md`. The headline theorem is
`Formal.Stats.CertifiedALOFloat.certified_alo_float` (`Main.lean`): if the rational checks of a
`FloatCert` pass for floating-point approximations `R`, `Rb`, `dt` computed in *any* way, then the
hypotheses of `Formal.Stats.CertifiedALO.certified_alo` hold for the exact data and the exact
leave-one-out logits are within an explicit bound of the floating-point ALO logits.

* `Gershgorin.lean`: Rump-style a-posteriori positive definiteness and the inverse bound
  `x'M⁻¹x ≤ ‖Rx‖²/δ` from a diagonally dominant `R M R'`.
* `Exp.lean`: `exp` Taylor/squaring enclosures and softmax enclosures.
* `Enclose.lean`: entrywise enclosures of `S_j`, `H` and `η_B H - A_i'S_iA_i`.
* `Bounds.lean`: `N⁻¹ ⪯ R'R/(δ(1-η_B))`, the functional bound on `d - dt`, and bounds on
  `q`, `λ_max(M)`, `γ`.
* `Resid.lean`: enclosures of the exact residual and of the exact gradient `ĝ`.
* `Tau.lean`: `-ln(1-a) ≤ a + a²/2 + a³/(1-a)`, the bound on `τ`, the `ℓ²` triangle inequality.
-/
