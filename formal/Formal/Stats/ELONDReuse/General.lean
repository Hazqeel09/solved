import Formal.Stats.ELONDReuse.GeneralRun
import Formal.Stats.ELONDReuse.GeneralMain
import Formal.Stats.ELONDReuse.GeneralMeas
import Formal.Stats.ELONDReuse.GeneralThms
import Formal.Stats.ELONDReuse.GeneralCounter
import Formal.Stats.ELONDReuse.GeneralFinite

/-!
# e-LOND on reused panels: Theorems 1, 2, D and Corollary 1 over arbitrary probability spaces

Umbrella module (namespace `Formal.Stats.ELONDReuse.General`) for the generalization of
`Formal.Stats.ELONDReuse` (finite probability spaces) to arbitrary measure spaces:

* `GeneralRun`: the run (`Strategy`, `panelState`, `tot`, `fdp`): the commit count `R`, the null
  commit count `V` and the query count `T` are computed by the run; the deterministic bound
  `fdp_le`.
* `GeneralMain`: the tower step and `fdr_panels_lintegral` (Theorem 2, conditional validity
  `μ[e | H j] ≤ 1` a.e. on the null nodes, the activity rule an arbitrary function of the sample).
* `GeneralMeas`: measurability of the run (`MeasStrategy.measurable_fdp`).
* `GeneralThms`: `fdr_single_panel_lintegral/_integral` (Theorem 1), `fdr_retire_at_first_commit_*`
  (Corollary 1), `fdr_panels_integral` (Theorem 2), `fdr_epoch_count_code_*` (Theorem D).
* `GeneralCounter`: `Counter.peeking_selection_fails`: selecting the candidate (the e-variable of
  the node) by looking at the current sample breaks the guarantee; a sample-dependent activity
  rule does not.
* `GeneralFinite`: the finite Theorems 1 and Corollary 1 as corollaries
  (`fdr_single_panel_of_general`, `fdr_retire_at_first_commit_of_general`) and the agreement of the
  run with the finite `proc` for several panels (`fdp_ofAnalyst_eq`).

The pointwise argument and the tower step are those of `Arah.GateReuse` (`panel_fdp_pointwise_bound`,
`multi_panel_fdr_bound`); here the run is defined (no assumed commit-count inequality), the
conditional hypothesis is the only e-value assumption, integrability of the FDP is derived, and the
stopping/activity rule may depend on the whole sample.
-/
