import Formal.Stats.ELONDReuse.ContinuumBellman
import Formal.Stats.ELONDReuse.ContinuumMeas
import Formal.Stats.ELONDReuse.ContinuumCert
import Formal.Stats.ELONDReuse.ContinuumHarm5
import Formal.Stats.ELONDReuse.ContinuumAnalyst
import Formal.Stats.ELONDReuse.ContinuumConv
import Formal.Stats.ELONDReuse.ContinuumAtomless
import Formal.Stats.ELONDReuse.ContinuumExceeds
import Formal.Stats.ELONDReuse.ContinuumSup

/-!
# The continuum worst case of plain e-LOND on a reused panel (umbrella module)

* `ContinuumBellman`: the mass-flow problem `Ach`, `contValue`, the grid recursion `GG`, the
  floor-cap lower bound (`pol_lower`) and the ceil-cap upper bound (`ceil_bound`, shifted rounding).
* `ContinuumMeas`: `fdr_le_contValue`, the FDR of every analyst on every probability space is at most
  `contValue`.
* `ContinuumCert` (data in `ContinuumData`), `ContinuumHarm5`: kernel certificates for `K = 5`
  (upper) and `K = 6` (lower) in three settings, `*_threshold`.
* `ContinuumAnalyst`: explicit analysts attain grid values on spaces with an equal-mass partition.
* `ContinuumConv`: `floor_conv` (`contValue - (2^K - 1)/N ≤ floor grid value ≤ contValue`),
  `floor_mono`, `ceil_anti`.
* `ContinuumAtomless`: Sierpiński: atomless probability spaces split into `N` sets of mass `1/N`.
* `ContinuumExceeds`, `ContinuumSup`: `fdr_sup_eq_contValue`, `*_exceeds_K6_atomless`.
-/
