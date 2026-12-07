import Mathlib
import Formal.Stats.NoiseConfounding
import Formal.Geometry.Kissing.KissingTwelve

/-!
# Sharp nearest-neighbour in-degree bounds (bridge to `Formal.Geometry.Kissing`)

`Formal.Stats.NoiseConfounding.indeg_le_of_kissing` takes the kissing hypothesis `hγ` as an
argument.  The exact kissing numbers `2, 6, 12` for `d = 1, 2, 3` are proved in
`Formal.Geometry.Kissing` (`kissing_hyp_1`, `kissing_hyp_2`, `kissing_hyp_3`); this module feeds them
into `indeg_le_of_kissing`, so that the in-degree of a nearest-neighbour map is at most the sharp
constant in these dimensions.  `NoiseConfounding.lean` itself is not changed.
-/

namespace Formal.Stats.NoiseConfounding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nearest-neighbour in-degree at most `2` in dimension `1`. -/
theorem indeg_le_two_of_dim_one (hd : Module.finrank ℝ E = 1) {n : ℕ} (x : Fin n → E)
    (hx : Function.Injective x) {N : Fin n → Fin n} (hN : IsNN x N) (k : Fin n) :
    (Finset.univ.filter fun i => N i = k).card ≤ 2 :=
  indeg_le_of_kissing x hx hN (Formal.Geometry.Kissing.kissing_hyp_1 hd) k

/-- Nearest-neighbour in-degree at most `6` in dimension `2`. -/
theorem indeg_le_six_of_dim_two (hd : Module.finrank ℝ E = 2) {n : ℕ} (x : Fin n → E)
    (hx : Function.Injective x) {N : Fin n → Fin n} (hN : IsNN x N) (k : Fin n) :
    (Finset.univ.filter fun i => N i = k).card ≤ 6 :=
  indeg_le_of_kissing x hx hN (Formal.Geometry.Kissing.kissing_hyp_2 hd) k

/-- Nearest-neighbour in-degree at most `12` in dimension `3`. -/
theorem indeg_le_twelve_of_dim_three (hd : Module.finrank ℝ E = 3) {n : ℕ} (x : Fin n → E)
    (hx : Function.Injective x) {N : Fin n → Fin n} (hN : IsNN x N) (k : Fin n) :
    (Finset.univ.filter fun i => N i = k).card ≤ 12 :=
  indeg_le_of_kissing x hx hN (Formal.Geometry.Kissing.kissing_hyp_3 hd) k

end Formal.Stats.NoiseConfounding
