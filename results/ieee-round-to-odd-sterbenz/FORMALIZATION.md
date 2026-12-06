# Formalization — `ieee-round-to-odd-sterbenz`

Module: [FloatRoundOdd.lean](../../formal/Formal/Stats/FloatRoundOdd.lean). Namespace: `Formal.Stats.FloatRoundOdd`. Toolchain: Lean 4.34.1, Mathlib (as pinned in `lake-manifest.json`). Imports only Mathlib.

Definitions: `IsFloat p emin x := exists m e : Int, emin <= e and |m| < 2^p and x = m * 2^e` (reals, `zpow`); `roundNE y` (nearest integer, ties to even; defined from `floor y`); `roundOdd s` (`s` if `s = floor s`, else the odd one of `floor s`, `floor s + 1`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.FloatRoundOdd.sterbenz_float` | For `IsFloat p emin x`, `IsFloat p emin y`, `y / 2 <= x`, `x <= 2 * y`: `IsFloat p emin (x - y)` (any `p : Nat`, `emin : Int`). |
| 1 (core) | `Formal.Stats.FloatRoundOdd.sterbenz_core` | For `IsFloat` `x`, `y` with `0 <= x`, `x <= y`, `y <= 2 * x`: `IsFloat p emin (y - x)`. |
| 2 | `Formal.Stats.FloatRoundOdd.sterbenz_hypothesis_needed` | `IsFloat 2 0 6`, `IsFloat 2 0 1` and `not IsFloat 2 0 (6 - 1)`. |
| 3 | `Formal.Stats.FloatRoundOdd.double_rounding_scaled` | For every `i : Nat` and real `t`: `roundNE ((roundOdd (2^(i+2) * t) : Real) / 2^(i+2)) = roundNE t`. |
| 4 | `Formal.Stats.FloatRoundOdd.double_rounding_real` | For `0 < u` and real `x`: `(roundNE (((roundOdd (x / (u / 2^(i+2))) : Real) * (u / 2^(i+2))) / u) : Real) * u = (roundNE (x / u) : Real) * u`. |
| 5 | `Formal.Stats.FloatRoundOdd.double_rounding_fails_one_extra_bit` | `roundNE ((roundOdd (2^1 * (5/8)) : Real) / 2^1) != roundNE (5/8)`. |
| 6 | `Formal.Stats.FloatRoundOdd.roundOdd_mem_binade` | For `1 <= q`, real `s` with `2^(q-1) <= s < 2^q`: `2^(q-1) <= roundOdd s` and `roundOdd s < 2^q` (in `Int`). |
| 7 | `Formal.Stats.FloatRoundOdd.roundNE_dist_le`, `Formal.Stats.FloatRoundOdd.roundNE_tie_even` | `|y - roundNE y| <= 1/2`; `Even (roundNE (n + 1/2))` for every integer `n`. |
| 8 | `Formal.Stats.FloatRoundOdd.quant_argmax_margin` | `|q i - z i| <= delta` for all `i` and `z i + 2 delta < z iStar` for `i != iStar` imply `q i < q iStar` for `i != iStar`. |
| 9 | `Formal.Stats.FloatRoundOdd.nearest_half_ulp` | For `0 < u` and real `x`: `|x - floor(x/u + 1/2) * u| <= u / 2`. |
| 10 | `Formal.Stats.FloatRoundOdd.cancel_cond_blowup` | For `x + y != 0`, `0 < eps`, `|x + y| <= eps (|x| + |y|)`: `1 <= (|x| + |y|)/|x + y|` and `1/eps <= (|x| + |y|)/|x + y|`. |

Supporting lemmas also proved: `isFloat_neg`, `isFloat_zero`, `roundOdd_spec`, `roundOdd_ge_floor`, `roundOdd_le_floor_add_one`, `roundOdd_lt_iff`, `roundOdd_gt_iff`, `roundOdd_eq_iff`, `roundNE_congr`.

Removed: `sterbenz_exact_diff` (a grid identity `m u - n u = (m - n) u` with no format) and `round_odd_no_tie` (`2k + 1 != 2m`); both are replaced by Results 1 and 3.

## Modelling assumptions taken as hypotheses

* The format `IsFloat p emin` (binary, `p`-bit significands, exponent bounded below by `emin`, unbounded above) is a definition.
* The identification of the integer-grid functions `roundNE`, `roundOdd` with floating-point round-to-nearest-even and round-to-odd inside one binade (PROOF.md, Setting) is a modelling step, not a Lean theorem.

## Not formalized

* The extension of Results 3-4 across binade boundaries and the subnormal range, i.e. the statement about complete floating-point formats `F(p, emin)` and `F(p + k, emin - k)` (tested exhaustively on small formats in Python; proved in the literature, Boldo-Melquiond 2008).
* Rounding of arithmetic operations (sums, products, FMA) via round-to-odd.
* Overflow, non-binary radix, signed zeros, infinities, NaNs.

## Trust

Kernel checking by Lean. The axiom audit of every theorem listed in the catalogue is generated in `formal/FormalTests/Axioms.lean` and checked with `python -m scripts.check_formalization`; only `propext`, `Classical.choice` and `Quot.sound` are permitted.
