# Statement Correspondence — `ieee-round-to-odd-sterbenz`

Formalized in [FloatRoundOdd.lean](../../formal/Formal/Stats/FloatRoundOdd.lean) under namespace `Formal.Stats.FloatRoundOdd`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Sterbenz subtraction) | `Formal.Stats.FloatRoundOdd.sterbenz_exact_diff` | Grid-exactness and $|m - n| \le n$ in factor-of-two range. |
| Theorem 2 (Round-to-odd no tie) | `Formal.Stats.FloatRoundOdd.round_odd_no_tie` | Impossibility of odd-vs-even midpoint equality $(2k+1)u = (2m)u$. |
| Theorem 3 (Argmax $2\delta$ margin) | `Formal.Stats.FloatRoundOdd.quant_argmax_margin` | Unique top-1 preservation under $\delta$-bounded score perturbation. |
| Theorem 4 (Half-ULP rounding) | `Formal.Stats.FloatRoundOdd.nearest_half_ulp` | Exact $|x - \lfloor x/u + 1/2 \rfloor u| \le u/2$ error ceiling. |
| Theorem 5 (Cancellation blow-up) | `Formal.Stats.FloatRoundOdd.cancel_cond_blowup` | Condition-number lower floor $1/\varepsilon$ under near-cancellation. |
