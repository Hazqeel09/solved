# Sterbenz's lemma and round-to-odd double rounding on binary floating-point grids

## Setting

* **Format.** For `p >= 1` and `emin` an integer, `F(p, emin)` is the set of reals `m * 2^e` with integers `m, e`, `e >= emin` and `|m| < 2^p` (`p`-bit significands, subnormals included, no overflow bound). Lean: `IsFloat p emin x`.
* **Rounding on the integer grid.** `RN(y)` (`roundNE`) is the nearest integer to the real `y`, ties to the even integer. `RO(s)` (`roundOdd`) is `s` if `s` is an integer, and otherwise the odd one of `floor(s)`, `floor(s) + 1`.
* **Link to floating point (modelling assumption, stated and not formalized).** In a binade `[2^e, 2^(e+1))` without underflow, the numbers of `F(p, .)` are the integer multiples `m u` of `u = 2^(e-p+1)` (`2^(p-1) <= m <= 2^p`), and the parity of the integer `m` is the parity of the significand. Hence for such `x`, `RN_u(x) = RN(x/u) u` is round-to-nearest-even in `F(p, .)`, and `RO_v(x) = RO(x/v) v` with `v = u/2^j` is round-to-odd in a format with `p + j` bits. The Lean theorems are about the integer-grid functions `RN`, `RO` and real numbers; the identification with a floating-point format, and the extension across binade boundaries and the subnormal range, are not proved in Lean (they are tested exhaustively on small formats; see Verification).

## Results

1. (Sterbenz 1974; Goldberg 1991; Muller et al. 2018, Ch. 4.) If `x, y` are in `F(p, emin)` and `y/2 <= x <= 2y`, then `x - y` is in `F(p, emin)`; so a floating-point subtraction of such operands is exact. Lean: `sterbenz_float` (via `sterbenz_core`, `isFloat_neg`).
2. (The factor-two hypothesis cannot simply be dropped; one instance, not a tightness proof of the factor 2.) In `F(2, 0)`, `6` and `1` are numbers but `6 - 1 = 5` is not. Lean: `sterbenz_hypothesis_needed`.
3. (Round-to-odd and its double-rounding property: Boldo-Melquiond 2008, Thm. 3 of the HAL version inria-00080427; Figueroa 1995 treats double rounding in general and is background only.) For every natural `i` and real `t`: `RN(RO(2^(i+2) t) / 2^(i+2)) = RN(t)`. That is, rounding `t` (in units of the coarse grid) first to odd on a grid at least four times finer, then to nearest-even on the coarse grid, equals rounding `t` directly. Lean: `double_rounding_scaled`.
4. The same statement for real `x` and spacing `u > 0`: `RN_u(RO_{u/2^(i+2)}(x)) = RN_u(x)`, with `RN_u y = RN(y/u) u`, `RO_v y = RO(y/v) v`. Lean: `double_rounding_real`.
5. **Two extra bits are needed.** The statement of Result 3 with `i + 2` replaced by `1` is false: at `t = 5/8`, `RN(RO(2 * 5/8) / 2) = RN(1/2) = 0 != 1 = RN(5/8)`. Lean: `double_rounding_fails_one_extra_bit`.
6. `RO` does not leave the binade: if `q >= 1` and `2^(q-1) <= s < 2^q` then `2^(q-1) <= RO(s) < 2^q`. Lean: `roundOdd_mem_binade`.
7. `RN` is a nearest rounding and ties go to even: `|y - RN(y)| <= 1/2`, and `RN(n + 1/2)` is even. Lean: `roundNE_dist_le`, `roundNE_tie_even`.
8. (Elementary.) If `|q_i - z_i| <= delta` for all `i` and `z_* > z_i + 2 delta` for all `i != *`, then `q_* > q_i` for all `i != *`. Lean: `quant_argmax_margin`.
9. (Elementary.) For `u > 0` and real `x`, with `k = floor(x/u + 1/2)`: `|x - k u| <= u/2`. Lean: `nearest_half_ulp`.
10. (Elementary.) If `x + y != 0`, `eps > 0`, `|x + y| <= eps (|x| + |y|)`, then `1 <= (|x| + |y|)/|x + y|` and `1/eps <= (|x| + |y|)/|x + y|`. Lean: `cancel_cond_blowup`.

## Proofs

**Result 1.** Negation preserves `F`, so by symmetry assume `0 <= x <= y <= 2x` (if `y/2 <= x <= 2y` then `y >= 0`; the case `y < x` is the same with the operands swapped, and `x - y = -(y - x)`). Write `x = mx 2^ex`, `y = my 2^ey` with `ex, ey >= emin`, `|mx|, |my| < 2^p`; `x, y >= 0` gives `mx, my >= 0`. Note `0 <= y - x <= x` (because `y <= 2x`) and `y - x <= y`.
 * If `ex <= ey`: `y - x = k 2^ex` with the integer `k = my 2^(ey-ex) - mx`, and `0 <= k 2^ex = y - x <= x = mx 2^ex` gives `0 <= k <= mx < 2^p`. The exponent `ex >= emin`.
 * If `ey < ex`: `y - x = k 2^ey` with `k = my - mx 2^(ex-ey)`, and `0 <= k 2^ey = y - x <= y = my 2^ey` gives `0 <= k <= my < 2^p`; the exponent `ey >= emin`.

**Result 2.** `6 = 3 * 2^1` and `1 = 1 * 2^0` have `|m| < 4`. If `5 = m 2^e` with `e >= 0`, `|m| < 4`: for `e = 0` we would need `m = 5`; for `e >= 1`, `5` would be even.

**Result 3.** Put `N = 2^(i+2) = 4 P` (`P = 2^i`), `s = N t`, `rho = RO(s)`, `n = floor(s)`, `k = floor(t)`. Facts: `n <= rho <= n + 1`; if `s` is an integer then `rho = s`; otherwise `rho` is odd. For an **even** integer `e`: (a) `s < e` iff `rho < e`; (b) `s > e` iff `rho > e`; (c) `s = e` iff `rho = e`. [(a) `=>`: `s < e` gives `n < e`, so `rho <= n + 1 <= e`, and `rho != e` since an integer `s` has `rho = s < e` and a non-integer `s` has odd `rho`. (b) similarly with `e <= n <= rho`. (c) `s = e` makes `s` an integer so `rho = n = e`; conversely `rho = e` even forces `s` to be an integer, so `s = rho = e`. The reverse implications of (a), (b) follow from trichotomy.] Now the multiples `k N`, `(k + 1) N` and the midpoint `c = k N + N/2 = k N + 2P` are even integers (this is where `N >= 4` is used: `N/2` is even). (a)-(b) with `e = kN`, `(k+1)N` give `floor(rho / N) = k = floor(t)`. (a)-(c) with `e = c` show that `t - k` and `rho/N - k` lie on the same side of `1/2` (`<`, `=`, `>`). `RN` depends only on the floor and on this comparison (`roundNE_congr`), so `RN(rho / N) = RN(t)`.

**Result 4.** Substitute `y = x/u`, `s = x/v = 2^(i+2) y`, and cancel `u`.

**Result 5.** `floor(5/4) = 1` is odd and `5/4` is not an integer, so `RO(5/4) = 1`, `RN(1/2) = 0` (tie, `0` even), and `RN(5/8) = 1`.

**Result 6.** `floor(s) >= 2^(q-1)` gives the lower bound. If `RO(s) = floor(s) + 1 >= 2^q` then `floor(s) = 2^q - 1` is odd (`q >= 1`), but then `RO(s) = floor(s)`: contradiction.

**Result 7.** Case analysis on the fractional part; at `n + 1/2` the tie rule returns `n` if `n` is even and `n + 1` otherwise.

**Results 8-10.** One-line inequalities (see the Lean file).

## Novelty and prior work

Known. Sterbenz's lemma: Sterbenz, *Floating-Point Computation* (Prentice-Hall 1974); Goldberg (1991, ACM Comput. Surv. 23(1)); Muller et al., *Handbook of Floating-Point Arithmetic* (2nd ed., 2018). Round-to-odd and its double-rounding property: Boldo and Melquiond (2008, IEEE Trans. Comput. 57(4), "Emulation of a FMA and correctly rounded sums: proved algorithms using rounding to odd"), who trace round-to-odd to earlier work (von Neumann, Goldberg, Lee). Figueroa (1995, "When is double rounding innocuous?", ACM SIGNUM Newsl. 30(3)) studies double rounding in general (wide intermediate precision) and is background only. **Existing formalizations:** the Coq library Flocq (Boldo-Melquiond, ARITH 2011) formalizes both in full floating-point generality (arbitrary radix, exponent functions), and the Lean 4 project `lean-dojo/FloatLib` (GitHub) contains a port with `Sterbenz.lean` and a double-rounding theorem for round-to-odd (`nearestEven_roundOdd_binary_extra`), found by GitHub code search on 2026-12-06. The development here is independent (it does not import FloatLib), restricted to binary format with an explicit `IsFloat` predicate and one binade for the rounding theorem, and adds nothing new mathematically. Novelty: **known**.

Search record (2026-12-06): grep of the pinned Mathlib tree for "Sterbenz", "round-to-odd", "FloatingPoint" (no relevant results); GitHub code search for Lean files on "Sterbenz", "round to odd" (hits above). arXiv and web searches were not repeated for this entry beyond verifying the DOIs; the search may be incomplete.

## Verification

Lean module `formal/Formal/Stats/FloatRoundOdd.lean`. Python (`solved/float_round_odd.py`, `tests/test_float_round_odd.py`), with exact `Fraction` arithmetic and independent oracles:
* membership in `F(p, emin)` is cross-checked against full enumeration of the formats `(p, emin) in {(2,-2), (3,0), (4,-3)}`;
* Sterbenz's lemma is checked on **every pair** of signed numbers of the formats `(2,-1)`, `(3,-2)`, `(4,-2)` over exponent windows of width 6 (all pairs with `y/2 <= x <= 2y`), and outside the hypothesis failures exist in every small format;
* round-to-nearest-even and round-to-odd are implemented from the sorted list of format numbers and the two neighbours of `x` (not from the floor formulas), and `RN_p(RO_q(x)) = RN_p(x)` is checked at **every** point of a grid finer than the `q`-bit format over the whole range `[0, max]` (subnormal, normal and binade-boundary points) for `(p, k) in {(3,2), (3,3), (4,2), (2,2), (2,4)}` with `q = p + k`, `emin_q = emin - k`; it fails for `k = 1` (examples found) in agreement with Result 5;
* `round_ne_scaled` is compared with the enumeration oracle; both integer-grid functions are exercised on random rationals and ties (round-to-odd of the scaled function is only checked indirectly through the double-rounding tests).

## Scope and limitations

* Radix 2 only; no overflow; the exponent range of the intermediate format must extend at least 2 below that of the target (Boldo-Melquiond 2008, Thm. 3 in HAL inria-00080427, assume `p >= 2`, `k >= 2` and `Ee >= 2 + Ew`, where `2^(-E)` is the smallest positive number of each format; here this is `emin_q <= emin - 2`. The tests use `emin_q = emin - k`; a shift of 1 fails on small formats) for the floating-point reading of Result 3.
* Results 3-4 are about the integer-grid functions; the passage to a floating-point format across binade boundaries and the subnormal range is **not proved in Lean** (only tested on small formats, Results 3 and 5 being the in-binade statement).
* Round-to-odd of operations (`x + y`, `x * y`, FMA emulation) and error-free transformations are not treated.
* Results 8-10 are elementary and unrelated to the format `F`; they are retained as supporting facts.
