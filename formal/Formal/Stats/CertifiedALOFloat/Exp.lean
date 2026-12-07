import Mathlib
import Formal.Stats.CertifiedALO

/-!
# Certified ALO in floating point, part 2: rigorous exp and softmax enclosures

The softmax values at the fitted point and at the ALO point are transcendental. The verifier
encloses `exp` by a Taylor polynomial with the Lagrange-type remainder of `Real.exp_bound` on
`[-1, 1]`, followed by `s` outward-rounded squarings (`exp(t 2^s) = exp(t)^(2^s)`), and then
encloses each softmax coordinate by quotients of the enclosures (shift invariance of softmax).
-/

namespace Formal.Stats.CertifiedALOFloat

open Finset Formal.Stats.CertifiedALO

/-- Taylor enclosure of `exp t` for `|t| ≤ 1` (the remainder of `Real.exp_bound`). -/
lemma exp_taylor_enclosure (t : ℝ) (ht : |t| ≤ 1) (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ)) -
        |t| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) ≤ Real.exp t ∧
      Real.exp t ≤ (∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ)) +
        |t| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) := by
  have h := Real.exp_bound ht hn
  have := abs_le.mp h
  constructor <;> linarith [this.1, this.2]

/-- Squaring chain: outward-rounded squarings of an enclosure of `exp t` enclose `exp (t 2^s)`. -/
lemma exp_square_chain (t : ℝ) (lo hi : ℕ → ℝ) (h0 : lo 0 ≤ Real.exp t ∧ Real.exp t ≤ hi 0)
    (hlo0 : ∀ k, 0 ≤ lo k) (hlo : ∀ k, lo (k + 1) ≤ lo k ^ 2)
    (hhi : ∀ k, hi k ^ 2 ≤ hi (k + 1)) (s : ℕ) :
    lo s ≤ Real.exp (t * 2 ^ s) ∧ Real.exp (t * 2 ^ s) ≤ hi s := by
  induction s with
  | zero => simpa using h0
  | succ s ih =>
    have e : Real.exp (t * 2 ^ (s + 1)) = Real.exp (t * 2 ^ s) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]
    obtain ⟨h1, h2⟩ := ih
    have hp : 0 ≤ Real.exp (t * 2 ^ s) := (Real.exp_pos _).le
    constructor
    · exact (hlo s).trans (pow_le_pow_left₀ (hlo0 s) h1 2)
    · exact (pow_le_pow_left₀ hp h2 2).trans (hhi s)

/-- Softmax is shift invariant: `softmax(z)_c = exp(z_c - s) / ∑ exp(z_d - s)`. -/
lemma sm_shift {K : ℕ} (z : Fin K → ℝ) (s : ℝ) (c : Fin K) :
    sm z c = Real.exp (z c - s) / ∑ d, Real.exp (z d - s) := by
  unfold sm
  simp only [Real.exp_sub]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ (Real.exp_pos s).ne']

/-- Lower and upper softmax enclosures from `exp` enclosures. -/
noncomputable def smLo {K : ℕ} (elo ehi : Fin K → ℝ) (c : Fin K) : ℝ := elo c / ∑ d, ehi d

noncomputable def smHi {K : ℕ} (elo ehi : Fin K → ℝ) (c : Fin K) : ℝ := ehi c / ∑ d, elo d

lemma smLo_nonneg {K : ℕ} (elo ehi : Fin K → ℝ) (h0 : ∀ c, 0 ≤ elo c) (h1 : ∀ c, 0 ≤ ehi c)
    (c : Fin K) : 0 ≤ smLo elo ehi c :=
  div_nonneg (h0 c) (Finset.sum_nonneg fun d _ => h1 d)

/-- If `|z_c - zc_c| ≤ ζ_c` and `elo_c ≤ exp(zc_c - ζ_c - s)`, `exp(zc_c + ζ_c - s) ≤ ehi_c`,
`0 ≤ elo`, `0 < ∑ elo`, then softmax of `z` lies between `smLo` and `smHi`. -/
lemma sm_box {K : ℕ} (z zc ζ : Fin K → ℝ) (s : ℝ) (elo ehi : Fin K → ℝ)
    (hz : ∀ c, |z c - zc c| ≤ ζ c) (hlo : ∀ c, 0 ≤ elo c)
    (hlo' : ∀ c, elo c ≤ Real.exp (zc c - ζ c - s)) (hhi : ∀ c, Real.exp (zc c + ζ c - s) ≤ ehi c)
    (hpos : 0 < ∑ d, elo d) (c : Fin K) :
    smLo elo ehi c ≤ sm z c ∧ sm z c ≤ smHi elo ehi c := by
  have hb1 : ∀ d, elo d ≤ Real.exp (z d - s) := fun d => by
    refine (hlo' d).trans (Real.exp_le_exp.mpr ?_)
    have := (abs_le.mp (hz d)).1; linarith
  have hb2 : ∀ d, Real.exp (z d - s) ≤ ehi d := fun d => by
    refine (Real.exp_le_exp.mpr ?_).trans (hhi d)
    have := (abs_le.mp (hz d)).2; linarith
  have hS1 : ∑ d, elo d ≤ ∑ d, Real.exp (z d - s) := Finset.sum_le_sum fun d _ => hb1 d
  have hS2 : ∑ d, Real.exp (z d - s) ≤ ∑ d, ehi d := Finset.sum_le_sum fun d _ => hb2 d
  have hSp : 0 < ∑ d, Real.exp (z d - s) := lt_of_lt_of_le hpos hS1
  rw [sm_shift z s c]
  unfold smLo smHi
  constructor
  · exact div_le_div₀ (Real.exp_pos _).le (hb1 c) hSp hS2
  · exact div_le_div₀ ((Real.exp_pos _).le.trans (hb2 c)) (hb2 c) hpos hS1

end Formal.Stats.CertifiedALOFloat
