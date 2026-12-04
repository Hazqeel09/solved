# Statement Correspondence — `optical-bloom-strobe-barriers`

Formalized in [OpticalStrobe.lean](../../formal/Formal/Physics/OpticalStrobe.lean) under namespace `Formal.Physics.OpticalStrobe`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Gaussian bloom radius) | `Formal.Physics.OpticalStrobe.gaussian_bloom_rad` | Exact iff radius threshold $\sigma \sqrt{2 \ln(I_p / I_{\mathrm{th}})}$. |
| Theorem 2 (TDM zero bloom) | `Formal.Physics.OpticalStrobe.tdm_zero_bloom` | Strict temporal separation of guarded strobe windows. |
| Theorem 3 (Strobe SNR boost) | `Formal.Physics.OpticalStrobe.strobe_snr_boost` | Exact $1/\sqrt{d} > 1$ SNR multiplier under fixed average power. |
| Theorem 4 (Darkfield contrast) | `Formal.Physics.OpticalStrobe.darkfield_contrast` | Strict increase of Weber and Michelson contrasts. |
| Theorem 5 (Motion-blur ceiling) | `Formal.Physics.OpticalStrobe.motion_blur_ceil` | Exact exposure ceiling $p_b / v$ and half-exposure scaling. |
