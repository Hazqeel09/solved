# Formalization Notes: `event-spectral-discrimination-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/EventSpectral.lean`](../../formal/Formal/Stats/EventSpectral.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.EventSpectral.nyquist_aliasing_wall` | Exact discrete-time shift and Nyquist-folding cosine collision identities for $f_s < 2 f_{\max}$. |
| `Formal.Stats.EventSpectral.poisson_jitter_atten` | Exact Gaussian timestamp-jitter phasor attenuation and precision tolerance threshold. |
| `Formal.Stats.EventSpectral.event_freq_crlb_bound` | Exact $T^{-3}$ cubic window scaling and $1 + 2\lambda_{\mathrm{bg}}/\lambda_{\mathrm{sig}}$ clutter inflation of the Poisson frequency CRLB. |
| `Formal.Stats.EventSpectral.wald_sprt_stopping_lb` | Positivity of binary KL, $\ln 2$ entropy lower bound, and Wald sequential stopping-time floor. |
| `Formal.Stats.EventSpectral.poisson_kl_rate_exact` | Nonnegativity and rigidity of Poisson KL rate plus strict monotonicity degradation under additive background clutter. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.EventSpectral FormalTests.Axioms
python3 -m scripts.verify event-spectral-discrimination-barriers
python3 -m unittest tests/test_event_spectral.py -v
```
