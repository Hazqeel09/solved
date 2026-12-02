# Formalization Notes: `phasor-beamforming-barriers`

## Lean Module

- **Source:** [`formal/Formal/Physics/PhasorArray.lean`](../../formal/Formal/Physics/PhasorArray.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Physics.PhasorArray.coherent_m2_snr_gain` | Exact $M$-fold coherent array SNR gain over single-element SNR. |
| `Formal.Physics.PhasorArray.ula_dirichlet_pattern` | Exact ULA Dirichlet beampattern identity, mainlobe peak $M^2$, and exact first null at $\psi = 2\pi / M$. |
| `Formal.Physics.PhasorArray.grating_lobe_nyquist` | Exact spatial Nyquist threshold $d \le \lambda / 2$ preventing grating lobes and constructive alias pair for $d > \lambda / 2$. |
| `Formal.Physics.PhasorArray.phase_error_gain_loss` | Coherent array sum floor $M(1 - \Delta^2/2) \le M\cos\Delta \le \sum_m \cos\phi_m$ under bounded phase error. |
| `Formal.Physics.PhasorArray.cauchy_schwarz_beam_opt` | Global optimality of matched-filter beamforming weights $w = a$. |

## Reproducibility

```sh
cd formal && lake build Formal.Physics.PhasorArray FormalTests.Axioms
python3 -m scripts.verify phasor-beamforming-barriers
python3 -m unittest tests/test_phasor_array.py -v
```
