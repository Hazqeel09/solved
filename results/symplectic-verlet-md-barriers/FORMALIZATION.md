# Statement correspondence: `symplectic-verlet-md-barriers`

Module: [SymplecticMD.lean](../../formal/Formal/Physics/SymplecticMD.lean), namespace `Formal.Physics.SymplecticMD`. Toolchain: Lean 4.34.1 with Mathlib. Harmonic oscillator only.

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Formal.Physics.SymplecticMD.euler_energy_blowup` | `ω ≠ 0`, `h ≠ 0`: `mechEnergy ω (x+h v) (v−h ω² x) = (1+ω²h²) mechEnergy ω x v`, and strict growth when the energy is positive. |
| 1 | `Formal.Physics.SymplecticMD.euler_energy_iter` | `eulerIter` (`n` steps): energy `= (1+ω²h²)^n ·` initial energy, all real `ω h`. |
| 2 | `Formal.Physics.SymplecticMD.verlet_symplectic_det` | `c·c − h·d = 1` for all real `ω h`, with `c = 1−ω²h²/2`, `d = −ω² h (1−ω²h²/4)`. |
| 3 | `Formal.Physics.SymplecticMD.verletV_eq` | `verletV ω h x v = v − (h/2) ω² (x + verletX ω h x v)`. |
| 4 | `Formal.Physics.SymplecticMD.verlet_shadow_invar`, `Formal.Physics.SymplecticMD.verlet_shadow_iter` | `H̃` is unchanged by one step (all real `ω h x v`), and by `n` steps of `verletIter`. |
| 5 | `Formal.Physics.SymplecticMD.verlet_stab_cutoff` | `0<ω`, `0<h`: `0 < 1−ω²h²/4 ↔ ωh<2`; `|2−ω²h²| < 2 ↔ ωh<2`; `2−ω²h² < −2 ↔ 2<ωh`. |
| 6 | `Formal.Physics.SymplecticMD.verletIter_eigen` | an eigenvector `(x,v)` of one step with eigenvalue `lam` is mapped by `verletIter` (`n` steps) to `(lam^n x, lam^n v)`; together with the row below. |
| 6 | `Formal.Physics.SymplecticMD.verlet_unstable_eigen` | `0<ω`, `0<h`, `2<ωh`: `∃ lam, 1<|lam|` with `verletX ω h h (lam−c) = lam·h` and `verletV ω h h (lam−c) = lam·(lam−c)`, `c = 1−ω²h²/2`. |
| 7 | `Formal.Physics.SymplecticMD.langevin_fdt_balance` | `|γ|<1`, `0<vT`: `γ²vT+σ2 = vT ↔ σ2 = (1−γ²)vT`, and `0 < (1−γ²)vT`. |

## Modelling assumptions taken as hypotheses

* Result 7 is the fixed-point equation of the variance recursion `s ↦ γ² s + σ²`. That this recursion is the variance of `γ v + σ ξ` requires `ξ` independent of `v` with mean 0 and variance 1; this is an assumption stated in PROOF.md, not formalized.
* The dynamics is the linear oscillator `x'' = −ω² x`; the Verlet update is taken in the closed form `verletX`, `verletV` (with `verletV_eq` linking it to the force form).

## Not formalized

* Anything beyond the harmonic oscillator (general symplectic integrators, backward error analysis).
* Behaviour at `ωh = 2` (the Lean statements are strict inequalities); growth bounds for arbitrary initial conditions when `ωh > 2` (only an eigenvector is given).
* Stationary Gaussian distribution of the Ornstein–Uhlenbeck step; BAOAB splitting.

## Trust

Kernel-checked; no `sorry`, `admit`, `native_decide` or added axioms. The axiom audit is generated into `formal/FormalTests/Axioms.lean` by the integrator.
