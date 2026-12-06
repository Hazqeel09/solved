# Formalization notes: `bluff-drag-finite-disk-inflow`

- Module: [`formal/Formal/Physics/BluffDisk.lean`](../../formal/Formal/Physics/BluffDisk.lean). Namespace `Formal.Physics.BluffDisk`. Lean 4 / Mathlib as pinned in `formal/lean-toolchain`.

| PROOF.md result | Lean theorem | Content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Physics.BluffDisk.quadratic_drag_fall` | `m,g,ρ,Cd,A>0`: with `vt=√(2mg/(ρCdA))` and `v t = vt·(1-e^{-(2g/vt)t})/(1+e^{-(2g/vt)t})`: `0<vt`; `HasDerivAt v (g-ρCdA/(2m)·v t²) t` for all `t`; `v 0=0`; `|v t|<vt`; `StrictMono v`; `v → vt`; the only positive `w` with `g-ρCdA/(2m)w²=0` is `vt` |
| 1 | `Formal.Physics.BluffDisk.newton_term_velocity` | `½ρCdA vt²=mg`, `0<vt`, and strictly smaller `vt` for larger `Cd` |
| 2 | `Formal.Physics.BluffDisk.source_disc_axis_integral` | `0<z`, any real `R`: `∫ r in 0..R, r*z/√(r²+z²)³ = diskDecay R z` |
| 3 | `Formal.Physics.BluffDisk.finite_disk_decay` | `0<R`, `0≤z1<z2`: `0<f(R,z1)≤1`, `f(R,0)=1`, `f(R,z2)<f(R,z1)` |
| 3 | `Formal.Physics.BluffDisk.finite_disk_envelope` | `R,z>0`: `R²/(2(R²+z²)) < f < R²/(2z²)` |
| 4 | `Formal.Physics.BluffDisk.stokes_newton_force_crossover` | `μ,d,v,Cd>0`, `Re=ρvd/μ`, `FS=3πμdv`, `FN=½ρCd(πd²/4)v²`: `FS<FN ↔ 24/Cd<Re`, `FN=FS ↔ Re=24/Cd`, `FN<FS ↔ Re<24/Cd` |
| 5 | `Formal.Physics.BluffDisk.duct_tilt_aperture` | `A0>0`, `0<t1<t2≤π/2`: `0<A0 cos t1<A0`, `A0 cos t2<A0 cos t1` |

Helper lemmas used by this and by `rotor-inflow-capture-barriers`: `Formal.Physics.BluffDisk.hasDerivAt_axisRatio` (derivative `c²/√(c²+x²)³` of `x/√(c²+x²)`), `Formal.Physics.BluffDisk.tendsto_axisRatio` (limit 1 at infinity).

## Modelling assumptions taken as hypotheses

- Newton drag law and gravity define the fall ODE (written into the `HasDerivAt` conclusion).
- The source-disc kernel `r z/√(r²+z²)³` (point source, annulus weighting) is the integrand; its normalisation (profile 1 at the disc centre) is a modelling choice.
- Stokes and Newton drag force laws, in `stokes_newton_force_crossover`.
- `diskDecay` is a definition; its role is justified only by `source_disc_axis_integral`.

## Not formalized

- Uniqueness of the initial value problem for the fall ODE.
- The point-source velocity law; physical drag-coefficient models.
- Asymptotic tightness of the envelope constants (Python-checked only).

## Trust

Kernel-checked. Declared axioms are audited by the generated `formal/FormalTests/Axioms.lean`; the module adds no axioms and uses no `sorry`.
