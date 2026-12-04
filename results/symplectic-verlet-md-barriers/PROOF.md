# Symplectic Velocity-Verlet Conservation, Euler Energy Blow-Up, and Langevin FDT Balance

## Problem Statement

Establish five exact geometric-numerical-integration theorems for the harmonic oscillator and discrete Langevin thermostat:

1. **Explicit Forward Euler Energy Explosion.** $E(x + h v, v - h\omega^2 x) = (1 + \omega^2 h^2) E(x, v) > E(x, v)$ unconditionally for $\omega h \ne 0$.
2. **Velocity-Verlet Exact Symplectic Determinant.** The Velocity-Verlet propagator matrix has $\det M = 1$ identically for all $\omega, h \in \mathbb{R}$.
3. **Velocity-Verlet Exact Shadow-Hamiltonian Conservation.** The modified Hamiltonian $\tilde H(x, v) = \frac{1}{2} v^2 + \frac{1}{2}\omega^2(1 - \omega^2 h^2/4) x^2$ is conserved identically at every step.
4. **Sharp $\omega h < 2$ Stability Phase Transition.** Positive definiteness of $\tilde H$ and $|\mathrm{tr}\,M| < 2$ both hold if and only if $\omega h < 2$; $\mathrm{tr}\,M < -2$ iff $\omega h > 2$.
5. **Discrete Langevin Fluctuation–Dissipation Balance.** Stationary kinetic variance $\gamma^2 v_T + \sigma^2 = v_T$ holds iff $\sigma^2 = (1 - \gamma^2) v_T > 0$ ($|\gamma| < 1$).

## Literature Context

- E. Hairer, C. Lubich, and G. Wanner (2006), *Geometric Numerical Integration: Structure-Preserving Algorithms for Ordinary Differential Equations* (2nd ed.), Springer, <https://doi.org/10.1007/3-540-30666-8>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [SymplecticMD.lean](../../formal/Formal/Physics/SymplecticMD.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [symplectic_md.py](../../solved/symplectic_md.py); tests: [test_symplectic_md.py](../../tests/test_symplectic_md.py).
