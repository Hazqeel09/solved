# Formalization Notes: Walsh–Hadamard Epistasis and Spectral Ruggedness Barriers

All five theorems in [`PROOF.md`](PROOF.md) are formalized completely in Lean 4.34.1 / Mathlib with zero `sorry`, `admit`, or custom axioms in [`formal/Formal/Biophysics/Epistasis.lean`](../../formal/Formal/Biophysics/Epistasis.lean):

| Theorem | Lean declaration | Key content |
| --- | --- | --- |
| 18.1 | `Formal.Biophysics.Epistasis.walsh_parseval_additive_floor` | Exact Walsh–Hadamard orthonormality, Fourier inversion, Parseval identity, and exact additive-model `L^2` approximation floor `V_epi(f)` with unique attainment |
| 18.2 | `Formal.Biophysics.Epistasis.wt_vs_bg_epistasis_penalty` | Exact wild-type single-mutant extrapolation `L^2` error decomposition and quadratic `k^2 - k + 2` amplification on pure `k`-way parity interactions |
| 18.3 | `Formal.Biophysics.Epistasis.spectral_dirichlet_epi_gap` | Exact Dirichlet edge energy `E(f) = ∑ |S| f̂(S)^2` and sharp two-sided epistatic-variance sandwich `V_epi ≤ E - V ≤ (L - 1) V_epi` |
| 18.4 | `Formal.Biophysics.Epistasis.dirichlet_sign_epistasis_cert` | Per-locus `I_i ≤ (M_i/2)|f̂({i})|` and global `E(f) ≤ (M/2) ∑ |f̂({i})| ≤ (M√L/2)√V_add` spectral sign-epistasis impossibility certificates |
| 18.5 | `Formal.Biophysics.Epistasis.multipeak_sign_epistasis` | Quantitative Hamming multi-peak sign-epistasis theorem on `{0, 1}^L` and exact 2-locus antipodal reciprocal sign-epistasis characterization |

All declarations are registered in [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) and audited to depend only on `[propext, Classical.choice, Quot.sound]`.
