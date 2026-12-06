# Robertson and Schrodinger uncertainty, no-cloning, a Heisenberg-scaling bound on phase QFI, and classical Fuchs-van de Graaf

## Setting

`E` is a complex inner product space (inner product conjugate-linear in the first slot). Operators `A, B` are linear maps defined on all of `E`; unbounded observables are covered only by taking `E` to be a common invariant domain, and self-adjoint operators on their natural domains are not treated. For a linear map `T : E -> E` and `psi in E`: `<T>_psi = Re <psi, T psi>` and `Var_psi(T) = || T psi - <T>_psi psi ||^2`. A map `T` is *symmetric* (Hermitian) if `<T x, y> = <x, T y>`. For `E = C^n` with the Euclidean inner product, Hermitian matrices act via `Matrix.toEuclideanLin`.

For the QFI bound: `N`-qubit computational strings `s : Fin N -> Bool`, `J_z` diagonal with eigenvalue `j(s) = sum_i (+1/2 if s_i = false else -1/2)`. For a probability vector `p` on strings (the computational-basis law of a pure state), `F_Q(p) := 4 Var_p(j)`. *Modelling assumption:* `F_Q = 4 Var(J)` is the standard identity for the phase encoding `exp(-i phi J)|psi>` of a pure state (Braunstein and Caves 1994); here it is the definition. The quantum Cramer-Rao bound `Var(phi_hat) >= 1/(nu F_Q)` is cited, not formalized.

Classical Fuchs-van de Graaf: probability vectors `p, q` on a finite set, `sF = sum sqrt(p_i q_i)`, `TV = (1/2) sum |p_i - q_i|`.

## Results

1. (Schrodinger 1930.) `A, B` symmetric, `||psi|| = 1`: `|<A psi, B psi> - <A><B>|^2 <= Var(A) Var(B)`. `schrodinger_uncertainty`.
2. (Robertson 1929.) Same hypotheses: `|<psi, (AB - BA) psi>|^2 / 4 <= Var(A) Var(B)`. `robertson_uncertainty`; matrix form for Hermitian `A, B` on `C^n`: `robertson_matrix`.
3. (Wootters and Zurek 1982; Dieks 1982.) Let `E` contain two orthonormal vectors, `e` a unit vector of an ancilla space `A`, `B` any complex inner product space. There is no linear map `U : E (x) A -> E (x) (E (x) B)` preserving inner products, with a map `chi : E -> B`, such that `U(psi (x) e) = psi (x) psi (x) chi(psi)` for every unit `psi`. `no_cloning` (key step `cloner_overlap`: `<psi,phi> = <psi,phi>^2 <chi psi, chi phi>`).
4. (Variance-range bound; it follows from the sharper Bhatia-Davis inequality `Var <= (M-mu)(mu-m)`, Bhatia and Davis 2000.) A probability vector `p` and real values `d_i in [m,M]`: `Var_p(d) <= (M-m)^2/4`. `variance_le_quarter_range`.
5. (Heisenberg scaling of the phase QFI.) For every probability vector `p` on `N`-qubit strings, `F_Q(p) <= N^2`; for `N >= 1` the GHZ law (`1/2` on all-false and all-true) is a probability vector with `F_Q = N^2`. `qfi_le_sq`, `ghz_qfi_attains`.
6. (Fuchs and van de Graaf 1999, classical case.) `1 - sF <= TV`, `TV^2 <= 1 - sF^2`, `TV <= sqrt(1 - sF^2)`. `fuchs_van_de_graaf_classical`.
7. (Elementary arithmetic.) `p in (0,1)`, `d >= 2`, `1/d < F`: `1/d < (1-p)F + p/d < F`. `affine_fidelity_contraction`.

## Proofs

(1) Put `u = A psi - a psi`, `v = B psi - b psi` with `a = <A>`, `b = <B>`. Symmetry makes `<psi, A psi>` real, so `<u,v> = <A psi, B psi> - ab`. Cauchy-Schwarz gives `|<u,v>|^2 <= ||u||^2 ||v||^2`.

(2) With `z = <u,v>`: `<psi, A B psi> = <A psi, B psi>` and `<psi, B A psi> = <B psi, A psi> = conj <A psi, B psi>`, hence `<psi, [A,B] psi> = z - conj z`, and `|z - conj z| <= 2|z|`. So `|<[A,B]>|^2/4 <= |z|^2 <= Var A Var B` by (1). (Robertson 1929, Phys. Rev. 34, 163; Schrodinger 1930.)

(3) Inner-product preservation on product vectors with `<psi (x) psi (x) chi psi, phi (x) phi (x) chi phi> = <psi,phi>^2 <chi psi, chi phi>` (Mathlib `TensorProduct.inner_tmul`) and `<psi (x) e, phi (x) e> = <psi,phi>` gives `c = c^2 k` with `c = <psi,phi>`, `k = <chi psi, chi phi>`. Taking `psi = phi` forces `||chi psi|| = 1`, so `|k| <= 1`, hence `|c| <= |c|^2`. For orthonormal `x, y`, `psi = x`, `phi = (3/5)x + (4/5)y` is a unit vector with `c = 3/5`, and `3/5 <= 9/25` is false. (Wootters-Zurek, Nature 299, 802.)

(4) Let `c = (M+m)/2`, `mu` the mean. `sum p (d-c)^2 = Var + (mu-c)^2` and `(d_i - c)^2 <= ((M-m)/2)^2`, so `Var <= ((M-m)/2)^2`.

(5) `j(s) in [-N/2, N/2]`; (4) gives `Var <= N^2/4`. For GHZ the mean is `0` and `j = +-N/2` with weight `1/2` each, so `Var = N^2/4`.

(6) `sum min(p_i,q_i) = 1 - TV` and `min <= sqrt(p q)` give `1 - TV <= sF`. Cauchy-Schwarz on `|p-q| = |sqrt p - sqrt q|(sqrt p + sqrt q)` gives `(2 TV)^2 <= (2-2sF)(2+2sF)`.

(7) `(1-p)F + p/d - 1/d = (1-p)(F - 1/d) > 0` and `F - ((1-p)F + p/d) = p(F - 1/d) > 0`.

## Novelty and prior work

`known`. (1)-(2): Robertson 1929, Schrodinger 1930. (3): Wootters-Zurek 1982, Dieks 1982; a prior Lean formalization exists: `no_cloning` in `QuantumInfo/Finite/Unitary.lean` of the Lean-QuantumInfo repository (https://github.com/Timeroot/Lean-QuantumInfo; by its statement, two states cloned by one unitary with overlap < 1 must be orthogonal). The version here is a separate Mathlib-only statement: it concerns all unit vectors of an inner product space with two orthonormal vectors, inner-product-preserving linear maps, and an arbitrary ancilla and junk system. (4): the variance-range bound, proved here directly; see Bhatia and Davis 2000. (5): Giovannetti, Lloyd and Maccone 2004 (Heisenberg limit), Braunstein-Caves 1994; the formal statement is an elementary consequence of (4). (6): Fuchs-van de Graaf 1999. Search record (2026-12-06): Crossref title checks; web search "Lean 4 Mathlib Robertson uncertainty / no-cloning"; grep of Mathlib and this repository for `robertson`, `no_cloning`, `landauer`: no Mathlib theorem found. The search may be incomplete. No novelty is claimed.

## Verification

Lean: `formal/Formal/Physics/QuantumBounds.lean`. Python (`solved/quantum_bounds.py`, `tests/test_quantum_bounds.py`): exact Gaussian-rational Hermitian matrices and exact unit vectors (inverse stereographic projection); variance computed two ways (`||(A-a)psi||^2` and `<A^2> - <A>^2`); the Schrodinger identity with covariance from the anticommutator; Pauli equality and strict cases; eigenstate and commuting edge cases; QFI by enumeration of all `2^N` strings (`N <= 10`: GHZ `N^2`, product state `N`); exact tensor-product overlap identity and the exact CNOT cloner (squared overlap `1/2` on `|+>`); classical TV by brute force over all events and interval arithmetic for `sF`; the affine formula against a matrix computation.

## Scope and limitations

* Not formalized: the quantum Cramer-Rao inequality, the identity `F_Q = 4 Var(J)`, general (non-diagonal) generators, a standard-quantum-limit bound over all product states (the tests only check that `|+>^N` has `F_Q = N` for `N <= 10`), quantum (noncommuting) Fuchs-van de Graaf, and the identification of the affine formula (7) with the fidelity of a depolarizing channel (it equals the overlap `<psi|rho'|psi>` of a depolarized state with a pure reference, which the tests check by matrix computation).
* Robertson's inequality is not claimed sharp in general. Equality for Pauli `X, Y` on real-amplitude qubit states appears only in the tests, not in Lean.
* The removed theorems `schrodinger_robertson` (complex Cauchy-Schwarz on scalars), `heisenberg_vs_sql` (`1/N < 1/sqrt N`) and `no_cloning_overlap` (`c = c^2`) stated arithmetic only.
