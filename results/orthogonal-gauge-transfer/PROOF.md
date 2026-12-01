# Orthogonal Gauge Invariance, Scaled Procrustes Transport, GLU Morph Equivalence, and CKA Decoupling

## 1. Statement of the Problem

Representational alignment, computational invariance, and architecture-preserving weight transformations across neural models rely on orthogonal symmetries and inner-product geometry. We prove five exact algebraic results:

1. **RMSNorm Orthogonal Equivariance & Residual-Stream Gauge Invariance:** For any left-orthogonal matrix $Q \in \mathbb{R}^{d \times d}$ ($Q^\top Q = I$), any $\varepsilon \in \mathbb{R}$, and any residual block $y = W_{\mathrm{out}} f(W_{\mathrm{in}} \mathrm{RMSNorm}_\varepsilon(x))$, rotating coordinates satisfies $\|Q x\|_2^2 = \|x\|_2^2$, $\mathrm{RMSNorm}_\varepsilon(Q x) = Q\,\mathrm{RMSNorm}_\varepsilon(x)$, and the gauge-transformed weights $(W_{\mathrm{in}} Q^\top, Q W_{\mathrm{out}})$ yield exact output equivalence
   $$Q^\top (Q W_{\mathrm{out}}) f\bigl((W_{\mathrm{in}} Q^\top)\,\mathrm{RMSNorm}_\varepsilon(Q x)\bigr) = W_{\mathrm{out}} f\bigl(W_{\mathrm{in}}\,\mathrm{RMSNorm}_\varepsilon(x)\bigr)$$
   for every nonlinearity $f$.
2. **Exact Scaled Procrustes Global Optimal Scale & Pythagorean Excess:** In any real inner product space, for $u \ne 0$ and $y$, the unique globally optimal scalar $s^* = \langle u, y\rangle / \|u\|^2$ satisfies the exact Pythagorean identity
   $$\|s u - y\|^2 = \|s^* u - y\|^2 + (s - s^*)^2 \|u\|^2 \ge \|s^* u - y\|^2 \qquad (\forall s \in \mathbb{R}).$$
3. **$N$-Model Universe Cycle Consistency & Chained Transfer Triangle Bound:** If $N$ models align to a shared canonical space via orthogonal maps $\Omega_m$ ($\Omega_m^\top \Omega_m = \Omega_m \Omega_m^\top = I$), the induced pairwise transports $T_{m \to n} = \Omega_n \Omega_m^\top$ obey exact self-consistency $T_{m \to m} = I$ and cycle consistency $T_{b \to c} T_{a \to b} = T_{a \to c}$. Furthermore, for any $L$-Lipschitz map $T_{BC}$, chained transfer satisfies $\|T_{BC}(T_{AB} x_A) - x_C\| \le L \|T_{AB} x_A - x_B\| + \|T_{BC} x_B - x_C\|$.
4. **Exact FFN-to-GLU Architecture Morph Equivalence:** For a gated linear unit $\mathrm{GLU}(x) = W_{\mathrm{down}}\bigl(\phi(W_{\mathrm{gate}} x) \odot (W_{\mathrm{up}} x + b_{\mathrm{up}})\bigr)$, setting $W_{\mathrm{up}} = 0$ and $b_{\mathrm{up}} = \mathbf{1}$ makes the GLU layer identically equal to the standard two-layer feedforward network $W_{\mathrm{down}} \phi(W_{\mathrm{gate}} x)$ at every input $x$.
5. **Linear CKA Invariance vs. Direct-Transfer Decoupling:** Centered Kernel Alignment (CKA) is invariant under arbitrary positive isotropic scaling ($Y = c X$ with $c > 0$) and orthogonal rotation ($Y = Q X$), yet the exact direct-transfer MSE $\|c Q X - X\|_F^2$ grows unboundedly with $c$ (e.g., $(c - 1)^2 \|X\|_F^2$ when $Q = I$) and reaches $4\|X\|_F^2$ under sign flip $Q = -I$ while CKA remains identically $1$.

## 2. Proofs

Theorem 1 uses $(Q x)^\top (Q x) = x^\top (Q^\top Q) x = x^\top x$, linearity of $Q$, and matrix associativity $(W_{\mathrm{in}} Q^\top) Q = W_{\mathrm{in}}$, $Q^\top (Q W_{\mathrm{out}}) = W_{\mathrm{out}}$. Theorem 2 expands $\|t u - y\|^2 = t^2 \|u\|^2 - 2 t \langle u, y\rangle + \|y\|^2$ and completes the square at $s^* = \langle u, y\rangle / \|u\|^2$. Theorem 3 simplifies $\Omega_c \Omega_b^\top \Omega_b \Omega_a^\top = \Omega_c \Omega_a^\top$ and applies the triangle inequality together with the $L$-Lipschitz bound. Theorem 4 evaluates $0 \cdot x + 1 = 1$ coordinatewise in the Hadamard product. Theorem 5 computes the Frobenius inner products $\langle c^2 G, G\rangle_F / (\|c^2 G\|_F \|G\|_F) = 1$ directly while evaluating $\|c u - u\|^2 = (c - 1)^2 \|u\|^2$ and $\|-u - u\|^2 = 4\|u\|^2$.

## 3. Literature Context

Computational orthogonal invariance of RMSNorm-equipped residual networks was established in SliceGPT by Ashkboos et al. (2024, *ICLR 2024*, [https://arxiv.org/abs/2401.15024](https://arxiv.org/abs/2401.15024)). Linear CKA representational similarity and its scale/orthogonal invariances were analyzed by Kornblith et al. (2019, *ICML 2019*, [https://arxiv.org/abs/1905.00414](https://arxiv.org/abs/1905.00414)).
