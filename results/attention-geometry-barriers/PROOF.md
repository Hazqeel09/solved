# Attention Window Truncation, Softmax Lipschitz Stability, Dobrushin Rank Collapse, and Linear-Attention Rank Walls

## 1. Statement of the Problem

Sequence-modeling attention mechanisms face four structural barriers governing context truncation, logit stability, depth-induced rank collapse, and kernelized/pruned approximations. We prove five exact non-asymptotic results:

1. **Sliding-Window Truncation Exact TV & Output Error:** For a probability distribution $p$ over tokens split into window $W$ (mass $1 - \varepsilon > 0$) and tail $W^c$ (mass $\varepsilon$), renormalizing onto $W$ produces $q_j = p_j / (1 - \varepsilon)$ on $W$ and $0$ on $W^c$. The exact total variation distance is $\frac{1}{2}\sum_j |p_j - q_j| = \varepsilon$, and for any value vectors with $\|v_j\| \le M$ (or pairwise diameter $D$), the renormalized attention output error obeys
   $$\Bigl\|\sum_j p_j v_j - \sum_j q_j v_j\Bigr\| \le 2\varepsilon M, \qquad \Bigl\|\sum_j p_j v_j - \sum_j q_j v_j\Bigr\| \le \varepsilon D.$$
2. **Softmax Shift Invariance & Log-Sum-Exp 1-Lipschitz Sandwich:** For any logits $z \in \mathbb{R}^n$ ($n \ge 1$) and shift $c \in \mathbb{R}$, $\mathrm{softmax}(z + c\mathbf{1}) = \mathrm{softmax}(z)$, the log-sum-exp satisfies $\max_j z_j \le \mathrm{LSE}(z) \le \max_j z_j + \ln n$, and $\mathrm{LSE}$ is globally $1$-Lipschitz in $\ell_\infty$: $|\mathrm{LSE}(z) - \mathrm{LSE}(w)| \le \|z - w\|_\infty$.
3. **Dobrushin / Dong–Cordonnier–Loukas Attention Diameter Contraction:** For any row-stochastic attention matrix $A$ and token values with pairwise diameter $\max_{a,b} \|v_a - v_b\| \le D$, every pair of output rows $(i_1, i_2)$ with overlap $\delta = \sum_j \min(A_{i_1 j}, A_{i_2 j}) \in [0, 1]$ satisfies
   $$\Bigl\|\sum_j A_{i_1 j} v_j - \sum_j A_{i_2 j} v_j\Bigr\| \le (1 - \delta) D.$$
   Iterated without skip connections, pairwise token diameter contracts geometrically toward zero (rank collapse).
4. **Linear-Attention Kernel Feature-Dimension Rank Wall:** Any kernelized attention operator $M = \Phi_Q \Phi_K^\top \in \mathbb{R}^{n \times n}$ with feature dimension $r$ satisfies $\mathrm{rank}(M) \le r$. Consequently, whenever $r < n$, no kernel feature map can represent the $n \times n$ identity (exact associative copy/recall) matrix, and its Frobenius error against $I_n$ obeys the sharp Eckart–Young–Mirsky floor $\|I_n - M\|_F^2 \ge n - r$ (using the rank-$r$ orthogonal projection ceiling).
5. **Multi-Head Output Pruning Error Bound:** For a multi-head output $y = \sum_{h=1}^H O_h$ where a subset $S$ of heads is dropped, the output perturbation satisfies $\|y - y_{\mathrm{kept}}\| \le \sum_{h \in S} \|O_h\|$, and if heads are orthogonally decomposed ($\langle O_h, O_{h'}\rangle = 0$ for $h \ne h'$), the exact squared error is $\|y - y_{\mathrm{kept}}\|^2 = \sum_{h \in S} \|O_h\|^2$.

## 2. Proofs

Theorem 1 computes $|q_j - p_j| = \frac{\varepsilon}{1-\varepsilon} p_j$ on $W$ and $p_j$ on $W^c$, summing to $2\varepsilon$; rewriting $\sum_j (p_j - q_j) v_j = \sum_{a \in W^c} \sum_{b \in W} \frac{p_a p_b}{1-\varepsilon}(v_a - v_b)$ immediately yields the sharper $\varepsilon D$ diameter bound. Theorem 2 factors $e^c$ out of $\sum_j e^{z_j + c}$ and bounds $e^{z_j} \le e^{\|z-w\|_\infty} e^{w_j}$ symmetrically. Theorem 3 splits $A_{i_1 j} - A_{i_2 j} = \mathrm{pos}_j - \mathrm{neg}_j$ with $\sum \mathrm{pos} = \sum \mathrm{neg} = 1 - \delta$ and writes the difference as a coupling average $\frac{1}{1-\delta}\sum_{a,b} \mathrm{pos}_a \mathrm{neg}_b (v_a - v_b)$ (and trivially $0$ when $\delta = 1$). Theorem 4 bounds $\mathrm{rank}(\Phi_Q \Phi_K^\top) \le \mathrm{rank}(\Phi_Q) \le r$ and proves $\|I_n - M\|_F^2 \ge n - r$ via an orthonormal basis of $\ker(M^\top)$ (dimension $\ge n - r$), where every unit vector $u \in \ker(M^\top)$ contributes $\|(I_n - M)^\top u\|^2 = \|u\|^2 = 1$. Theorem 5 applies the triangle inequality and Pythagorean orthogonality.

## 3. Literature Context

Doubly exponential rank collapse of pure self-attention networks without residual connections was proved by Dong, Cordonnier, and Loukas (2021, *ICML 2021*, [https://arxiv.org/abs/2103.03404](https://arxiv.org/abs/2103.03404)). Kernelized linear attention was introduced by Katharopoulos et al. (2020, *ICML 2020*, [https://arxiv.org/abs/2006.16236](https://arxiv.org/abs/2006.16236)).
