# Null-Space Constrained Weight Editing, Minimum-Norm Rank-One Edits, and Capacity Walls

## 1. Statement of the Problem

Direct linear weight editing seeks to modify a model's response on new target keys while strictly preserving existing behavior on a set of protected inputs. We prove five exact algebraic theorems:

1. **Null-Space Projected Zero-Drift Identity:** If a linear projector $P$ satisfies $P x_i = 0$ on every protected input $x_i$, then any weight update $W' = W + \Delta \circ P$ satisfies $W' x_i = W x_i$ identically on every protected input.
2. **Minimum-Norm Rank-One Edit & Pythagorean Global Optimality:** In any real inner product space, minimizing $\|w' - w\|^2$ subject to $\langle w', k\rangle = v$ ($k \ne 0$) has unique global minimizer $w^* = w + \frac{v - \langle w, k\rangle}{\|k\|^2} k$, obeying $\|w' - w\|^2 = \|w^* - w\|^2 + \|w' - w^*\|^2$ for every feasible $w'$.
3. **Null-Space-Projected Rank-One Edit & Preservation Cost:** Decomposing $k = k_\parallel + k_\perp$ with $\langle k_\parallel, k_\perp\rangle = 0$ and $k_\perp \perp \operatorname{span}\{p_j\}$ ($k_\perp \ne 0$), setting $w^* = w + \frac{v - \langle w, k\rangle}{\|k_\perp\|^2} k_\perp$ simultaneously preserves $\langle w^*, p_j\rangle = \langle w, p_j\rangle$ for all $j$, attains $\langle w^*, k\rangle = v$, and incurs exact squared edit norm $(v - \langle w, k\rangle)^2 / \|k_\perp\|^2 \ge (v - \langle w, k\rangle)^2 / \|k\|^2$.
4. **Sequential Edit Cross-Interference & Orthogonality:** For sequential edits $w_1 = w + \alpha_1 u_1$, $w_2 = w_1 + \alpha_2 u_2$, key-$k_1$ drift equals $\alpha_2\langle u_2, k_1\rangle$ and total squared norm obeys $\|w_2 - w\|^2 = \alpha_1^2\|u_1\|^2 + \alpha_2^2\|u_2\|^2 + 2\alpha_1\alpha_2\langle u_1, u_2\rangle$.
5. **Linear Consistency Edit Capacity Impossibility Wall:** Whenever $k \in \operatorname{span}\{p_j\}$, every preservation-respecting weight $w'$ is forced to obey $\langle w', k\rangle = \langle w, k\rangle$, making any $v \ne \langle w, k\rangle$ strictly impossible.

## 2. Proofs

Theorems 1, 4, and 5 follow from linearity of inner products and linear operators. Theorems 2 and 3 expand $\|w' - w\|^2$ using orthogonality of $(w^* - w)$ to $(w' - w^*)$ and $\|k\|^2 = \|k_\parallel\|^2 + \|k_\perp\|^2$.

## 3. Literature Context

Rank-one linear associative weight editing (ROME) was introduced by Meng, Bau, Andonian, and Belinkov (2022, *NeurIPS 2022*, [https://arxiv.org/abs/2202.05262](https://arxiv.org/abs/2202.05262)).
