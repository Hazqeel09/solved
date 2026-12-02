# Low-Rank Adapter Subspace Merging, Task-Vector Orthogonality, and Sign-Conflict Loss

## Problem Statement

Establish five exact linear-algebraic and inner-product-space laws for low-rank parameter adaptation and multi-task model merging:

1. **Low-Rank Adapter Parameter Compression Threshold.** For positive matrix dimensions $m, n$ and rank $r$, a rank-$r$ factorization $B A$ ($B \in \mathbb{R}^{m \times r}, A \in \mathbb{R}^{r \times n}$) uses strictly fewer parameters than a dense matrix if and only if $r < \frac{m n}{m + n}$, with exact parameter ratio $r(m + n)/(m n) = r(1/m + 1/n)$.
2. **Multi-Task Vector Interference Decomposition.** For $K$ task vectors $\Delta_1, \dots, \Delta_K$ in any real inner product space,
   $$\left\|\sum_{i=1}^K \Delta_i\right\|^2 = \sum_{i=1}^K \|\Delta_i\|^2 + \sum_{i \ne j} \langle \Delta_i, \Delta_j\rangle,$$
   decoupling into exact Pythagorean additivity $\|\sum_i \Delta_i\|^2 = \sum_i \|\Delta_i\|^2$ whenever the task vectors are pairwise orthogonal.
3. **Disjoint-Subspace Zero-Interference Merging.** If linear adapters $\Delta_1, \Delta_2 : E \to_{\mathbb{R}} F$ annihilate each other's evaluation subspaces ($\Delta_2 x = 0$ and $\Delta_1 y = 0$), the merged operator $W + \Delta_1 + \Delta_2$ simultaneously reproduces $(W + \Delta_1) x$ and $(W + \Delta_2) y$ with exact zero interference.
4. **SVD Truncation Spectral-vs-Frobenius Envelope.** For sorted nonnegative singular values $\sigma_0 \ge \sigma_1 \ge \dots \ge \sigma_{d-1} \ge 0$ truncated at rank $r < d$, the squared Frobenius tail $T = \sum_{i=r}^{d-1} \sigma_i^2$ satisfies the sharp two-sided envelope
   $$\sigma_r^2 \le T \le (d - r)\,\sigma_r^2.$$
5. **Sign-Conflict Averaging Cancellation Energy Loss.** Averaging two opposite-sign scalar updates $\delta_1 > 0$ and $\delta_2 < 0$ suffers exact cancellation energy loss
   $$\frac{\delta_1^2 + \delta_2^2}{2} - \left(\frac{\delta_1 + \delta_2}{2}\right)^2 = \frac{(\delta_1 - \delta_2)^2}{4} > 0$$
   and strict magnitude attenuation $\bigl|(\delta_1 + \delta_2)/2\bigr| < \max(|\delta_1|, |\delta_2|)$.

## Proof Summary

- **Theorem 1.** Multiply/divide by $m + n > 0$ and $m n > 0$.
- **Theorem 2.** Expand $\|\sum_i \Delta_i\|^2 = \langle \sum_i \Delta_i, \sum_j \Delta_j\rangle$ via bilinearity and split diagonal ($i = j$) from off-diagonal ($i \ne j$) sums.
- **Theorem 3.** Immediate by linearity of $W + \Delta_1 + \Delta_2$.
- **Theorem 4.** The single index $i = r$ gives $\sigma_r^2 \le T$; monotonicity $0 \le \sigma_i \le \sigma_r$ for all $i \in \{r, \dots, d-1\}$ and the cardinality bijection $|\{i \in \mathrm{Fin}\ d : r \le i\}| = d - r$ yield $T \le (d - r)\sigma_r^2$.
- **Theorem 5.** Direct polynomial identity gives $(\delta_1^2 + \delta_2^2)/2 - ((\delta_1 + \delta_2)/2)^2 = (\delta_1 - \delta_2)^2 / 4 > 0$; since $\delta_1 > 0 > \delta_2$, $-2\max(\delta_1, -\delta_2) < \delta_1 + \delta_2 < 2\max(\delta_1, -\delta_2)$.

## Literature Context

- E. J. Hu et al. (2021), *LoRA: Low-Rank Adaptation of Large Language Models*, <https://arxiv.org/abs/2106.09685>.
- G. Ilharco et al. (2023), *Editing Models with Task Arithmetic*, ICLR 2023.
- P. Yadav et al. (2023), *TIES-Merging: Resolving Interference When Merging Models*, NeurIPS 2023.

## Verification

- Lean 4.34.1 / Mathlib formalization: [LoRAMerge.lean](../../formal/Formal/Stats/LoRAMerge.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Exact rational oracle: [lora_merge.py](../../solved/lora_merge.py); tests: [test_lora_merge.py](../../tests/test_lora_merge.py).
