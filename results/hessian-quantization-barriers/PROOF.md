# Hessian-Weighted Post-Training Quantization, GPTQ Schur Compensation, and Bit-Allocation Floors

## Problem Statement

Establish five exact second-order post-training quantization and bit-allocation theorems:

1. **Diagonal Hessian Quantization Ceiling and $1/4$-per-Bit Law.** For $h_i \ge 0$ and $|\delta_i| \le s_i/2$, $\frac{1}{2}\sum h_i \delta_i^2 \le \frac{1}{8}\sum h_i s_i^2$, shrinking by exact factor $1/4$ when every step halves.
2. **Exact 2-Variable GPTQ / OBQ Schur-Complement Compensation.** For a positive-definite $2 \times 2$ Hessian ($h_{22} > 0, h_{12}^2 < h_{11} h_{22}$) and fixed error $\delta_1$, optimal compensation $\delta_2^* = -(h_{12}/h_{22})\delta_1$ achieves unique minimum loss $\frac{1}{2}(h_{11} - h_{12}^2/h_{22})\delta_1^2 \le \frac{1}{2} h_{11}\delta_1^2$, strictly smaller whenever $h_{12}\delta_1 \ne 0$.
3. **Optimal Layer Bit-Allocation AM–GM Water-Filling Floor.** For $d \ge 1$ layers with distortions $D_i \ge 0$, $d(\prod_i D_i)^{1/d} \le \sum_i D_i$.
4. **Outlier Dynamic-Range Squared MSE Inflation Wall.** Quantizing a tensor with outlier magnitude $M > \sigma > 0$ on a uniform $Q$-level grid inflates bulk step by $M/\sigma$ and squared error by $(M/\sigma)^2 > 1$.
5. **Group-Wise Quantization Variance Reduction.** Partitioning into groups with maxima $0 \le M_g \le M_{\mathrm{glob}}$ strictly reduces worst-case MSE whenever any positively weighted group has $M_g < M_{\mathrm{glob}}$.

## Literature Context

- E. Frantar, S. Ashkboos, T. Hoefler, and D. Alistarh (2023), *GPTQ: Accurate Post-Training Quantization for Generative Pre-trained Transformers*, <https://arxiv.org/abs/2210.17323>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [HessianQuant.lean](../../formal/Formal/Stats/HessianQuant.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [hessian_quant.py](../../solved/hessian_quant.py); tests: [test_hessian_quant.py](../../tests/test_hessian_quant.py).
