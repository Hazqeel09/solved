# Compositional Weight-Perturbation Propagation, Schur Spectral Bounds, and Quantization

## 1. Statement of the Problem

Certifying the behavioral effect of localized weight edits, finite-precision quantization, or width expansion in layered affine-nonlinear networks requires exact, composable error envelopes. We establish five exact perturbation and invariance results:

1. **Schur / Hölder Spectral-Norm Certificate:** For every real $m \times n$ matrix $A$ and vector $x \in \mathbb{R}^n$,
   $$\|A x\|_2^2 \le \|A\|_1 \|A\|_\infty \|x\|_2^2,$$
   where $\|A\|_1 = \max_j \sum_i |A_{ij}|$ and $\|A\|_\infty = \max_i \sum_j |A_{ij}|$. Because both norms are finite sums of absolute entries, $\|A\|_2 \le \sqrt{\|A\|_1 \|A\|_\infty}$ is computable in exact rational arithmetic over dyadic stored weights.
2. **Single-Layer Affine + ReLU Perturbation Bound:** For perturbed weights $(W', b')$, baseline weights $(W, b)$, inputs $x', x \in \mathbb{R}^n$, and spectral bounds $\|W' v\|_2 \le L_{W'} \|v\|_2$, $\|(W' - W) v\|_2 \le L_\Delta \|v\|_2$,
   $$\|\mathrm{ReLU}(W' x' + b') - \mathrm{ReLU}(W x + b)\|_2 \le L_{W'} \|x' - x\|_2 + L_\Delta \|x\|_2 + \|b' - b\|_2.$$
3. **Depth-$N$ Compositional Perturbation Telescoping & Residual Amplification:** Any error sequence with $e_0 = 0$ and $e_{k+1} \le L_k e_k + \varepsilon_k$ ($L_k \ge 0$) obeys
   $$e_N \le \sum_{\ell=0}^{N-1} \varepsilon_\ell \prod_{j=\ell+1}^{N-1} L_j,$$
   and for residual layers $L_j = 1 + \alpha_j$ ($\alpha_j \ge 0$), $\prod_{j=0}^{N-1} (1 + \alpha_j) \le \exp\!\left(\sum_{j=0}^{N-1} \alpha_j\right)$.
4. **Uniform Quantization Ceilings & Exact Function-Preserving Widening:** If every entry of $\Delta W \in \mathbb{R}^{m \times n}$ obeys $|\Delta W_{ij}| \le \Delta / 2$ ($\Delta \ge 0$), then $\|\Delta W\|_F^2 \le \frac{mn\Delta^2}{4}$ and $\|\Delta W\|_1 \|\Delta W\|_\infty \le \frac{mn\Delta^2}{4}$. Furthermore, replicating a neuron $k \ge 1$ times with outgoing weight scaled by $1/k$ preserves $\sum_{r=1}^k (u/k)\sigma(h) = u\sigma(h)$ identically for every activation $\sigma$.
5. **Discrete Argmax Margin Stability & Sharpness:** If $z_{y^*} - z_j > 2\delta$ for all $j \ne y^*$ and $\|\tilde{z} - z\|_\infty \le \delta$, then $\tilde{z}_{y^*} > \tilde{z}_j$ for all $j \ne y^*$. Conversely, at margin $2\delta$ (logits $(2\delta, 0)$), an $\ell_\infty$ perturbation of size $\delta$ yields $(\delta, \delta)$ and destroys the strict argmax.

## 2. Proofs

For Theorem 1, Cauchy–Schwarz on each row gives $(Ax)_i^2 \le (\sum_j |A_{ij}|)(\sum_j |A_{ij}| x_j^2) \le \|A\|_\infty \sum_j |A_{ij}| x_j^2$; summing over $i$ and swapping sums yields $\|Ax\|_2^2 \le \|A\|_\infty \sum_j (\sum_i |A_{ij}|) x_j^2 \le \|A\|_\infty \|A\|_1 \|x\|_2^2$. For Theorem 2, coordinatewise 1-Lipschitzness of $\max(0, \cdot)$ reduces the error to $\|(W' x' + b') - (W x + b)\|_2$, to which we apply the triangle inequality on the algebraic split $W'(x' - x) + (W' - W)x + (b' - b)$. Theorem 3 follows by induction on $N$ together with $1 + \alpha \le e^\alpha$. Theorem 4 bounds row sums by $n\Delta/2$, column sums by $m\Delta/2$, and entry squares by $\Delta^2/4$, while widening is exact rational cancellation $k \cdot (u/k) = u$. Theorem 5 follows directly from $\tilde{z}_{y^*} \ge z_{y^*} - \delta$ and $\tilde{z}_j \le z_j + \delta$.

## 3. Literature Context

The matrix norm bound $\|A\|_2 \le \sqrt{\|A\|_1 \|A\|_\infty}$ is classical (Horn & Johnson 2012, *Matrix Analysis*, 2nd ed., [doi:10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411)). Compositional spectral perturbation bounds for deep networks appear in Bartlett, Foster, and Telgarsky (2017, *NeurIPS* 30, [https://arxiv.org/abs/1706.08498](https://arxiv.org/abs/1706.08498)), and function-preserving neuron-replication widening (Net2WiderNet) in Chen, Goodfellow, and Shlens (2016, *ICLR 2016*, [https://arxiv.org/abs/1511.05641](https://arxiv.org/abs/1511.05641)).
