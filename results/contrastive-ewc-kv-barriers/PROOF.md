# InfoNCE Mutual-Information Caps, Alignment-Uniformity, EWC Pareto, and KV-Cache Drift

## Problem and Prior Work

Contrastive representation learning (Oord, Li & Vinyals 2018, [doi:10.48550/arXiv.1807.03748](https://doi.org/10.48550/arXiv.1807.03748)), Fisher-quadratic continual learning (Kirkpatrick et al. 2017, [doi:10.1073/pnas.1611835114](https://doi.org/10.1073/pnas.1611835114)), and compressed-key attention mechanisms obey sharp information-theoretic and Hilbert-space bounds.

## Main Theorems

1. **InfoNCE $\ln K$ Ceiling**: $L = \ln\sum_{j < K} e^{s_j - s_{i_0}} \ge 0$, equals $\ln K$ on tied logits, and caps $\ln K - L \le \ln K$.
2. **Alignment-Uniformity Identity**: For unit embeddings $u, v$ and temperature $\tau > 0$, $-\langle u, v \rangle/\tau = (\|u - v\|^2 - 2)/(2\tau)$.
3. **EWC Fisher-Quadratic Pareto Floor**: $J(\theta) = \frac{h_2}{2}(\theta - \theta_2)^2 + \frac{F}{2}(\theta - \theta_1)^2$ is uniquely minimized at $\theta^* = (h_2\theta_2 + F\theta_1)/(h_2 + F)$ with irreducible floor $\frac{1}{2}\frac{h_2 F}{h_2 + F}(\theta_2 - \theta_1)^2$.
4. **KV-Cache Logit Drift Bound**: Key compression error $\|k - \hat k\| \le \varepsilon$ bounds scaled logit drift by $\|q\|\varepsilon/\sqrt{d}$.
5. **Attention-Sink Mass Floor**: If non-sink weights sum to $\le 1 - m$, the sink token absorbs at least mass $m$.

## Verification

Formalized in [ContrastiveInfo.lean](../../formal/Formal/Stats/ContrastiveInfo.lean) and tested in [contrastive_info.py](../../solved/contrastive_info.py) and [test_contrastive_info.py](../../tests/test_contrastive_info.py).
