# Structured State-Space Recurrence Stability, BIBO Gain, Memory Horizon, and Rank Bottlenecks

## Problem Statement

Establish five exact discrete-time structured state-space-model (SSM) stability and capacity theorems:

1. **ZOH Unconditional Stability vs. Forward Euler Instability.** For continuous decay $\lambda > 0$ and step $\Delta > 0$, Zero-Order Hold $\bar a = e^{-\lambda\Delta}$ lies strictly in $(0, 1)$, whereas Forward Euler $1 - \lambda\Delta$ destabilizes ($|1 - \lambda\Delta| \ge 1$) whenever $\lambda\Delta \ge 2$.
2. **Bilinear (Tustin) Unconditional A-Stability.** For every $\lambda > 0$ and $\Delta > 0$, $|(1 - \lambda\Delta/2)/(1 + \lambda\Delta/2)| < 1$.
3. **Exact Impulse-Response $L^1$ BIBO Gain Envelope.** For $h_{t+1} = a h_t + b u_t$ with $|a| < 1$ and $|u_t| \le U$, $|h_T| \le |a|^T |h_0| + |b| U (1 - |a|^T)/(1 - |a|) \le |a|^T |h_0| + |b| U/(1 - |a|)$.
4. **Exponential Memory-Horizon Decay Ceiling.** For decay $a \in (0, 1)$ and retention threshold $\varepsilon \in (0, 1)$, $a^L \ge \varepsilon$ caps horizon at $L \le \ln(1/\varepsilon)/\ln(1/a) \le \ln(1/\varepsilon)/(1 - a)$.
5. **Fixed-Width Linear State Recall Bottleneck.** Retaining $N \le L$ of $L$ unit-energy orthonormal input modes incurs exact squared recall error $L - N$.

## Literature Context

- A. Gu, K. Goel, and C. Ré (2022), *Efficiently Modeling Long Sequences with Structured State Spaces*, <https://arxiv.org/abs/2111.00396>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [SSMStability.lean](../../formal/Formal/Physics/SSMStability.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [ssm_stability.py](../../solved/ssm_stability.py); tests: [test_ssm_stability.py](../../tests/test_ssm_stability.py).
