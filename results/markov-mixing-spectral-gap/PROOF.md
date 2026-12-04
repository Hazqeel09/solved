# Markov Chain Spectral Mixing, L2-TV Cauchy-Schwarz Bridge, and Cheeger Bounds

## Problem and Prior Work

Convergence rates of reversible Markov chains connect spectral gap $\gamma = 1 - \lambda_*$ to total variation via $L^2(\pi)$ chi-square divergence and conductance (Sinclair 1992, [doi:10.1017/S0963548300000390](https://doi.org/10.1017/S0963548300000390)).

## Main Theorems

1. **Reversible $L^2(\pi)$ Spectral Contraction**: $e_{t+1} \le \lambda e_t$ ($\lambda \ge 0$) yields $e_t \le \lambda^t e_0 \le e^{-t(1 - \lambda)} e_0$.
2. **Cauchy-Schwarz TV-to-$\chi^2$ Bridge**: For positive stationary weights $\sum_i \pi_i = 1$, $(\sum_i |\mu_i - \pi_i|)^2 \le \sum_i \pi_i (\mu_i/\pi_i - 1)^2$.
3. **Spectral Mixing-Time Ceiling**: $e^{-t\gamma}/(2\sqrt{\pi_{\min}}) \le \varepsilon \iff t \ge \ln(1/(2\varepsilon\sqrt{\pi_{\min}}))/\gamma$.
4. **Two-State Lazy Spectral Gap**: For $p \in (0, 1/2]$, $\lambda_2 = 1 - 2p \in [0, 1)$ gives exact spectral gap $2p$ and one-step contraction factor $1 - 2p$.
5. **Cheeger Relaxation Sandwich**: Conductance bounds $\Phi^2/2 \le \gamma \le 2\Phi$ enforce $1/(2\Phi) \le 1/\gamma \le 2/\Phi^2$.

## Verification

Formalized in [MarkovMixing.lean](../../formal/Formal/Stats/MarkovMixing.lean) and tested in [markov_mixing.py](../../solved/markov_mixing.py) and [test_markov_mixing.py](../../tests/test_markov_mixing.py).
