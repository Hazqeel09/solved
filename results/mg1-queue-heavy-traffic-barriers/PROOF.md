# Little's Law, Pollaczek-Khinchine M/G/1 Waiting Times, and Heavy-Traffic Walls

## Problem and Prior Work

Queueing stability and mean occupancy (Little 1961, [doi:10.1287/opre.9.3.383](https://doi.org/10.1287/opre.9.3.383)) and heavy-traffic variability scaling (Kingman 1961, [doi:10.1017/S0305004100036094](https://doi.org/10.1017/S0305004100036094)) quantify exact latency blow-up as utilization $\rho \to 1^-$.

## Main Theorems

1. **Little's Law & Stability**: $\rho = \lambda \mathbb{E}[S] < 1 \iff \lambda < 1/\mathbb{E}[S]$, and $L = \lambda W$ strictly increases in $W$.
2. **Pollaczek-Khinchine Exact $2\times$ M/D/1 vs. M/M/1 Dominance**: $W_q(0) = W_q(1)/2$ and $W_q(C_S^2)$ strictly increases with service variability $C_S^2$.
3. **Heavy-Traffic $1/(1 - \rho)$ Explosion**: Slack $1 - \rho \le \varepsilon$ forces $W_q \ge \rho \mathbb{E}[S](1 + C_S^2)/(2\varepsilon)$.
4. **Kingman G/G/1 Variability Monotonicity**: Kingman waiting time strictly increases in arrival variability $C_a^2$ and utilization $\rho \in (0, 1)$.
5. **Single-Queue Multi-Server Pooling**: Pooling $k > 1$ rate-$\mu$ queues into a unified rate-$k\mu$ server reduces waiting time by exact factor $k$.

## Verification

Formalized in [QueueTraffic.lean](../../formal/Formal/Stats/QueueTraffic.lean) and tested in [queue_traffic.py](../../solved/queue_traffic.py) and [test_queue_traffic.py](../../tests/test_queue_traffic.py).
