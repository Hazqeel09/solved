# MSA Covariation, Partial Correlation, and Precision-Matrix Barriers

## Problem and Prior Work

Direct coupling analysis and Gaussian graphical modeling separate direct pairwise interactions from transitive chains in multiple sequence alignments (Morcos et al. 2011, [doi:10.1073/pnas.1111471108](https://doi.org/10.1073/pnas.1111471108)). Redundant sequence sampling reduces effective sample depth $N_{\mathrm{eff}}$, while marginal correlations propagate along indirect paths $1 - 2 - 3$.

## Main Theorems

1. **Cluster-Reweighted Effective Depth Bounds**: For any nonempty finite index set $\iota$ with cluster sizes $1 \le m_i \le M$,
   $$\frac{|\iota|}{M} \le N_{\mathrm{eff}} = \sum_{i \in \iota} \frac{1}{m_i} \le |\iota|,$$
   with equality $N_{\mathrm{eff}} = |\iota|/M$ whenever all clusters have size $M$.
2. **Three-Node Markov Transitivity vs. Zero Partial Correlation**: For $|\rho_{12}|, |\rho_{23}| < 1$ and $\rho_{13} = \rho_{12}\rho_{23}$, the marginal correlation $|\rho_{13}| > 0$ whenever $\rho_{12},\rho_{23} \neq 0$, whereas the exact partial correlation
   $$\rho_{13 \mid 2} = \frac{\rho_{13} - \rho_{12}\rho_{23}}{\sqrt{(1 - \rho_{12}^2)(1 - \rho_{23}^2)}} = 0.$$
3. **2x2 Schur-Complement Precision Identity**: For $\rho^2 < 1$, the inverse of $\Sigma = \begin{pmatrix}1 & \rho \\ \rho & 1\end{pmatrix}$ is $\Theta = \frac{1}{1-\rho^2}\begin{pmatrix}1 & -\rho \\ -\rho & 1\end{pmatrix}$, satisfying $\Theta_{12}/\Theta_{11} = -\rho$ and diagonal precision inflation $\Theta_{11} \ge 1$.
4. **Finite-Sample Correlation Variance Floor**: For $|\rho| < 1$ and $N > 0$, $v(\rho, N) = (1 - \rho^2)^2 / N$ is strictly positive, strictly decreasing in $N$, and obeys $v(\rho, N) \le \varepsilon \iff N \ge (1 - \rho^2)^2 / \varepsilon$.
5. **Transitive False-Positive PPV Decay**: Adding $F_{\mathrm{tr}} > 0$ transitive false positives to $T > 0$ true contacts and $F_0 \ge 0$ background false positives strictly lowers positive predictive value by exact factor $\mathrm{PPV}_{\mathrm{direct}} / \mathrm{PPV}_{\mathrm{full}} = 1 + F_{\mathrm{tr}} / (T + F_0)$.

## Verification

Formalized in [MSACovariation.lean](../../formal/Formal/Stats/MSACovariation.lean) and tested against exact rational and floating-point oracles in [msa_covariation.py](../../solved/msa_covariation.py) and [test_msa_covariation.py](../../tests/test_msa_covariation.py).
