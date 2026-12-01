# Formalization Notes: `spectral-graph-barriers`

## Lean Module

- **Source:** [`formal/Formal/Geometry/SpectralGraph.lean`](../../formal/Formal/Geometry/SpectralGraph.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Geometry.SpectralGraph.laplacian_quadratic_psd` | Exact Laplacian quadratic identity $\mathcal{E}_w(x) = \frac{1}{2}\sum_{i,j} w_{ij}(x_i - x_j)^2 \ge 0$ and zero-energy characterization. |
| `Formal.Geometry.SpectralGraph.fiedler_cut_upper_bound` | Easy Cheeger cut indicator orthogonality, exact Rayleigh quotient $\mathrm{cut}(S)(1/\mathrm{vol}(S) + 1/\mathrm{vol}(S^c))$, and $2\phi(S)$ upper bound. |
| `Formal.Geometry.SpectralGraph.normalized_laplacian_le2` | Exact normalized Laplacian ceiling $\mathcal{E}_w(x) \le 2\sum_i d_i x_i^2$ with bipartite rigidity $x_i + x_j = 0$ on positive edges. |
| `Formal.Geometry.SpectralGraph.rayleigh_edge_monotone` | Monotonicity of Laplacian energy under nonnegative edge-weight increases. |
| `Formal.Geometry.SpectralGraph.cheeger_coarea_sweep` | Full Hard Cheeger inequality $\phi^2 / 2 \le \mathcal{E}_w(f) / (\sum_i d_i f_i^2)$ via discrete Abel coarea and Cauchy–Schwarz. |

## Reproducibility

```sh
cd formal && lake build Formal.Geometry.SpectralGraph FormalTests.Axioms
python3 -m scripts.verify spectral-graph-barriers
python3 -m unittest tests/test_spectral_graph.py -v
```
