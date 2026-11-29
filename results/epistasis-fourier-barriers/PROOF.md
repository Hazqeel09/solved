# Walsh–Hadamard Epistasis Barriers, Wild-Type Extrapolation Bias, and Spectral Ruggedness

## Problem Statement

On the Boolean genotype hypercube $Q_L = \{0, 1\}^L$ with spin characters $\chi_S(x) = \prod_{i \in S} (-1)^{x_i}$, normalized Walsh–Hadamard coefficients $\hat{f}(S) = 2^{-L}\sum_x f(x)\chi_S(x)$, locus influences $I_i(f) = \frac{1}{4 \cdot 2^L}\sum_x (f(\mathrm{flip}(x, i)) - f(x))^2$, and normalized Dirichlet edge energy $\mathcal{E}(f) = \sum_{i=1}^L I_i(f)$:

1. Establish exact Walsh–Hadamard orthonormality, Fourier inversion, Parseval identity, and the exact $L^2$ approximation floor for additive (non-epistatic) models.
2. Derive the **exact closed-form $L^2$ error decomposition of wild-type single-mutant additive extrapolation** $g_{\mathrm{WT}}(x) = f(0) + \sum_{i : x_i = 1} (f(e_i) - f(0))$ relative to background-averaged additive regression.
3. Establish the exact spectral Dirichlet edge energy identity $\mathcal{E}(f) = \sum_S |S|\hat{f}(S)^2$ and the sharp two-sided epistatic-variance sandwich $(\mathcal{E}(f) - V(f))/(L-1) \le V_{\mathrm{epi}}(f) \le \mathcal{E}(f) - V(f)$.
4. Prove **deterministic spectral-Dirichlet sign-epistasis impossibility certificates** bounding $I_i(f)$ and $\mathcal{E}(f)$ for sign-epistasis-free landscapes in terms of Hamming Lipschitz constants and first-order Fourier mass.
5. Prove the **quantitative Hamming strengthening of Poelwijk's multi-peak theorem** on $Q_L$ together with the exact 2-locus reciprocal sign-epistasis characterization.

## Literature Context and Novelty Boundaries

- Background-averaged Walsh–Hadamard epistasis and its relation to wild-type Taylor expansions were analyzed by Poelwijk, Krishna, and Ranganathan (*PLoS Comput. Biol.* **12** (2016), e1004771) and Park, Metzger, and Thornton (*Nat. Commun.* **15** (2024), 7953); sign epistasis as a necessary condition for multi-peaked landscapes was established by Poelwijk, Tănase-Nicola, Kiviet, and Tans (*J. Theor. Biol.* **272** (2011), 141–144).
- **What is genuinely new in this entry** (verified by literature search):
  1. **Theorem 18.2 (Exact Wild-Type Reference-Bias Penalty Identity):** Exact closed-form $L^2$ error decomposition
     $$\|f - g_{\mathrm{WT}}\|_2^2 = V_{\mathrm{epi}}(f) + \left(\sum_{|S| \ge 2}(|S| - 1)\hat{f}(S)\right)^2 + \sum_{i=1}^L\left(\sum_{|S| \ge 2,\, i \in S}\hat{f}(S)\right)^2,$$
     proving that on any pure $k$-way epistatic interaction $f = \chi_T$ ($|T| = k \ge 2$), single-mutant wild-type extrapolation suffers a **quadratic $(k^2 - k + 2)$-fold $L^2$ amplification** over optimal background-averaged additive regression.
  2. **Theorem 18.4 (Spectral-Dirichlet Sign-Epistasis Certificates):** Exact per-locus ceiling $I_i(f) \le \frac{M_i}{2}|\hat{f}(\{i\})|$ and global ceiling $\mathcal{E}(f) \le \frac{M}{2}\sum_i |\hat{f}(\{i\})| \le \frac{M\sqrt{L}}{2}\sqrt{V_{\mathrm{add}}(f)}$ for sign-epistasis-free landscapes, yielding deterministic spectral thresholds certifying strict sign epistasis without inspecting individual trajectories.
  3. **Theorem 18.5 (Quantitative Hamming Multi-Peak Theorem):** Every locus $i$ at which two strict local maxima $x, y \in \{0, 1\}^L$ differ must independently exhibit strict sign epistasis, forcing at least $d_H(x, y)$ distinct sign-epistatic loci.

## Main Theorems

### Theorem 18.1 (Parseval Identity & Additive-Model $L^2$ Floor)

For any $f : Q_L \to \mathbb{R}$ and additive model $g(x) = c_0 + \sum_{i=1}^L c_i \chi_{\{i\}}(x)$:

$$\|f\|_2^2 = \sum_S \hat{f}(S)^2, \qquad \|f - g\|_2^2 = V_{\mathrm{epi}}(f) + (\hat{f}(\emptyset) - c_0)^2 + \sum_{i=1}^L (\hat{f}(\{i\}) - c_i)^2 \ge V_{\mathrm{epi}}(f),$$

with equality if and only if $c_0 = \hat{f}(\emptyset)$ and $c_i = \hat{f}(\{i\})$.

### Theorem 18.2 (Exact Wild-Type Single-Mutant Extrapolation Penalty)

For $g_{\mathrm{WT}}(x) = f(0) + \sum_{i : x_i = 1}(f(e_i) - f(0))$,

$$\|f - g_{\mathrm{WT}}\|_2^2 = V_{\mathrm{epi}}(f) + \left(\sum_{|S| \ge 2}(|S| - 1)\hat{f}(S)\right)^2 + \sum_{i=1}^L\left(\sum_{|S| \ge 2,\, i \in S}\hat{f}(S)\right)^2.$$

For any pure $k$-way interaction $f = \chi_T$ ($|T| = k \ge 2$), $\|f - g_{\mathrm{WT}}\|_2^2 = k^2 - k + 2$ while $V_{\mathrm{epi}}(f) = 1$.

### Theorem 18.3 (Dirichlet Energy Identity & Sharp Epistatic Sandwich)

$$\mathcal{E}(f) = \sum_S |S|\,\hat{f}(S)^2, \qquad \mathcal{E}(f) - V(f) = \sum_{|S| \ge 2}(|S| - 1)\,\hat{f}(S)^2,$$

giving $V_{\mathrm{epi}}(f) \le \mathcal{E}(f) - V(f) \le (L - 1)\,V_{\mathrm{epi}}(f)$ for $L \ge 1$.

### Theorem 18.4 (Spectral-Dirichlet Sign-Epistasis Certificates)

If locus $i$ is sign-epistasis-free with $|\Delta_i f(x)| \le M_i$ on $\{x_i = 0\}$, then $I_i(f) \le \frac{M_i}{2}|\hat{f}(\{i\})|$. If $f$ is globally sign-epistasis-free with Hamming Lipschitz constant $M$, then

$$\mathcal{E}(f) \le \frac{M}{2}\sum_{i=1}^L |\hat{f}(\{i\})| \le \frac{M\sqrt{L}}{2}\sqrt{V_{\mathrm{add}}(f)}.$$

### Theorem 18.5 (Quantitative Hamming Multi-Peak Sign-Epistasis & 2-Locus Reciprocity)

If $x, y \in Q_L$ are strict local maxima of $f$, then every locus $i$ with $x_i \neq y_i$ exhibits strict sign epistasis. In particular, any globally sign-epistasis-free landscape has at most one strict local maximum, and on $Q_2$ having two strict local maxima is equivalent to having an antipodal pair of strict local maxima (reciprocal sign epistasis).

## Verification

- Formal Lean 4.34.1 / Mathlib proofs: [`Formal.Biophysics.Epistasis`](../../formal/Formal/Biophysics/Epistasis.lean) (audited strictly against `[propext, Classical.choice, Quot.sound]` in [`FormalTests.Axioms`](../../formal/FormalTests/Axioms.lean)).
- Exact rational certificates and tests: [`solved/epistasis.py`](../../solved/epistasis.py) and [`tests/test_epistasis.py`](../../tests/test_epistasis.py).
