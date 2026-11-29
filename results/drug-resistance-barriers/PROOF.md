# Quantitative Barriers in Multi-Drug Synergy, Resistance Escape, and Broad-Spectrum Pharmacology

## Problem Statement

Establish five sharp, parameter-exact quantitative barriers governing combination-therapy null models, genetic resistance barriers, quasispecies error catastrophe, broad-spectrum multi-variant optimization, and oral therapeutic windows:

1. Determine the **complete global phase diagram** comparing Bliss independence and Loewe additivity across all normalized doses $(a, b) \in (0, \infty)^2$ and shared Hill slopes $h > 0$, including the exact crossover curve for $h > 1$.
2. Quantify the **exponential-to-linear genetic-barrier collapse** when a $k$-drug combination suffers a shared cross-resistance mutation rate $\rho\mu$ relative to $k$ orthogonal drugs.
3. Formalize Eigen's sharp-peak quasispecies steady-state fixed point and exact error-catastrophe phase boundary.
4. Establish the exact **minimax sandwich and adversarial KL variational duality** for smooth Log-Sum-Exp broad-spectrum variant potency across $m$ serotypes or escape mutants.
5. Prove the exact **necessary and sufficient biochemical selectivity ratio** $\mathrm{IC}_{50,\mathrm{tox}}/\mathrm{IC}_{50,\mathrm{eff}}$ required for a nonempty Hill therapeutic window.

## Literature Context and Novelty Boundaries

- Bliss independence (Bliss, *Ann. Appl. Biol.* **26** (1939), 585–615), Loewe additivity (Loewe, *Arzneimittelforschung* **3** (1953), 285–290), multi-dimensional synergy frameworks such as MuSyC (Meyer et al., *Cell Syst.* **8** (2019), 97–108), and Eigen's quasispecies error threshold (Eigen, *Naturwissenschaften* **58** (1971), 465–523) are foundational references.
- **What is new and sharpened in this entry:**
  1. **Theorem 19.1 (Exact Global Bliss vs. Loewe Phase Diagram & Ray Crossover Law):** Proves universally that $E_{\mathrm{Bliss}} > E_{\mathrm{Loewe}}$ **everywhere** on $(0, \infty)^2$ for ALL $0 < h \le 1$ (including exact Michaelis–Menten $h = 1$, refuting informal claims that Bliss and Loewe coincide at $h = 1$), and derives the **exact closed-form crossover dose** $\lambda^*(t, h) = \bigl((1+t)^h - 1 - t^h\bigr)^{1/h}/t$ along every dose-ratio ray $(\lambda, \lambda t)$ for every $h > 1$ (collapsing to the exact rectangular hyperbola $ab = 2$ at $h = 2$).
  2. **Theorem 19.2 (Cross-Resistance Genetic-Barrier Collapse):** Proves exact $k$-independent collapse $P_{\mathrm{esc}}^{\mathrm{cross}} \ge 1 - (1-\rho\mu)^N \ge 1 - e^{-N\rho\mu}$ with single-lineage amplification $p_{\mathrm{cross}}/p_{\mathrm{orth}} \ge \rho/\mu^{k-1}$.
  3. **Theorem 19.5 (Exact Necessary-and-Sufficient Hill Selectivity Ratio Law):** Proves the exact bi-implication characterizing therapeutic-window existence $\mathrm{IC}_{50,\mathrm{tox}}/\mathrm{IC}_{50,\mathrm{eff}} \ge \bigl(\frac{1-\varepsilon}{\varepsilon}\bigr)^{1/h_{\mathrm{eff}}}\bigl(\frac{1-\delta}{\delta}\bigr)^{1/h_{\mathrm{tox}}}$.

## Main Theorems

### Theorem 19.1 (Global Bliss vs. Loewe Hill Phase Diagram)

For $a, b, h > 0$,

$$E_{\mathrm{Bliss}}(a, b; h) - E_{\mathrm{Loewe}}(a, b; h) = \frac{a^h + b^h + (ab)^h - (a + b)^h}{(1 + a^h)(1 + b^h)(1 + (a + b)^h)}.$$

- For $0 < h \le 1$, $E_{\mathrm{Loewe}}(a, b; h) < E_{\mathrm{Bliss}}(a, b; h)$ strictly everywhere.
- For $h > 1$, along every ray $(\lambda, \lambda t)$ ($t > 0$), $\lambda^*(t, h) = \bigl((1 + t)^h - 1 - t^h\bigr)^{1/h}/t > 0$ uniquely separates $E_{\mathrm{Bliss}} < E_{\mathrm{Loewe}}$ ($\lambda < \lambda^*$), equality ($\lambda = \lambda^*$), and $E_{\mathrm{Loewe}} < E_{\mathrm{Bliss}}$ ($\lambda > \lambda^*$).
- At $h = 2$, $E_{\mathrm{Bliss}}(a, b; 2) = E_{\mathrm{Loewe}}(a, b; 2) \iff ab = 2$.

### Theorem 19.2 (Orthogonal Barrier vs. Cross-Resistance Collapse)

For $N, k \ge 1$, $\mu \in (0, 1)$, $\rho \in (0, 1]$, $p_{\mathrm{orth}} = \mu^k$, and $p_{\mathrm{cross}} = 1 - (1 - \rho\mu)(1 - \mu^k)$:

$$P_{\mathrm{esc}}(N, p_{\mathrm{orth}}) \le N\mu^k, \qquad 1 - e^{-N\rho\mu} \le 1 - (1 - \rho\mu)^N \le P_{\mathrm{esc}}(N, p_{\mathrm{cross}}), \qquad \frac{p_{\mathrm{cross}}}{p_{\mathrm{orth}}} \ge \frac{\rho}{\mu^{k-1}}.$$

### Theorem 19.3 (Eigen Quasispecies Error-Threshold Phase Transition)

For $L \ge 1$, $\sigma > 1$, $q \in (0, 1)$, master survival holds iff $L < \ln(\sigma)/\ln(1/q)$; in the survival phase $x_0 = (\sigma q^L - 1)/(\sigma - 1) \in (0, 1)$ satisfies $\sigma q^L x_0 = (1 + (\sigma - 1)x_0)x_0$, and for $L \ge \ln(\sigma)/\ln(1/q)$, $x_0 = 0$.

### Theorem 19.4 (Broad-Spectrum Multi-Serotype Log-Sum-Exp Minimax & KL Duality)

For prevalence weights $w_j > 0$ ($\sum w_j = 1$), variant scores $s_j$, worst variant $j^*$, and $\beta > 0$:

$$s_{j^*} \le S_\beta(s) \le \min\!\left(\sum_j w_j s_j,\; s_{j^*} + \frac{1}{\beta}\ln\frac{1}{w_{j^*}}\right), \qquad S_\beta(s) = \min_{q \in \Delta_m} \left(\sum_j q_j s_j + \frac{1}{\beta}\mathrm{KL}(q \| w)\right),$$

uniquely attained at the adversarial tilted variant distribution $q^*_j \propto w_j e^{-\beta s_j}$.

### Theorem 19.5 (Minimum Biochemical Selectivity Ratio Law)

A concentration $C > 0$ achieving $E_{\mathrm{eff}}(C) \ge 1 - \varepsilon$ and $E_{\mathrm{tox}}(C) \le \delta$ ($\varepsilon, \delta \in (0, 1)$) exists **if and only if**

$$\frac{\mathrm{IC}_{50,\mathrm{tox}}}{\mathrm{IC}_{50,\mathrm{eff}}} \ge \left(\frac{1 - \varepsilon}{\varepsilon}\right)^{1/h_{\mathrm{eff}}} \left(\frac{1 - \delta}{\delta}\right)^{1/h_{\mathrm{tox}}}.$$

## Verification

- Formal Lean 4.34.1 / Mathlib proofs: [`Formal.Biophysics.DrugResist`](../../formal/Formal/Biophysics/DrugResist.lean) (audited strictly against `[propext, Classical.choice, Quot.sound]` in [`FormalTests.Axioms`](../../formal/FormalTests/Axioms.lean)).
- Exact certificates and tests: [`solved/drug_resistance.py`](../../solved/drug_resistance.py) and [`tests/test_drug_resistance.py`](../../tests/test_drug_resistance.py).
