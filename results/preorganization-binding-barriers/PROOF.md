# Conformational Pre-Organization, Subspace Rigidification Laws, and CS/IF Kinetic Reversal

**Status:** `proof-draft` (all five theorems machine-checked in Lean 4 / Mathlib in `formal/Formal/Biophysics/Preorganization.lean`, with zero `sorry`, zero `admit`, and axioms audited to `[propext, Classical.choice, Quot.sound]`).

---

## 1. Problem Statement and Setting

Let $\alpha$ be a finite conformational ensemble of a macromolecule or ligand with unbound energy landscape $E_0 : \alpha \to \mathbb{R}$, binding interaction potential $V : \alpha \to \mathbb{R}$, inverse temperature $\beta > 0$, unbound Boltzmann law $P_0(x) = e^{-\beta E_0(x)} / Z_0$, and bound Boltzmann law $P_1(x) = e^{-\beta(E_0(x) + V(x))} / Z_1$.

In parallel, consider the 3-state Conformational Selection (CS) kinetic scheme $E_1 \underset{k_{-1}}{\overset{k_1}{\rightleftharpoons}} E_2 \underset{k_{\mathrm{off}}}{\overset{k_{\mathrm{on}} c}{\rightleftharpoons}} E_2 L$ and the 4-state CS/IF thermodynamic box at ligand concentration $c \ge 0$.

---

## 2. Main Theorems

### Theorem 1 (`reorganization_kl_decomp` — Exact Strain–Entropy Reorganization Conservation)
$$
\Delta F_{\mathrm{bind}} = F(E_0 + V, \beta) - F(E_0, \beta) = \mathbb{E}_{P_1}[V] + \beta^{-1}\mathrm{KL}(P_1 \| P_0),
$$
with the exact strain–entropy identity
$$
\Delta F_{\mathrm{reorg}} := \beta^{-1}\mathrm{KL}(P_1 \| P_0) = \bigl(\mathbb{E}_{P_1}[E_0] - \mathbb{E}_{P_0}[E_0]\bigr) + \beta^{-1}\bigl(H(P_0) - H(P_1)\bigr) \ge 0.
$$

### Theorem 2 (`rigidification_gain_and_penalty` — Exact Subspace Rigidification / Macrocyclization Law)
Restricting the conformational space to a nonempty subset $A \subseteq \alpha$ (e.g., via macrocyclization or disulfide stapling) with unbound competent fraction $p_A = P_0(A)$ and bound retention fraction $q_A = P_1(A)$ changes binding free energy by **exactly**:
$$
\Delta F_{\mathrm{bind}}(A) - \Delta F_{\mathrm{bind}}(\alpha) = \beta^{-1}\ln\frac{p_A}{q_A}.
$$
Consequently:
1. Rigidification **strictly improves** binding ($\Delta F_{\mathrm{bind}}(A) < \Delta F_{\mathrm{bind}}(\alpha)$) **if and only if** $p_A < q_A$, and **strictly hurts** binding (over-rigidification penalty!) if and only if $q_A < p_A$.
2. Under ideal rigidification ($P_1$ supported in $A$, $q_A = 1$), reorganization free energy obeys exact additive conservation $\mathrm{KL}(P_1 \| P_0) = \ln(1/p_A) + \mathrm{KL}(P_1 \| P_0(\cdot \mid A))$, proving no rigidification can ever gain more than $\Delta F_{\mathrm{reorg}}(\alpha)$.
3. For any partial capture ($p_A, q_A < 1$), $\operatorname{binKL}(q_A \| p_A) \le \mathrm{KL}(P_1 \| P_0)$.

### Theorem 3 (`cs_relaxation_tricotomy` — Exact Global Tricotomy for Conformational-Selection Kinetic Reversal)
For the 3-state Conformational Selection slow relaxation eigenvalue
$$
k_{\mathrm{obs}}(c) = \frac{\Sigma(c) - \sqrt{\Sigma(c)^2 - 4\Delta(c)}}{2}, \quad \Sigma(c) = k_1 + k_{-1} + k_{\mathrm{on}} c + k_{\mathrm{off}},\quad \Delta(c) = k_1 k_{\mathrm{on}} c + (k_1 + k_{-1}) k_{\mathrm{off}},
$$
the exact discriminant identity $\Sigma(c)^2 - 4\Delta(c) = u(c)^2 - 4 k_{-1}(k_{\mathrm{off}} - k_1)$ yields a complete global tricotomy over all $c \ge 0$:
1. **Concentration invariance:** $k_{\mathrm{off}} = k_1 \implies k_{\mathrm{obs}}(c) = k_1$ identically for all $c \ge 0$.
2. **Kinetic reversal (refuting the classical CS diagnostic):** $k_{\mathrm{off}} < k_1 \implies k_{\mathrm{obs}}(c)$ is **strictly increasing** for all $c \ge 0$, trapped inside $[k_{\mathrm{off}}, k_1)$ — mimicking Induced Fit.
3. **Classical hyperbolic decrease:** $k_1 < k_{\mathrm{off}} \implies k_{\mathrm{obs}}(c)$ is **strictly decreasing** for all $c \ge 0$, bounded strictly above $k_1$.

### Theorem 4 (`cs_if_flux_crossover_law` — Exact 4-State CS/IF Flux Switching & Crossover Concentration)
For the Hammes–Chang–Oas flux ratio $R_{\mathrm{flux}}(c) = \frac{k_1 k_{\mathrm{on},2}(k_2^* + k_{\mathrm{on},1} c)}{k_2^* k_{\mathrm{on},1}(k_1 + k_{\mathrm{on},2} c)}$ with $k_{\mathrm{on},1} < k_{\mathrm{on},2}$ and $k_1 < k_2^*$, there exists a unique positive crossover concentration
$$
c^* = \frac{k_1 k_2^* (k_{\mathrm{on},2} - k_{\mathrm{on},1})}{k_{\mathrm{on},1} k_{\mathrm{on},2}(k_2^* - k_1)} > 0
$$
where $R_{\mathrm{flux}}(c^*) = 1$, with CS strictly dominating for $0 < c < c^*$ and IF strictly dominating for $c > c^*$.

### Theorem 5 (`reorganization_variance_ceiling` — Quadratic Interaction-Variance Ceiling)
Along the coupling path $P_\lambda \propto P_0 e^{-\beta \lambda V}$ ($\lambda \in [0, 1]$), if $\sup_{\lambda \in [0, 1]} \mathrm{Var}_{P_\lambda}(V) \le \sigma_V^2$, then $\Delta F_{\mathrm{reorg}} = \beta^{-1}\mathrm{KL}(P_1 \| P_0) \le \frac{1}{2}\beta\,\sigma_V^2$.

---

## 3. Primary Literature & Novelty Assessment

- **Hammes, Chang & Oas (2009)**, *PNAS* 106(33), 13737–13741: steady-state CS/IF flux ratio (Theorem 4).
- **Vogt & Di Cera (2012/2013)**, *Biochemistry* 51(30), 5894–5902 & *PLOS ONE* 8(10): discovery that CS can display increasing $k_{\mathrm{obs}}(c)$ (Theorem 3).
- **Yang, Wang & Mobley (2015)** / **Mobley & Dill (2009)**, *Structure* 17(4), 489–498: conformational reorganization in ligand binding (Theorems 1–2, 5).

**Novelty label:** Sharp algebraic unification & new exact criteria. Theorem 2 gives the exact two-sided rigidification shift $\beta^{-1}\ln(p_A/q_A)$ with its over-rigidification penalty criterion and exact additive residual-reorganization conservation law; Theorem 3 proves the complete global tricotomy of $k_{\mathrm{obs}}(c)$ across all $c \ge 0$ via the exact rationalized discriminant identity without rapid-equilibrium approximations; Theorem 4 proves the closed-form unique CS/IF crossover concentration $c^*$; all five theorems are kernel-checked in Lean 4 / Mathlib.
