# Wyman Protonation-Linkage Thermodynamics and Sharp Recycling-Antibody pH-Switch Ceilings

**Status:** `proof-draft` (all six theorems machine-checked in Lean 4 / Mathlib in `formal/Formal/Biophysics/WymanLinkage.lean`, with zero `sorry`, zero `admit`, and axioms audited to `[propext, Classical.choice, Quot.sound]`).

---

## 1. Problem Statement and Setting

Let a macromolecular complex contain $k$ (possibly electrostatically coupled) ionizable proton-binding sites with bound and unbound proton-binding polynomials
$$
P_B(h) = \sum_{j=0}^k b_j h^j, \qquad P_U(h) = \sum_{j=0}^k u_j h^j \qquad (b_j, u_j \ge 0,\; h = [\mathrm{H}^+] = 10^{-\mathrm{pH}} > 0),
$$
and apparent association constant $K_{\mathrm{app}}(h) = K_0 P_B(h)/P_U(h)$. For an independent acid-releasing site with unbound/bound acid dissociation constants $0 < K_U \le K_B$ (electrostatic shift budget $\rho := K_B / K_U = 10^{\Delta\mathrm{p}K_a} \ge 1$), define neutral-pH retention $R(h; K_U, K_B) := (1 + h/K_B)/(1 + h/K_U)$ and acid-induced affinity switch ratio $S(K_U, K_B; h_1, h_2) := R(h_1)/R(h_2)$ across proton activities $0 < h_1 \le h_2$ ($r := h_2/h_1 = 10^{\Delta\mathrm{pH}} \ge 1$).

---

## 2. Main Theorems

### Theorem 1 (`wyman_linkage_deriv` — Exact Wyman Differential Linkage & Proton-Uptake Monotonicity)
For any coupled degree-$k$ polynomials $P_B, P_U$, $K_0 > 0$, and $x = \ln h$:
$$
\frac{d}{dx}\ln K_{\mathrm{app}}(e^x) = \nu_B(e^x) - \nu_U(e^x) \in [-k, k], \qquad \frac{d}{dx}\nu_B(e^x) = \mathrm{Var}_B(J) \ge 0.
$$

### Theorem 2 (`ph_switch_global_ceiling` — Universal Coupled $k$-Site pH-Switch Ceiling)
For any coupled $k$-site complex and $0 < h_1 \le h_2$:
$$
\left|\ln\frac{K_{\mathrm{app}}(h_1)}{K_{\mathrm{app}}(h_2)}\right| \le k\ln\frac{h_2}{h_1}, \qquad \frac{K_{\mathrm{app}}(h_1)}{K_{\mathrm{app}}(h_2)} \le \left(\frac{h_2}{h_1}\right)^k = 10^{k\,\Delta\mathrm{pH}}.
$$
Thus achieving a $100\times$ switch across $\Delta\mathrm{pH} = 1.4$ (pH $7.4 \to 6.0$) requires at least $k \ge \lceil 2/1.4 \rceil = 2$ ionizable sites, regardless of electrostatic engineering.

### Theorem 3 (`single_site_optimal_pka_ceiling` — Exact Finite-$\Delta\mathrm{p}K_a$ Switch Ceiling & Midpoint Rigidity)
For any single site with fixed shift budget $\rho = K_B/K_U \ge 1$ and $0 < h_1 < h_2$:
$$
\left(\frac{\sqrt{h_1} + \sqrt{\rho h_2}}{\sqrt{h_2} + \sqrt{\rho h_1}}\right)^2 - S(K_U, \rho K_U; h_1, h_2)
= \frac{(\rho - 1)(h_2 - h_1)\bigl(\sqrt{\rho}\,K_U - \sqrt{h_1 h_2}\bigr)^2}{\bigl(\sqrt{h_2} + \sqrt{\rho h_1}\bigr)^2 (K_U + h_1)(\rho K_U + h_2)} \ge 0.
$$
Consequently:
1. $S(K_U, \rho K_U; h_1, h_2) \le S^*(r, \rho) := \left(\frac{1 + \sqrt{\rho r}}{\sqrt{r} + \sqrt{\rho}}\right)^2 < \min(r, \rho)$ whenever $\rho > 1$;
2. Equality holds **if and only if** $K_U = \sqrt{h_1 h_2 / \rho}$, i.e., $\frac{1}{2}(\mathrm{p}K_{a,U} + \mathrm{p}K_{a,B}) = \frac{1}{2}(\mathrm{pH}_1 + \mathrm{pH}_2)$.

### Theorem 4 (`ph_switch_affinity_pareto_law` — Exact Single-Site Switch-vs-Affinity Linear Conservation Law)
For any $0 < K_U \le K_B$ and $0 < h_1 \le h_2$ ($r = h_2/h_1$, $u = h_1/K_U$, $v = h_1/K_B$):
$$
\bigl(r - (r - 1)\,R(h_1)\bigr) - S(K_U, K_B; h_1, h_2) = \frac{r(r - 1)\,v\,(u - v)}{(1 + u)(1 + r v)} \ge 0,
$$
yielding the sharp linear Pareto conservation law $\frac{S - 1}{r - 1} + R(h_1) \le 1$.

### Theorem 5 (`multisite_ph_pareto_conservation` — Exact $k$-Site Multi-Histidine Pareto Conservation Law)
For $k \ge 1$ independent sites with total switch $S_{\mathrm{tot}} = \prod_{i=1}^k S_i$ and total neutral-pH affinity retention $R_{\mathrm{tot}} = \prod_{i=1}^k R_i(h_1)$:
$$
S_{\mathrm{tot}}^{1/k} + (r - 1)\,R_{\mathrm{tot}}^{1/k} \le r.
$$

### Theorem 6 (`solubility_permeability_law` — Henderson–Hasselbalch Solubility–Permeability Complementarity)
For a monoprotic weak base ($K_a > 0$, intrinsic neutral solubility $S_0 > 0$) with neutral fraction $f_0(h) = K_a / (K_a + h)$ and total solubility $S_{\mathrm{tot}}(h) = S_0(1 + h/K_a)$ across $0 < h_1 \le h_2$:
$$
\frac{S_{\mathrm{tot}}(h_1)}{S_0}\,f_0(h_1) = 1, \qquad 1 \le \frac{S_{\mathrm{tot}}(h_2)}{S_{\mathrm{tot}}(h_1)} \le \frac{h_2}{h_1}, \qquad \frac{S_{\mathrm{tot}}(h_2)}{S_{\mathrm{tot}}(h_1)}\cdot\frac{f_0(h_2)}{f_0(h_1)} = 1.
$$

---

## 3. Exact Worked Tables (`solved/wyman_linkage.py`, pH $7.4 \to 6.0$, $r = 25.12$)

### 3.1 Single-Site Optimal $\mathrm{p}K_a$ Ceiling vs. $\Delta\mathrm{p}K_a$

| $\Delta\mathrm{p}K_a$ | $\mathrm{p}K_{a,U}^*$ | $\mathrm{p}K_{a,B}^*$ | $S^*(r, \rho)$ | Blood Retention $R(7.4)$ |
|---:|---:|---:|---:|---:|
| $0.5$ | $6.95$ | $6.45$ | $2.131\times$ | $0.8209$ |
| $1.0$ | $7.20$ | $6.20$ | $4.249\times$ | $0.6518$ |
| $1.5$ | $7.45$ | $5.95$ | $7.530\times$ | $0.4880$ |
| $2.0$ | $7.70$ | $5.70$ | $11.596\times$ | $0.3405$ |
| $3.0$ | $8.20$ | $5.20$ | $18.953\times$ | $0.1377$ |
| $4.0$ | $8.70$ | $4.70$ | $22.869\times$ | $0.0478$ |

### 3.2 Multi-Site Pareto Ceiling $S_{\max} = (r - (r - 1) R_{\min}^{1/k})^k$

| Neutral Retention $R_{\min}$ | $k = 1$ | $k = 2$ | $k = 3$ | $k = 4$ |
|---:|---:|---:|---:|---:|
| $0.90$ | $3.41\times$ | $5.01\times$ | $6.15\times$ | $7.01\times$ |
| $0.75$ | $7.03\times$ | $17.90\times$ | $32.93\times$ | $51.11\times$ |
| $0.50$ | $13.06\times$ | $65.03\times$ | $213.39\times$ | $547.58\times$ |
| $0.25$ | $19.09\times$ | $170.55\times$ | $977.65\times$ | $4229.18\times$ |

---

## 4. Primary Literature & Novelty Assessment

- **Wyman (1964)**, *Advances in Protein Chemistry* 19, 223–286: linked-function differential theory (Theorems 1–2).
- **Igawa et al. (2010)**, *Nature Biotechnology* 28, 1203–1207; **Strauch, Fleishman & Baker (2014)**, *PNAS* 111(2), 675–680: histidine-mediated recycling antibody pH switches.
- **Avdeef (2012)**, *Absorption and Drug Development* (Wiley): Henderson–Hasselbalch pH-partition and solubility–permeability trade-offs (Theorem 6).

**Novelty label:** New sharp quantitative trade-off theorems built on Wyman linkage. While Wyman's differential relation (Theorem 1) and the midpoint heuristic are classical, the exact algebraic remainder identity yielding $S^*(r, \rho) = ((1 + \sqrt{\rho r})/(\sqrt{r} + \sqrt{\rho}))^2$ (Theorem 3), the exact single-site linear conservation law $(S - 1)/(r - 1) + R(h_1) \le 1$ (Theorem 4), and its exact $k$-site generalization $S_{\mathrm{tot}}^{1/k} + (r - 1) R_{\mathrm{tot}}^{1/k} \le r$ (Theorem 5) provide tight, non-asymptotic, Lean-certified Pareto laws not captured by the standard $\Delta\Delta G \approx 2.303\,n\,RT\,\Delta\mathrm{p}K_a$ approximation.
