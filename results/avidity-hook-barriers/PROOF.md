# Ternary Complex Hook-Effect and Multivalent Avidity Barriers

## Problem Statement and Prior Literature

Three-body bridging equilibria ($A + L + B \rightleftharpoons ALB$, governing bifunctional molecular glues, targeted protein degraders, and sandwich immunoassays) and multivalent chelate binding ($R + L \rightleftharpoons RL \rightleftharpoons RL_{\mathrm{chelate}}$) exhibit non-monotonic concentration responses (the prozone or hook effect) and linker-entropy-limited avidity amplification.

Primary foundations in the literature include:
- **Exact three-body equilibria and the hook effect:** Douglass, Miller, Sparer, Shapiro, and Spiegel (2013), *A Comprehensive Mathematical Model for Three-Body Binding Equilibria*, J. Am. Chem. Soc. 135(16):6092–6099 ([DOI:10.1021/ja311795d](https://doi.org/10.1021/ja311795d)), establishing the analytical mass-action description of cooperative ternary complex assembly and prozone suppression.
- **Thermodynamic modeling of multivalency and chelate effective molarity:** Mammen, Choi, and Whitesides (1998), *Polyvalent Interactions in Biological Systems*, Angew. Chem. Int. Ed. 37(20):2754–2794 ([DOI:10.1002/(SICI)1521-3773(19981102)37:20<2754::AID-ANIE2754>3.0.CO;2-3](https://doi.org/10.1002/(SICI)1521-3773(19981102)37:20<2754::AID-ANIE2754>3.0.CO;2-3)), and Kitov and Bundle (2003), *On the Nature of the Multivalency Effect: A Thermodynamic Model*, J. Am. Chem. Soc. 125(52):16271–16284 ([DOI:10.1021/ja038223n](https://doi.org/10.1021/ja038223n)).

### What Is Proved Here (Exact Universal Laws and Sharp Phase Transitions)

Every claim below is machine-checked from first principles in Lean 4.34.1 / Mathlib with zero `sorry`s and standard axioms only (`[propext, Classical.choice, Quot.sound]`):

1. **Exact Finite-Concentration Hook-Effect Peak, Global Log-Symmetry & Universal Ceiling (`ternary_hook_peak_symmetry`):**
   For arbitrary total partner concentrations $A, B > 0$, binary dissociation constants $K_1, K_2 > 0$, cooperativity $\alpha > 0$, and free bridging ligand $L > 0$, eliminating $[A]_{\mathrm{free}}$ and $[B]_{\mathrm{free}}$ reduces exact mass action to $x = K_{\mathrm{eff}}(L)(A - x)(B - x)$ where $K_{\mathrm{eff}}(L) = \frac{\alpha L}{(K_1 + L)(K_2 + L)}$.
   - **Exact denominator identity & peak:** $K_{\mathrm{eff}}(L) \le K_{\mathrm{eff}}(L^*) = \frac{\alpha}{(\sqrt{K_1} + \sqrt{K_2})^2}$ with strict uniqueness at $L^* = \sqrt{K_1 K_2}$, independent of $A, B, \alpha$.
   - **Exact global log-symmetry:** $K_{\mathrm{eff}}(L^* e^u) = K_{\mathrm{eff}}(L^* e^{-u})$ and $x(L^* e^u) = x(L^* e^{-u})$ for all $u \in \mathbb{R}$ and all finite $A, B > 0$.
   - **Exact finite-concentration peak & universal ceiling:** Since the physical quadratic root $x(\kappa) \in (0, \min(A, B))$ is strictly increasing in $\kappa$, $x(L)$ is uniquely maximized at $L^* = \sqrt{K_1 K_2}$, obeys the universal ceiling
     $$\frac{x(L)}{\min(A, B)} \le \frac{K_{\mathrm{eff}}(L^*)\max(A, B)}{1 + K_{\mathrm{eff}}(L^*)\max(A, B)},$$
     and at $A = B$ simplifies to the exact closed form $\frac{x(L^*)}{A} = \frac{2\kappa^* A + 1 - \sqrt{4\kappa^* A + 1}}{2\kappa^* A}$.

2. **Exact Prozone Window Width & Cooperativity Rescue Threshold (`hook_window_cooperativity`):**
   With affinity-asymmetry parameter $\rho = (K_1 + K_2)/\sqrt{K_1 K_2} \ge 2$ (attaining $2$ iff $K_1 = K_2$):
   $$\frac{K_{\mathrm{eff}}(L^* e^u)}{K_{\mathrm{eff}}(L^*)} = \frac{\rho + 2}{\rho + 2\cosh u}.$$
   Consequently, $K_{\mathrm{eff}}(L^* e^u) \ge \tau K_{\mathrm{eff}}(L^*)$ iff $\cosh u \le 1 + \frac{1-\tau}{2\tau}(\rho + 2)$. In particular, $\cosh u \le 3$ always lies inside the half-max window ($\tau = 1/2$), with exact tightness iff $K_1 = K_2$. Achieving an absolute ternary affinity floor $\kappa_0 > 0$ at some $L > 0$ is possible **if and only if** $\alpha \ge \kappa_0(\sqrt{K_1} + \sqrt{K_2})^2$.

3. **4-State Bivalent Chelate Avidity Law & Self-Hook Crosslinking Ceiling (`bivalent_chelate_avidity_law`):**
   For monovalent dissociation constant $K_d > 0$ and intramolecular effective molarity $C_{\mathrm{eff}} > 0$, the apparent dissociation constant is $K_d^{\mathrm{app}} = K_d^2/(2K_d + C_{\mathrm{eff}})$ with avidity enhancement $\beta = K_d/K_d^{\mathrm{app}} = 2 + C_{\mathrm{eff}}/K_d$:
   - **Phase transition at $C_{\mathrm{eff}} = 2 K_d$:** For $C_{\mathrm{eff}} \le 2 K_d$, avidity is bounded in the statistical regime $\beta \le 4$; for $C_{\mathrm{eff}} \ge 2 K_d$, $K_d^{\mathrm{app}} \in [K_d^2/(2C_{\mathrm{eff}}), K_d^2/C_{\mathrm{eff}})$.
   - **Exact chelate self-hook ceiling:** Including doubly-occupied bis-monovalent competition $(L/K_d)^2$, the chelate-crosslinked fraction $f_{\mathrm{chelate}}(L)$ is uniquely maximized at $L = K_d$ with exact value $\frac{C_{\mathrm{eff}}}{C_{\mathrm{eff}} + 4 K_d}$. Exceeding $50\%$ chelation is possible **if and only if** $C_{\mathrm{eff}} > 4 K_d$.

4. **Bivalent Selectivity Amplification Ceiling & Off-Target Scale Law (`avidity_selectivity_ceiling`):**
   Comparing on-target $K_1$ and off-target $K_2 > K_1$ ($S_{\mathrm{mono}} = K_2 / K_1 > 1$) at shared $C_{\mathrm{eff}} > 0$:
   - $S_{\mathrm{biv}} = S_{\mathrm{mono}}^2 \frac{2 K_1 + C_{\mathrm{eff}}}{2 K_2 + C_{\mathrm{eff}}}$, obeying the strict universal sandwich $S_{\mathrm{mono}} < S_{\mathrm{biv}} < S_{\mathrm{mono}}^2$.
   - **Off-target-governed linear gain:** The fraction of maximum linear selectivity gain realized is
     $$\frac{S_{\mathrm{biv}} - S_{\mathrm{mono}}}{S_{\mathrm{mono}}^2 - S_{\mathrm{mono}}} = \frac{C_{\mathrm{eff}}}{C_{\mathrm{eff}} + 2 K_2},$$
     requiring $C_{\mathrm{eff}} \ge 2 K_2$ (the **off-target** scale) to realize half the linear gain.
   - **Exact free-energy midpoint:** At $C_{\mathrm{eff}} = 2\sqrt{K_1 K_2}$, $S_{\mathrm{biv}}^2 = S_{\mathrm{mono}}^3$ (exact geometric-mean exponent $3/2$).

5. **General $m$-Valent Chelate Recruitment Threshold & Diminishing Per-Arm Efficiency (`multivalent_chelate_threshold`):**
   For $m \ge 2$ arms with $K_m = K_d (K_d/C_{\mathrm{eff}})^{m-1}$, multivalent chelation improves over monovalent binding **if and only if** $C_{\mathrm{eff}} > K_d$. When $C_{\mathrm{eff}} > K_d$, per-arm free-energy efficiency equals $\frac{m-1}{m}\ln(C_{\mathrm{eff}}/K_d) < \ln(C_{\mathrm{eff}}/K_d)$, and $m$-valent chelate selectivity scales as $S_{\mathrm{mono}}^m$.

## Verification

- **Lean 4.34.1 / Mathlib:** All five theorems are formally verified in [`Formal/Biophysics/AvidityHook.lean`](../../formal/Formal/Biophysics/AvidityHook.lean) and audited in [`FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
- **Exact rational certificates & unit tests:** Implemented in [`solved/avidity_hook.py`](../../solved/avidity_hook.py) and tested in [`tests/test_avidity_hook.py`](../../tests/test_avidity_hook.py).
