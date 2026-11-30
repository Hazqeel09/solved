# Multi-Threshold Structural Metric Conversion and Superposition Conflict Barriers

## 1. Statement of the Problem

Structural alignment and 3D coordinate comparison rely on three distinct families of residue-level proximity metrics: the Lorentzian-weighted Template Modeling score $\mathrm{TM}(d, d_0) = \frac{1}{L}\sum_{i=1}^L (1 + (d_i/d_0)^2)^{-1}$ (Zhang & Skolnick 2004), the four-threshold Global Distance Test $\mathrm{GDT\_TS}(d) = \frac{1}{4}(f_1 + f_2 + f_4 + f_8)$ where $f_t = \frac{1}{L}|\{i : d_i \le t\}|$ (Zemla 2003), and the mean-square deviation $\mathrm{MSD}(d) = \mathrm{RMSD}^2 = \frac{1}{L}\sum_{i=1}^L d_i^2$.

We establish five exact distribution-free barriers linking these metrics:
1. **Four-Threshold GDT-to-TM Layer-Cake Sandwich:** For any non-negative deviations $d_1, \dots, d_L \ge 0$ and scale $d_0 > 0$, setting $w(t) = (1 + (t/d_0)^2)^{-1}$,
   $$f_1 w(1) + (f_2 - f_1) w(2) + (f_4 - f_2) w(4) + (f_8 - f_4) w(8) \le \mathrm{TM}(d, d_0) \le f_1 + (f_2 - f_1) w(1) + (f_4 - f_2) w(2) + (f_8 - f_4) w(4) + (1 - f_8) w(8).$$
2. **Single-Threshold Cutoff Sandwich:** For every $t \ge 0$, $f_t w(t) \le \mathrm{TM}(d, d_0) \le f_t + (1 - f_t) w(t)$.
3. **GDT-TS vs. RMSD Multi-Threshold Markov Floor:** For every nonempty finite deviation profile,
   $$\mathrm{GDT\_TS}(d) \ge 1 - \frac{85}{256}\,\mathrm{RMSD}^2.$$
4. **Single-Outlier Decoupling Barrier:** For every $L \ge 2$, $d_0 > 0$, and $M > 0$, there exists a non-negative profile with one displaced entry such that $\mathrm{RMSD} \ge M$ while simultaneously $\mathrm{TM}(d, d_0) \ge 1 - \frac{1}{L}$ and $\mathrm{GDT\_TS}(d) \ge 1 - \frac{1}{L}$.
5. **Superposition Objective Conflict:** Even for 1D rigid translation of 4 points $(0, 0, 0, 12)$, the unique RMSD-minimizing translation ($t = 3$, $\mathrm{MSD} = 27$) strictly loses to the core-aligned translation ($t = 0$, $\mathrm{MSD} = 36$) on both $\mathrm{TM}(\cdot, 1)$ and $\mathrm{GDT\_TS}$.

## 2. Proofs

### 2.1 Four-Threshold Layer-Cake Sandwich
Because $w(x) = (1 + (x/d_0)^2)^{-1}$ is non-increasing on $[0, \infty)$ and satisfies $0 \le w(x) \le 1$, each residue $i$ falls into exactly one of the five disjoint bands $[0, 1], (1, 2], (2, 4], (4, 8], (8, \infty)$. On band $(a, b]$, $w(b) \le w(d_i) \le w(a)$ (taking $w(0) = 1$ and $w(\infty) = 0$). Writing band indicators as telescoping differences $b_2 - b_1, b_4 - b_2, b_8 - b_4$ of cutoff indicators $b_t(i) = \mathbf{1}_{d_i \le t}$ and averaging over $i \in s$ gives both sharp bounds, with lower equality attained whenever all deviations lie on $\{1, 2, 4, 8\}$.

### 2.2 Single-Threshold Sandwich and GDT-TS Markov Floor
Splitting $s = s_{\le t} \sqcup s_{> t}$ bounds $w(t) \le w(d_i) \le 1$ on $s_{\le t}$ and $0 \le w(d_i) \le w(t)$ on $s_{> t}$, yielding Theorem 2. For any $t > 0$, $|s_{> t}| t^2 \le \sum_{i \in s_{> t}} d_i^2 \le \sum_{i \in s} d_i^2$, so $1 - f_t \le \mathrm{MSD}/t^2$, hence $f_t \ge 1 - \mathrm{MSD}/t^2$. Averaging over $t \in \{1, 2, 4, 8\}$ yields the exact constant $\frac{1}{4}(1 + \frac{1}{4} + \frac{1}{16} + \frac{1}{64}) = \frac{85}{256}$.

### 2.3 Single-Outlier Decoupling and Superposition Conflict
Setting $d_0 = M\sqrt{L}$ and $d_i = 0$ for $i \ge 1$ gives $\mathrm{MSD} = M^2$, while the remaining $L - 1$ entries contribute $(L - 1)/L$ to both $\mathrm{TM}$ and every cutoff fraction $f_t$ ($t \ge 0$). For the 4-point superposition conflict $r = (0, 0, 0, 12)$, expanding $\mathrm{MSD}(t) = \frac{1}{4}(3t^2 + (12 - t)^2) = (t - 3)^2 + 27$ shows $t = 3$ is the unique global minimizer ($\mathrm{MSD} = 27 < 36 = \mathrm{MSD}(0)$). Yet at $d_0 = 1$, $\mathrm{TM}(t = 3) = \frac{1}{4}(\frac{3}{10} + \frac{1}{82}) = \frac{128}{1640} < \frac{1}{4}(3 + \frac{1}{145}) = \mathrm{TM}(t = 0)$, and $\mathrm{GDT\_TS}(t = 3) = \frac{3}{8} < \frac{3}{4} = \mathrm{GDT\_TS}(t = 0)$.

## 3. Literature Context

The TM-score was introduced by Zhang and Skolnick (2004, *Proteins* 57:702–710, [doi:10.1002/prot.20264](https://doi.org/10.1002/prot.20264)), and GDT-TS within the LGA framework by Zemla (2003, *Nucleic Acids Research* 31:3370–3374, [doi:10.1093/nar/gkg571](https://doi.org/10.1093/nar/gkg571)). While qualitative insensitivity of TM-score and GDT-TS to tail outliers is standard folklore, the exact multi-threshold layer-cake conversion sandwich, the exact $\frac{85}{256}$ GDT-TS Markov constant, and the machine-checked superposition-conflict witness provide exact quantitative bounds.
