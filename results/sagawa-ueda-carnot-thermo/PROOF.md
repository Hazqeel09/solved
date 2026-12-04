# Landauer Erasure, Carnot, Curzon-Ahlborn Max-Power, and Sagawa-Ueda Feedback

## Problem and Prior Work

Information thermodynamics unites Landauer's bit-erasure dissipation floor (Landauer 1961, [doi:10.1147/rd.53.0183](https://doi.org/10.1147/rd.53.0183)), endoreversible maximum-power heat-engine efficiency (Curzon & Ahlborn 1975, [doi:10.1119/1.10023](https://doi.org/10.1119/1.10023)), and nonequilibrium feedback work extraction (Sagawa & Ueda 2010, [doi:10.1103/PhysRevLett.104.090602](https://doi.org/10.1103/PhysRevLett.104.090602)).

## Main Theorems

1. **Landauer Erasure Floor**: Erasing $n \ge 1$ bits dissipates heat $\ge n k_B T \ln 2 > 0$, strictly increasing in $n$ and $T$.
2. **Clausius Carnot Ceiling**: $Q_H/T_H \le Q_C/T_C$ enforces $(Q_H - Q_C)/Q_H \le 1 - T_C/T_H \in (0, 1)$, attained iff entropy production vanishes.
3. **Curzon-Ahlborn Maximum-Power Efficiency**: Endoreversible power $P(x) = \frac{K}{2}((T_H + T_C) - (T_H x + T_C/x))$ uniquely peaks at $x^* = \sqrt{T_C/T_H}$ with power $\frac{K}{2}(\sqrt{T_H} - \sqrt{T_C})^2$ and efficiency $\eta_{\mathrm{CA}} = 1 - \sqrt{T_C/T_H} \in (0, \eta_C)$.
4. **Sagawa-Ueda Feedback Work Ceiling**: Mutual information $I \ge 0$ relaxes work extraction to $W_{\mathrm{ext}} \le -\Delta F + k_B T I$, collapsing to $-\Delta F$ at $I = 0$.
5. **Maxwell-Demon Cycle Closure**: Pairing feedback extraction with Landauer erasure $W_{\mathrm{erase}} \ge k_B T I$ restores $W_{\mathrm{ext}} - W_{\mathrm{erase}} \le -\Delta F$.

## Verification

Formalized in [InfoThermo.lean](../../formal/Formal/Physics/InfoThermo.lean) and tested in [info_thermo.py](../../solved/info_thermo.py) and [test_info_thermo.py](../../tests/test_info_thermo.py).
