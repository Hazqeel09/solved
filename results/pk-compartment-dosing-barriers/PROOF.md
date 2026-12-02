# Multi-Dose Pharmacokinetic Steady-State Accumulation, Loading Doses, and Therapeutic Windows

## Problem Statement

Establish five exact linear-compartment pharmacokinetic theorems for repeated IV bolus dosing ($D > 0$, volume $V > 0$, elimination rate $k > 0$, interval $\tau > 0$, decay factor $r = e^{-k\tau} \in (0, 1)$):

1. **Multi-Dose Geometric Accumulation and Peak-to-Trough Ratio.** The $n$-th peak equals $(D/V)(1 - r^n)/(1 - r) < C_{\mathrm{ss}} = (D/V)/(1 - r)$, with exact steady-state peak-to-trough ratio $C_{\mathrm{ss}}/(C_{\mathrm{ss}} r) = e^{k\tau}$.
2. **Exact Loading Dose Steady-State Attainment.** Setting $D_L = D/(1 - e^{-k\tau})$ yields $D_L/V = C_{\mathrm{ss}}$ on dose 1 and exact maintenance invariance $C_{\mathrm{ss}} r + D/V = C_{\mathrm{ss}}$.
3. **Maximum Safe Dosing-Interval Therapeutic Window Wall.** A positive maintenance dose keeping steady-state trough $\ge C_{\mathrm{eff}}$ and peak $\le C_{\mathrm{tox}}$ ($0 < C_{\mathrm{eff}} < C_{\mathrm{tox}}$) exists if and only if $\tau \le \ln(C_{\mathrm{tox}}/C_{\mathrm{eff}})/k$.
4. **Exact Half-Life Decay Law and 5-Half-Life Rule.** With $t_{1/2} = \ln 2 / k$, $e^{-k m t_{1/2}} = (1/2)^m$ and steady-state attainment after 5 half-lives equals $31/32$.
5. **Steady-State Interval AUC Invariance.** $\mathrm{AUC}_\tau = C_{\mathrm{ss}}(1 - r)/k = D/(k V) = D/\mathrm{CL}$ independently of $\tau$, while $C_{\mathrm{avg}} = D/(\mathrm{CL}\cdot\tau)$.

## Literature Context

- J. G. Wagner (1968), *Pharmacokinetics*, Annual Review of Pharmacology 8:67–94, <https://doi.org/10.1146/annurev.pa.08.040168.000435>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [PKCompartment.lean](../../formal/Formal/Biophysics/PKCompartment.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [pk_compartment.py](../../solved/pk_compartment.py); tests: [test_pk_compartment.py](../../tests/test_pk_compartment.py).
