# Acoustic Startle Horizons, Closing-Speed Stealth, and Dipole Scaling

## Problem and Prior Work

Aerodynamic sound generation by rotating lifting surfaces obeys dipole sixth-power velocity scaling (Lighthill 1952, [doi:10.1098/rspa.1952.0060](https://doi.org/10.1098/rspa.1952.0060)), while spherical acoustic spreading sets an exact startle-detection horizon governing closing-speed interception races against reactive agents.

## Main Theorems

1. **Spherical Inverse-Distance Pressure Decay**: For $p_0, r_0, r_1 < r_2$, $p(r) = p_0(r_0/r)$ satisfies $p(2r_1) = p(r_1)/2$, strict decay in $r$, and inverse-square intensity $(p(r_1)/p_0)^2 = (r_0/r_1)^2$.
2. **Exact Acoustic Startle Horizon**: $p_0(r_0/r) \ge p_{\mathrm{th}} \iff r \le R_s = r_0(p_0/p_{\mathrm{th}})$, with equality at $R_s$.
3. **Closing-Speed Stealth Criterion**: For closing speed $v_c > 0$ and reaction latency $t_r > 0$, $R_s / v_c \le t_r \iff R_s \le v_c t_r$, enforcing zero post-reaction evasion window $\max(R_s/v_c - t_r, 0) = 0$.
4. **Post-Startle Evasive Displacement**: Whenever $t_r < R_s / v_{c2} < R_s / v_{c1}$, evasive displacement $\frac{1}{2} a_e (R_s/v_c - t_r)^2$ is strictly positive and strictly decreases with higher closing speed.
5. **Dipole Sixth-Power Scaling**: For $P(\Omega) = C \Omega^6$, halving $\Omega$ cuts acoustic power by exact factor $64$, and scaling by $\alpha$ scales power by $\alpha^6$.

## Verification

Formalized in [AcousticStealth.lean](../../formal/Formal/Physics/AcousticStealth.lean) and tested in [acoustic_stealth.py](../../solved/acoustic_stealth.py) and [test_acoustic_stealth.py](../../tests/test_acoustic_stealth.py).
