# Optical Bloom Radius, Time-Division Strobing, and Motion-Blur Barriers

## Problem and Prior Work

Gaussian optical point-spread functions, shot-noise-limited pulsed illumination, and exposure-induced motion blur govern high-speed optical detection and tracking (Saleh & Teich 1991, [doi:10.1002/0471213748](https://doi.org/10.1002/0471213748)).

## Main Theorems

1. **Gaussian PSF Halo Bloom Radius**: For $0 < I_{\mathrm{th}} < I_p$, $\sigma > 0$, and $r \ge 0$, $I_p \exp(-r^2/(2\sigma^2)) \le I_{\mathrm{th}} \iff r \ge \sigma \sqrt{2 \ln(I_p / I_{\mathrm{th}})}$.
2. **Time-Division Multiplexed Strobe Disjointness**: Exposure windows $[t_0, t_0 + w)$ and $[t_0 + w + g, \dots)$ with guard $g \ge 0$ satisfy $t_1 < t_2$, preventing simultaneous emitter bloom overlap.
3. **Average-Power Strobe SNR Boost**: Compressing fixed average pulse energy $P_{\mathrm{avg}} T$ into duty cycle $d \in (0, 1)$ against continuous background $B > 0$ boosts ambient-shot-noise SNR by exact factor $1/\sqrt{d} > 1$.
4. **Darkfield Contrast Dominance**: Lowering background radiance $0 < B_1 < B_2$ at fixed signal $S > 0$ strictly increases both Weber contrast $S/B$ and Michelson contrast $S/(S + 2B)$.
5. **Motion-Blur Exposure Ceiling**: For image speed $v > 0$ and blur limit $p_b > 0$, $v t_{\mathrm{exp}} \le p_b \iff t_{\mathrm{exp}} \le p_b / v$, halving under doubled target speed.

## Verification

Formalized in [OpticalStrobe.lean](../../formal/Formal/Physics/OpticalStrobe.lean) and tested in [optical_strobe.py](../../solved/optical_strobe.py) and [test_optical_strobe.py](../../tests/test_optical_strobe.py).
