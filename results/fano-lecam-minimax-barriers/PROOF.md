# Le Cam, Pinsker, Fano and Assouad Lower Bounds on Finite Spaces

## Setting

All observation spaces are finite. A distribution is a mass function $p:\alpha\to\mathbb R_{\ge0}$ with $\sum p=1$.
Definitions:

- $\mathrm{TV}(p,q)=\tfrac12\sum_x|p(x)-q(x)|$;
- $\mathrm{KL}(p\|q)=\sum_x p(x)\ln(p(x)/q(x))$ with the convention that terms with $p(x)=0$ vanish; it is only used when $q(x)>0$ wherever $p(x)>0$;
- $\mathrm{kl}(a\|b)=a\ln\frac ab+(1-a)\ln\frac{1-a}{1-b}$;
- a test is $\varphi:\alpha\to[0,1]$ and its error sum is $\sum(1-\varphi)p+\sum\varphi q$.

Decision rules and estimators are deterministic maps from the observation space. Fano's inequality is stated for the uniform prior on $M\ge2$ hypotheses; Assouad's lemma for the hypercube $\{0,1\}^d$ with Hamming loss. No modelling assumption is taken as a hypothesis: Pinsker's inequality, Le Cam's inequality and data processing are repository theorems (`Solved.Stats.two_mul_finTV_sq_le_finKL`, `le_cam_two_point`, `binKL_le_finKL`, `finKL_iid` in `Divergence.lean`), and $h(a)\le\ln2$ is Mathlib's `Real.binEntropy_le_log_two`.

## Results

1. **Le Cam two-point bound** (Le Cam 1973; Tsybakov 2009, Thm 2.2). For distributions $p,q$, $\Delta>0$ and risk indicators $e_0,e_1\ge0$ with $e_0+e_1\ge1$: $\max(\Delta\sum p e_0,\ \Delta\sum q e_1)\ge\frac\Delta2(1-\mathrm{TV}(p,q))$. Lean: `Formal.Stats.FanoLeCam.lecam_two_point_lb`.
2. **Le Cam with Pinsker** (Pinsker 1964; Tsybakov 2009, Lemma 2.5). If $q>0$ on $\{p>0\}$, then for every test $\varphi$: $1-\sqrt{\mathrm{KL}(p\|q)/2}\le\sum(1-\varphi)p+\sum\varphi q$. Lean: `Formal.Stats.FanoLeCam.lecam_pinsker_kl`.
3. **Fano's inequality** (Fano 1961; Cover and Thomas 2006, Thm 2.10.1; Tsybakov 2009, Cor. 2.6). For $M\ge2$ distributions $p_1,\dots,p_M$ on a finite $Y$, $\bar p=\frac1M\sum p_i$, $I=\frac1M\sum_i\mathrm{KL}(p_i\|\bar p)$ and every rule $\psi:Y\to\{1..M\}$, the average error $P_e=\frac1M\sum_i p_i(\psi(Y)\ne i)$ satisfies $P_e\ge1-\frac{I+\ln2}{\ln M}$. Lean: `Formal.Stats.FanoLeCam.fano_inequality`; helper `binKL_ge_mul_log_sub_log_two`: $a\ln(1/b)-\ln2\le\mathrm{kl}(a\|b)$ for $a\in[0,1]$, $b\in(0,1)$.
4. **Assouad's lemma** (Assouad 1983; Tsybakov 2009, Thm 2.12). Let $P_\omega$, $\omega\in\{0,1\}^d$, be distributions on a finite $Y$, and suppose $\delta\le1-\mathrm{TV}(P_\omega,P_{\omega'})$ whenever $\omega,\omega'$ differ in one coordinate. Then every estimator $\psi:Y\to\{0,1\}^d$ has some $\omega$ with Hamming risk $\sum_yP_\omega(y)\,\#\{j:\psi(y)_j\ne\omega_j\}\ge\frac d2\delta$. Lean: `Formal.Stats.FanoLeCam.assouad_hypercube`.
5. **$n$-sample Le Cam bound and sample wall.** With $p,q$ as in 2 and any test $\varphi$ of the $n$-fold product laws: $1-\sqrt{n\,\mathrm{KL}(p\|q)/2}\le\sum(1-\varphi)p^{\otimes n}+\sum\varphi q^{\otimes n}$ (`lecam_iid_pinsker`). If moreover $\mathrm{KL}(p\|q)\le\kappa\Delta^2$ ($\kappa,\Delta>0$) and the SUM of type I and type II errors is at most $1/2$ (not each error), then $n\ge1/(2\kappa\Delta^2)$ (`kl_sample_wall`). Lean: `Formal.Stats.FanoLeCam.lecam_iid_pinsker`, `Formal.Stats.FanoLeCam.kl_sample_wall`.

## Proofs

**1.** Write $\min(p,q)=(p+q-|p-q|)/2$, so $\sum\min(p,q)=1-\mathrm{TV}$. Pointwise $\min(p,q)\le\min(p,q)(e_0+e_1)\le pe_0+qe_1$. Hence $\sum pe_0+\sum qe_1\ge1-\mathrm{TV}$ and the maximum of the two is at least half the sum.

**2.** Pinsker gives $2\mathrm{TV}^2\le\mathrm{KL}$, so $\mathrm{TV}\le\sqrt{\mathrm{KL}/2}$. Le Cam's inequality for tests, $1-\mathrm{TV}\le\sum(1-\varphi)p+\sum\varphi q$ (proof: $\sum\varphi(p-q)\le\mathrm{TV}$ because $|\varphi-\frac12|\le\frac12$ and $\sum(p-q)=0$), finishes.

**3.** Put $J(i,y)=p_i(y)/M$ and $Q(i,y)=\bar p(y)/M$, both distributions on $\{1..M\}\times Y$, with $Q>0$ wherever $J>0$. Their KL divergence is $\sum_{i,y}\frac{p_i(y)}M\ln\frac{p_i(y)}{\bar p(y)}=I$. Let $\varphi(i,y)=\mathbf 1[\psi(y)=i]$. Then $\sum\varphi J=1-P_e$ and $\sum\varphi Q=\sum_y\bar p(y)/M=1/M$ (for each $y$ exactly one $i$ has $\psi(y)=i$). The data processing inequality (`binKL_le_finKL`, which needs $0<1/M<1$, true for $M\ge2$) gives $\mathrm{kl}(1-P_e\|1/M)\le I$. Writing $\mathrm{kl}(a\|b)=-h(a)+a\ln\frac1b+(1-a)\ln\frac1{1-b}$ with binary entropy $h(a)\le\ln2$ and $\ln\frac1{1-b}\ge0$ gives $\mathrm{kl}(a\|b)\ge a\ln\frac1b-\ln2$. With $a=1-P_e$, $b=1/M$: $(1-P_e)\ln M\le I+\ln2$, and dividing by $\ln M>0$ gives the claim. (Standard proof: Cover and Thomas 2006, Sect. 2.10; the data-processing route is Tsybakov 2009, Sect. 2.7.1.)

**4.** For each coordinate $j$ let $A_j(\omega)=\sum_yP_\omega(y)\mathbf 1[\psi(y)_j\ne\omega_j]$; the Hamming risk is $\sum_jA_j(\omega)$. Let $\omega^{(j)}$ be $\omega$ with coordinate $j$ flipped. Apply Le Cam's test inequality to $P_\omega,P_{\omega^{(j)}}$ with $\varphi(y)=\mathbf 1[\psi(y)_j=\omega_j]$: $A_j(\omega)+A_j(\omega^{(j)})\ge1-\mathrm{TV}\ge\delta$. Summing over all $\omega$ and using that $\omega\mapsto\omega^{(j)}$ is a bijection, $2\sum_\omega A_j(\omega)\ge2^d\delta$. Summing over $j$, $\sum_\omega\sum_jA_j(\omega)\ge2^d\frac d2\delta$, so some $\omega$ has risk at least $\frac d2\delta$ (a maximum is at least an average).

**5.** KL tensorization $\mathrm{KL}(p^{\otimes n}\|q^{\otimes n})=n\,\mathrm{KL}(p\|q)$ (`finKL_iid`) and result 2 for the product laws give the first claim. If the sum of type I and type II errors is at most $1/2$ then $\frac12\le\sqrt{n\,\mathrm{KL}/2}\le\sqrt{n\kappa\Delta^2/2}$, so $n\kappa\Delta^2\ge\frac12$.

## Novelty and prior work

Known. Every result is established: Le Cam 1973; Fano 1961 and Cover and Thomas 2006 (Thm 2.10.1); Assouad 1983; Pinsker 1964; Tsybakov 2009 (Ch. 2). The entry is a formalization on finite spaces. The data-processing proof of Fano is the textbook route. Checked on 2026-12-06: Mathlib has no Fano inequality or Assouad lemma (a text search finds only unrelated uses of the names); no other module of this repository states them.

## Verification

Lean: [FanoLeCam.lean](../../formal/Formal/Stats/FanoLeCam.lean), importing [Divergence.lean](../../formal/Formal/Stats/Divergence.lean). Python: [fano_lecam.py](../../solved/fano_lecam.py) with [test_fano_lecam.py](../../tests/test_fano_lecam.py) checks, with exact rational arithmetic and `mpmath.iv` intervals:

- Le Cam: the minimum error sum over all $2^n$ deterministic tests equals $1-\mathrm{TV}$ (brute force), randomized tests respect the bound.
- Pinsker floor against the exact optimum.
- Fano: the exact MAP error agrees with a brute-force minimum over all decision rules, the Fano floor lies below every rule's error on random channels (including zero entries), plus the uninformative and noiseless boundary cases.
- Assouad: brute-force minimax Hamming risk over all estimators on product-Bernoulli families for $d=1,2$ is at least the floor, with equality for $d=1$; every estimator has a vertex at or above the floor.
- Sample wall: exact binomial TV gives the true sample complexity, which is at least $1/(2\kappa\Delta^2)$.

## Scope and limitations

- Finite observation spaces, deterministic decision rules and estimators. Randomized estimators and infinite spaces are not formalized.
- Fano is the form with $\ln2$ (no $\ln(M-1)$ term), under the uniform prior. The sharper form $h(P_e)+P_e\ln(M-1)\ge H(V|Y)$ is not claimed.
- No sharpness or optimality is claimed. (The tests observe equality in Result 4 for $d=1$ in one product family; that is an observation, not a theorem.)
- Minimax statements are stated as "some $\omega$ has risk at least ..." (a lower bound on the maximum risk).
