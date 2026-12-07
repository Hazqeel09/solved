# The kissing number in dimension 3 is 12 (Delsarte linear program with a Gram-determinant cap analysis)

## Setting

Let $E$ be a real inner product space. A **kissing set** is a finite set $S\subset E$ of unit vectors with pairwise distances $\|u-v\|\ge 1$ for $u\ne v$. Since $\|u-v\|^2 = 2-2\langle u,v\rangle$ for unit vectors, this is equivalent to $\langle u,v\rangle\le \tfrac12$ for all $u\ne v\in S$ (pairwise angles at least $60^\circ$). The kissing number of $E$ is the maximum cardinality $\kappa(E)$ of a kissing set. (Equivalently, the maximum number of unit balls with disjoint interiors touching a unit ball: the centres, rescaled by $1/2$, form a kissing set.) Only $\dim E = d$ matters, by an isometry with $\mathbb{R}^d$.

## Results

1. **(Classical; Schütte and van der Waerden 1953.)** If $\dim E = 3$ then every kissing set has at most $12$ elements, and $12$ is attained (the cuboctahedron: $(\pm1,\pm1,0)/\sqrt2$ and coordinate permutations). So $\kappa(E)=12$. Lean: `kissing_le_twelve`, `kissing_attained_twelve`, `kissing_number_three`.
2. **(Intermediate.)** For $\dim E=3$ every kissing set has at most $13$ elements (Delsarte linear program, degree 5), and at most $14$ elements (disjoint $30^\circ$ sectors and a volume count). Lean: `kissing_le_thirteen`, `kissing_le_fourteen`.
3. **(Elementary.)** $\kappa=2$ for $d=1$ and $\kappa=6$ for $d=2$, both attained. Lean: `kissing_number_one`, `kissing_number_two`.
4. **(Supporting lemmas for 1.)** The cap lemmas of Section 3 (`cap_not_four`, `cap_two`, `cap_three`) and the numeric bounds of Section 4 (`ff_nonpos`, `ff_one`, `two_pt`, `three_pt`).

The statements `kissing_hyp_1`, `kissing_hyp_2`, `kissing_hyp_3` repackage 1 and 3 in the form of the hypothesis of the nearest-neighbour in-degree bound used in the entry `noise-misspecification-confounding`; they carry no new mathematics.

## Proofs

The proof of Result 1 follows Glazyrin (arXiv:2012.15058), itself a refinement of Musin's extension of the Delsarte method. Two things differ from the paper: the constants are changed so that every inequality is a rational inequality (Section 2), and the three-point cap case is settled by Gram-determinant inequalities instead of a deformation of configurations (Section 3).

### 1. Delsarte setup (dimension 3)

Let $P_k$ be the Legendre polynomials ($P_k(1)=1$). **Addition theorem.** For $k\ge 0$ there are real homogeneous harmonic polynomials $h_{k,1},\dots,h_{k,2k+1}$ in three variables of degree $k$ and positive rationals $c_{k,b}$ with
$$P_k(\langle x,y\rangle)=\sum_{b=1}^{2k+1} c_{k,b}\,h_{k,b}(x)\,h_{k,b}(y)\qquad (\|x\|=\|y\|=1).$$
Here $h_{k,b}$ is a real basis of solid harmonics and $c_{k,b}=1/((2k+1)\,n_{k,b})$ with $n_{k,b}$ the mean square of $h_{k,b}$ on the sphere. The statement is not cited: for each degree $k\in\{1,2,3,4,5,9\}$ the generator `solved/lean_kissing.py` writes explicit $h_{k,b}$ and $c_{k,b}$ (sympy, exact rationals) and the identity is a polynomial identity in $x_1,x_2,x_3,y_1,y_2,y_3$ after homogenising with $\|x\|^2=\|y\|^2=1$; it is re-proved by `ring`. The generator is not trusted.

**Positive semidefiniteness.** For a finite $S$ of unit vectors,
$$\sum_{u,v\in S}P_k(\langle u,v\rangle)=\sum_b c_{k,b}\Big(\sum_{u\in S}h_{k,b}(u)\Big)^2\ \ge 0 .$$

**Reduction (Delsarte).** Let $f=c_0+\sum_{k\in K}c_kP_k$ with $c_0>0$, $c_k\ge0$. Then $\sum_{u,v\in S}f(\langle u,v\rangle)\ge c_0|S|^2$ (the $k=0$ term is $c_0|S|^2$ and the others are $\ge0$). If $\sum_{v\in S}f(\langle u,v\rangle)\le B$ for every $u\in S$ then $c_0N^2\le BN$, so $N\le B/c_0$.

**The $13$ bound.** Take $F(t)=(t-\tfrac12)(t+\tfrac78)^2(t+\tfrac5{16})^2$. Then $F(t)\le 0$ for $t\le \tfrac12$, and
$$F=\tfrac{22405}{98304}+\tfrac{367203}{573440}P_1+\tfrac{9161}{10752}P_2+\tfrac{4333}{5760}P_3+\tfrac37P_4+\tfrac8{63}P_5$$
(exact identity, checked by `ring`) with all coefficients positive. For a kissing set, $\langle u,v\rangle\le \tfrac12$ for $v\ne u$ gives $\sum_vF(\langle u,v\rangle)\le F(1)=\tfrac{99225}{32768}$, whence $N\le F(1)/F_0=\tfrac{59535}{4481}<13.29$, i.e. $N\le 13$.

**The $12$ certificate.** Let
$$f=c_0+c_1P_1+c_2P_2+c_3P_3+c_4P_4+c_5P_5+c_9P_9,$$
$$c_0=\tfrac{1183}{12500}=0.09464,\ c_1=\tfrac{17273741}{10^8},\ c_2=\tfrac{16564219}{5\cdot10^7},\ c_3=\tfrac{4318807}{2.5\cdot10^7},\ c_4=\tfrac{1181599}{6.25\cdot10^6},\ c_5=\tfrac{66853}{2\cdot10^7},\ c_9=\tfrac{452091}{1.25\cdot10^7}.$$
($c_1,\dots,c_9$ are Glazyrin's coefficients rounded to eight digits, $c_2=0.33128438$ etc.; $c_0$ is lowered from his $0.09465869$.) Expanded, $f$ is a degree-9 polynomial with exact rational coefficients (nonzero only in degrees $0,\dots,5,7,9$; see `f_poly` in `solved/kissing_three.py`). Numerically $f(1)=\tfrac{3124937}{3125000}=0.99997984$ and $f(-1)=0.2299806$. Set
$$B=\tfrac{12303}{10000}=1.2303,\qquad R:=B-f(1)=\tfrac{1439501}{6250000}=0.23032016.$$
Then $B/c_0=\tfrac{61515}{4732}=12.99979\ldots<13$. The paper's remark that rounding broke its equalities $f(1)=1$, $f(-1)=0.23$ is harmless here: only $B/c_0<13$ and the inequalities below are needed, and all are re-derived exactly.

**Local bound (Result 4 assembled).** For $u\in S$ and $t=\langle u,v\rangle$, $v\in S\setminus\{u\}$, we have $t\le\tfrac12$. Call $v$ a *cap point* if $t<-0.70711$ (note $0.70711^2>\tfrac12$). Then:

- (a) if $-0.70711\le t\le \tfrac12$ then $f(t)\le0$ (Section 4);
- (b) at most three cap points exist (Section 3);
- (c) the cap points contribute $\sum f(t_v)\le R$ (Sections 3 and 4).

Since the term $v=u$ contributes $f(1)$, $\sum_{v\in S}f(\langle u,v\rangle)\le f(1)+R=B$. Hence $N\le B/c_0<13$, i.e. $N\le12$.

### 2. Reduction to $\mathbb{R}^3$

Every kissing set in an inner product space $E$ with $\dim E=3$ is mapped by a linear isometry $E\simeq\mathbb{R}^3$ to a kissing set in $\mathbb{R}^3$ of equal cardinality, so it suffices to treat $\mathbb{R}^3$. Attainment of $12$: the points $(\pm1,\pm1,0)/\sqrt2$ and permutations of coordinates are twelve unit vectors and any two distinct ones have $\|u-v\|^2\ge1$ (for the unnormalised integer vectors $\|u-v\|^2\ge2$ and $\|u\|^2=2$; divide by $2$). Lean checks the finite separation on integer triples by `decide +kernel` (a kernel computation, not `native_decide`).

### 3. The cap lemmas (Gram-determinant argument)

Fix a unit vector $x$ (the point $u$) and write, for a unit vector $y$, $t_y=\langle x,y\rangle$ and $\hat y=y-t_yx\in x^\perp$. Then $\|\hat y\|^2=1-t_y^2$ and $\langle\hat y,\hat z\rangle=\langle y,z\rangle-t_yt_z$. Let $y,z,w,\dots$ be cap points with $t<-0.70711$ and pairwise $\langle y,z\rangle\le\tfrac12$.

**Sign lemma.** For two cap points, $t_yt_z>0.70711^2>\tfrac12$, so $\langle\hat y,\hat z\rangle=\langle y,z\rangle-t_yt_z\le \tfrac12-t_yt_z<0$. Write $h_{yz}:=t_yt_z-\langle y,z\rangle\ \ (\ge m_{yz}:=t_yt_z-\tfrac12>0)$, so $\langle\hat y,\hat z\rangle=-h_{yz}$.

**Parseval/Binet--Cauchy identity.** The plane $x^\perp$ is two-dimensional. Fix $Y\in x^\perp$ and put $\delta(v)=\langle v,x\times Y\rangle$ (the signed area, via the cross product in $\mathbb{R}^3$). Then $Y,x\times Y$ is an orthogonal basis of $x^\perp$ of equal lengths, and for $v,w\in x^\perp$
$$\delta(v)\delta(w)=\|Y\|^2\langle v,w\rangle-\langle v,Y\rangle\langle w,Y\rangle .$$
This is a polynomial identity in the coordinates (Lagrange/Binet--Cauchy, `parseval`, proved by `ring`).

**(i) At most three cap points (`cap_not_four`).** Suppose four cap points $y,z,w,v$. Put $Y=\hat y$ (nonzero, as $\langle\hat y,\hat z\rangle\ne0$) and $d_a=\delta(\hat a)$ for $a\in\{z,w,v\}$. The Parseval identity with $v=\hat a$, $w=\hat b$ gives $d_ad_b=\|\hat y\|^2\langle\hat a,\hat b\rangle-\langle\hat a,\hat y\rangle\langle\hat b,\hat y\rangle$. The first term is $<0$ and the second is minus a product of two negative numbers, so $d_ad_b<0$ for each of the three pairs $\{z,w\},\{z,v\},\{w,v\}$. Then $(d_zd_w)(d_zd_v)(d_wd_v)=(d_zd_wd_v)^2\ge0$, yet it is a product of three negative numbers, a contradiction. (A sign pigeonhole: three reals cannot be pairwise of opposite sign.)

**(ii) Two cap points (`cap_two`).** Cauchy--Schwarz in $x^\perp$: $\langle\hat y,\hat z\rangle^2\le(1-t_y^2)(1-t_z^2)$. Since $|\langle\hat y,\hat z\rangle|=h_{yz}\ge t_yt_z-\tfrac12>0$, $(t_yt_z-\tfrac12)^2\le(1-t_y^2)(1-t_z^2)$, which expands to
$$t_y^2-t_yt_z+t_z^2\le\tfrac34.$$

**(iii) Three cap points (`cap_three`).** Put $\sigma_1=\|\hat y\|^2$, $\sigma_2=\|\hat z\|^2$, $\sigma_3=\|\hat w\|^2$ and $h_{12}=h_{yz}$, $h_{13}=h_{yw}$, $h_{23}=h_{zw}$ (all $>0$). Three vectors in the plane $x^\perp$ have vanishing Gram determinant:
$$D(h):=\sigma_1\sigma_2\sigma_3-\sigma_2h_{13}^2-\sigma_3h_{12}^2-\sigma_1h_{23}^2-2h_{12}h_{13}h_{23}=0 .$$
To obtain this from the Parseval identity (no linear-algebra rank argument is used): with $Y=\hat y$, $d_zd_w=-\sigma_1h_{23}-h_{12}h_{13}$, $d_z^2=\sigma_1\sigma_2-h_{12}^2$, $d_w^2=\sigma_1\sigma_3-h_{13}^2$, so $(d_zd_w)^2=d_z^2d_w^2$ reads $(\sigma_1h_{23}+h_{12}h_{13})^2=(\sigma_1\sigma_2-h_{12}^2)(\sigma_1\sigma_3-h_{13}^2)$, and after cancelling the common terms this equals $\sigma_1D(h)=0$; $\sigma_1>0$ gives $D(h)=0$. Now $D$ is **decreasing** in each $h_{ij}\ge0$, and the true $h_{ij}$ dominate $m_{ij}=t_it_j-\tfrac12\ge0$ (because $\langle\cdot,\cdot\rangle\le\tfrac12$). Hence $D(m)\ge D(h)=0$ (`three_alg`). Substituting $\sigma_i=1-t_i^2$, $m_{ij}=t_it_j-\tfrac12$, a direct expansion (a `ring` identity) gives
$$D(m)=\tfrac12-Q,\qquad Q:=t_1^2+t_2^2+t_3^2-\tfrac14(t_1+t_2+t_3)^2 ,$$
so
$$Q\le\tfrac12 .$$
This inequality is the only property of the three-point configuration used downstream. (Geometrically, $Q=\tfrac12$ corresponds to $\langle y,z\rangle=\langle y,w\rangle=\langle z,w\rangle=\tfrac12$.)

### 4. Numeric bounds and certificate method

Put $g(\tau)=f(-\tau)$, $\tau=-t\in(0.70711,1]$ for cap points. All bounds below are one-variable (or, for $Q$, symmetric) polynomial inequalities with exact rational data.

**Certificate method (Bernstein).** To show a polynomial $p\ge0$ on $[a,b]$, write $p(a+(b-a)s)=\sum_i\beta_i\binom ni s^i(1-s)^{n-i}$ with $\beta_i\in\mathbb{Q}$; if all $\beta_i\ge0$ then $p\ge0$ on $[a,b]$. The generator subdivides $[a,b]$ until every piece has all $\beta_i\ge0$. Lean re-checks each piece by a `ring` identity (the Bernstein form equals $p$) followed by `positivity`; the intervals are glued by `le_total` case splits. Nothing from the Python side is trusted.

- **(a) Non-cap points, `ff_nonpos`:** $f(t)\le0$ on $[-0.70711,\tfrac12]$ ($-f$ has nonnegative Bernstein coefficients on $9$ subintervals).
- **(b) One cap point, `ff_one`:** $g(\tau)\le R$ on $[0.7071,1]$ (one Bernstein interval). With $f(1)$ this gives $f(1)+g(\tau)\le B$.
- **(c) Two cap points, `two_pt`.** First `gg_mono`: $g'\ge0$ on $[0.7071,0.966]$ (Bernstein), so $g$ is increasing there. From $\tau_1^2-\tau_1\tau_2+\tau_2^2\le\tfrac34$ (Section 3(ii)) and $\tau_1,\tau_2\ge0.7071$ the form $q(\tau_1,\tau_2)=\tau_1^2-\tau_1\tau_2+\tau_2^2$ is increasing in each variable on $[0.7,1]^2$, and $q(0.966,0.7071)>\tfrac34$; so both $\tau_i\le0.966$ (`two_le_hi`). Divide $[0.7071,0.966]$ into $40$ equal cells $[a_k,a_{k+1}]$ and, for each, choose a rational $c_k$ with $q(a_k,c_k)\ge\tfrac34$. If $\tau_1\in[a_k,a_{k+1}]$ then monotonicity of $q$ forces $\tau_2\le c_k$ (`q_strict`), and by monotonicity of $g$, $g(\tau_1)+g(\tau_2)\le g(a_{k+1})+g(c_k)$. Each of the $40$ numbers $g(a_{k+1})+g(c_k)$ is an exact rational $\le R$; the worst is $0.22357<R=0.23032$. By symmetry the case $\tau_2$ in the cell is the same.
- **(d) Three cap points, `three_pt`.** The quadratic majorant $\varphi(\tau)=0.473-1.8\tau+1.6\tau^2$ satisfies $\varphi\ge g$ on $[0.7071,1]$ (`maj_nn`, Bernstein, $3$ subintervals). Put $S=\tau_1+\tau_2+\tau_3$. Then $\sum g(\tau_i)\le 3(0.473)-1.8S+1.6\sum\tau_i^2$ and by Section 3(iii) $\sum\tau_i^2\le\tfrac12+\tfrac{S^2}4$ (note $Q$ is even in each $t_i$). The right side $3(0.473)-1.8S+1.6(\tfrac12+\tfrac{S^2}4)$ is convex in $S$, so on $S\in[3\cdot0.7071,\,2.45]$ it is at most its endpoint values $0.2006$ and $0.21$, both $\le R$. The bound $S\le 2.45$ holds because $\sum\tau_i^2\ge S^2/3$ together with $Q\le\tfrac12$ gives $S^2\le6<2.45^2$; $S\ge 3\cdot0.7071$ is the cap condition. (The margin is about $0.02$; the paper's tighter case analysis is not needed.)

Together (a)-(d) and Section 3(i) give the local bound of Section 1, hence Result 1.

### 5. The $14$ bound (sector volume)

For a unit vector $u$ let $\mathrm{sec}(u)=\{y:\|y\|<1,\ \tfrac{\sqrt3}2\|y\|<\langle y,u\rangle\}$, the open cone of half-angle $30^\circ$ around $u$ inside the unit ball. For $u\ne v$ in a kissing set the sectors are disjoint (a common point would put $u,v$ within $30^\circ+30^\circ=60^\circ$ by the triangle inequality for angles, but their angle is $\ge60^\circ$ and the cone is open). The sectors lie in the unit ball, which has volume $4\pi/3$, and each has volume $\pi(2-\sqrt3)/3$ (Fubini slicing by the coordinate along $u$). So $N\le 4/(2-\sqrt3)=4(2+\sqrt3)<14.93$, i.e. $N\le14$.

### 6. Dimensions 1 and 2

$d=1$: every unit vector is $\pm u_0$, so $N\le2$, attained by $\{u_0,-u_0\}$. $d=2$: identify $E$ with $\mathbb{C}$; split the argument range $(-\pi,\pi]$ into six arcs of length $\pi/3$; two unit vectors in the same arc have $|\arg z-\arg w|<\pi/3$, hence $\langle z,w\rangle=\cos(\arg z-\arg w)>\tfrac12$, so a kissing set has at most one point per arc, i.e. $N\le6$, attained by the sixth roots of unity.

## Verification

- **Lean 4 / Mathlib** (kernel-checked, no `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`; `#print axioms` of `kissing_le_twelve`, `kissing_number_three`, `kissing_le_thirteen`, `kissing_le_fourteen`, `kissing_number_one`, `kissing_number_two`, `kissing_hyp_1`, `kissing_hyp_2`, `kissing_hyp_3` lists only `propext`, `Classical.choice`, `Quot.sound`). Modules in `formal/Formal/Geometry/Kissing/`; see FORMALIZATION.md. The Lean files `KissingHarmonics.lean` (generated by `python -m scripts.lean_kissing`) and `KissingTwelveNumeric.lean` (generated by `python -m scripts.lean_kissing_three`) are checked for staleness in CI with `--check`.
- **Python, exact rational arithmetic** (`solved/kissing_three.py`, `solved/lean_kissing.py`; `tests/test_kissing_three.py`, `tests/test_lean_kissing.py`): the Bernstein certificates for (a)-(d) are re-verified independently of the Lean emitter, $B/c_0<13$, the cell table of (c), the endpoint values of (d); the Legendre expansion of $F$ and of $f$; the addition-theorem polynomial identities at random rational points; the generated Lean files equal the generator output. These are finite checks of the numeric inputs; they are not an independent proof of the theorem.

## Novelty and prior work

Search dated 2026-12-07 (web search; arXiv and publisher abstracts; the GitHub API for the repository below). Sources, with exact titles:

- K. Schütte, B. L. van der Waerden, "Das Problem der dreizehn Kugeln", Math. Ann. 125 (1953) 325-334 (first proof; cited from memory, not retrieved).
- J. Leech, "The problem of the thirteen spheres", Math. Gazette 40 (1956) 22-23 (sketch; cited from memory, not retrieved).
- K. M. Anstreicher, "The thirteen spheres: A new proof", Discrete Comput. Geom. 31 (2004) 613-625 (linear programming plus spherical Delaunay triangulations; title and description from search summaries; the PDF was not machine-readable here).
- O. R. Musin, "The kissing problem in three dimensions", Discrete Comput. Geom. 35 (2006) 375-384, arXiv:math/0410324 (extension of the Delsarte method; abstract read, full text not read).
- A. Glazyrin, "A short solution of the kissing number problem in dimension three", arXiv:2012.15058 (text read via the ar5iv HTML version, Section 2).
- C. Bachoc, F. Vallentin, "New upper bounds for kissing numbers from semidefinite programming", J. Amer. Math. Soc. 21 (2008) 909-924, arXiv:math/0608426 (the three-point SDP method; abstract read).
- A. Zarco, "The kissing number in dimension 3: a Lean 4 formalisation with a three-point certificate", github.com/alejandrozarco/kissing-number-3 (created 2026-10-02; Zenodo DOI 10.5281/zenodo.23100212; README read through the GitHub API).

**The theorem is classical** (Schütte and van der Waerden 1953; Leech 1956; Anstreicher 2004; Musin 2006; Glazyrin 2020). No new mathematical theorem is claimed.

**Prior formalization exists.** The Zarco repository (AI-produced, stated by its authors to be unreviewed and not peer reviewed) proves $\kappa(3)=12$ in Lean 4 with a Bachoc-Vallentin three-point semidefinite certificate for thirteen points (degree 10 polynomials, positive definite Gram blocks of sizes 56, 35 and 20, checked by `decide +kernel`) and exhibits the twelve-point configuration; its statement is on sets with `encard` in `ℕ∞` and uses distance $2$ between centres of radius-one balls. This entry is an **independent formalization by a different route**: a Musin/Glazyrin modified linear program with a degree-9 Legendre polynomial plus elementary geometry, with no semidefinite program and no `decide +kernel`. When this entry was finalized only that repository's README was read; none of its proof files was used. It adds the dimensions $1$ and $2$, the $13$ and $14$ bounds, and the kissing-hypothesis forms used elsewhere. Its priority is not claimed. The two developments were not compared line by line.

**What differs from Glazyrin's paper.** (1) The constants: $c_0$ lowered to $0.09464$ and $B=1.2303$ so that $B/c_0=12.99979<13$ and all inequalities hold in exact rational arithmetic after the paper's own rounding. (2) The three-point cap step: the paper moves the three cap points by a continuous deformation until the configuration is extremal, and there it uses the vanishing Gram determinant of four vectors to locate the extremal value $v=\beta(t)$. Here no deformation is used: the Gram determinant of the *projected* vectors in the plane $x^\perp$ yields the inequality $Q\le\tfrac12$ for every admissible configuration, and a quadratic majorant then closes the case with margin. The paper also uses a Gram determinant, so the ingredient is not new; the particular replacement (a Parseval/Binet-Cauchy derivation of $D(h)=0$, monotonicity of $D$ in the $h_{ij}$, the identity $D(m)=\tfrac12-Q$) was **not found in the sources read** (Glazyrin Section 2, the Musin and Bachoc-Vallentin abstracts, Zarco's README; Musin's and Anstreicher's full texts were not read). It may well be known; treat it as an expository variant, not a result.

Novelty classification: `known`. The searches for other formal proofs of the $d=3$ kissing number (Lean, Isabelle, Coq, HOL Light) found only the Zarco repository (given in the task description; the web search tool did not surface it). This is a search result, not proof of absence.

## Scope and limitations

- Proved in Lean: Results 1-3 and their supporting lemmas, for every real inner product space of the stated dimension. The kissing number is stated as: finite kissing sets (`IsKissingSet`, on `Finset`) have at most $12$ elements, and `IsGreatest {n | ∃ S, IsKissingSet S ∧ S.card = n} 12`. Infinite sets are not treated (in finite dimension they cannot occur, by compactness of the sphere, but that is not formalized here).
- The theorem concerns the kissing number only. The lattice kissing number, the average kissing number, the dodecahedral conjecture and higher dimensions are not treated.
- The independent-review state is pending: no human has reviewed the written proof or the Lean statements.
- The Python checks are finite computations of the numeric inputs and cannot prove the geometric lemmas.

## AI disclosure

This entry, its Lean development and its tests were produced by AI models (Claude) under the direction of the repository owner. The mathematical argument follows Glazyrin; the constants, certificates and the Gram-determinant cap lemmas were developed and checked by the AI. Statements and proofs have been kernel-checked by Lean but not reviewed by a human; the manuscript text is a draft.

## References

- A. Glazyrin, "A short solution of the kissing number problem in dimension three", arXiv:2012.15058.
- O. R. Musin, "The kissing problem in three dimensions", Discrete Comput. Geom. 35 (2006) 375-384, arXiv:math/0410324.
- K. M. Anstreicher, "The thirteen spheres: A new proof", Discrete Comput. Geom. 31 (2004) 613-625.
- K. Schütte, B. L. van der Waerden, "Das Problem der dreizehn Kugeln", Math. Ann. 125 (1953) 325-334.
- J. Leech, "The problem of the thirteen spheres", Math. Gazette 40 (1956) 22-23.
- C. Bachoc, F. Vallentin, "New upper bounds for kissing numbers from semidefinite programming", J. Amer. Math. Soc. 21 (2008) 909-924, arXiv:math/0608426.
- A. Zarco, "The kissing number in dimension 3: a Lean 4 formalisation with a three-point certificate", github.com/alejandrozarco/kissing-number-3, doi:10.5281/zenodo.23100212.
