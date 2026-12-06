# Maximal-energy integral circulant graphs with two symbolic primes

**Status:** every row below is a kernel-checked Lean theorem; see the [statement correspondence](FORMALIZATION.md). Independent mathematical review is pending. A formal proof does not make a statement new; novelty is assessed under *Prior work*.

## Statement

For $n\ge2$ and a set $S$ of proper divisors of $n$, the integral circulant graph $\mathrm{ICG}(n,S)$ has vertex set $\mathbb Z_n$, with $x\sim y$ iff $\gcd(x-y,n)\in S$; its energy is the sum of the absolute values of the eigenvalues of its adjacency matrix.

**Theorem.** For each row, let $p,q$ be distinct primes in the stated range. For every set $S$ of proper divisors of $n$ (the empty set included), $E(\mathrm{ICG}(n,S))$ is at most the listed polynomial in $p,q$, with equality exactly for the listed sets. Rows come in pairs for $p<q$ and $p>q$. For $2p^2q$ and $2p^3q$ with $p>q$ the maximiser depends on the primes. Those rows list candidate sets with their energies $E_j$: each candidate has energy $E_j$, and every other $S$ has energy below some $E_j$. The maximal energy is therefore $\max_jE_j$, attained exactly by the candidates whose energy equals it.

<!-- BEGIN GENERATED MULTI TABLE -->

| Order | Primes | Maximal energy | Maximising divisor sets | Lean theorem |
|---|---|---|---|---|
| $2pq$ | $3\le p<q$ | $10pq-12p-6q+8$ | $\{1,p,2p,2q\}$; $\{1,2,2p,pq\}$; $\{2,p,2p,q\}$ | `energy_2_p_q_lt` |
| $2pq$ | $3\le q<p$ | $10pq-6p-12q+8$ | $\{1,2p,q,2q\}$; $\{1,2,2q,pq\}$; $\{2,p,q,2q\}$ | `energy_2_p_q_gt` |
| $3pq$ | $5\le p<q$ | $24pq-30p-30q+40$ | $\{1,3p,3q,pq\}$ | `energy_3_p_q_lt` |
| $3pq$ | $5\le q<p$ | $24pq-30p-30q+40$ | $\{1,3p,3q,pq\}$ | `energy_3_p_q_gt` |
| $4pq$ | $3\le p<q$ | $38pq-48p-48q+64$ | $\{1,2,4p,4q,pq,2pq\}$ | `energy_4_p_q_lt` |
| $4pq$ | $3\le q<p$ | $38pq-48p-48q+64$ | $\{1,2,4p,4q,pq,2pq\}$ | `energy_4_p_q_gt` |
| $2p^{2}q$ | $3\le p<q$ | $16p^{2}q-20p^{2}-12pq+16p-6q+8$ | $\{1,p,2p,2p^{2},2q,p^{2}q\}$ | `energy_2_p2_q_lt` |
| $2p^{2}q$ | $3\le q<p$ | $\max\{E_1,E_2\}$ | $\{1,2,p^{2},2p^{2},q,2pq,p^{2}q\}$ with $E_1=16p^{2}q-10p^{2}-24pq+16p+12q-8$; $\{1,p,2p,2p^{2},2q,p^{2}q\}$ with $E_2=16p^{2}q-20p^{2}-12pq+16p-6q+8$ | `energy_2_p2_q_gt` |
| $9pq$ | $5\le p<q$ | $112pq-140p-140q+180$ | $\{1,9,3p,3q,pq\}$; $\{3,p,9p,q,9q,3pq\}$ | `energy_9_p_q_lt` |
| $9pq$ | $5\le q<p$ | $112pq-140p-140q+180$ | $\{1,9,3p,3q,pq\}$; $\{3,p,9p,q,9q,3pq\}$ | `energy_9_p_q_gt` |
| $3p^{2}q$ | $5\le p<q$ | $38p^{2}q-48p^{2}-58pq+76p+28q-36$ | $\{1,3p,p^{2},3q,pq\}$; $\{3,p,3p^{2},q,3pq,p^{2}q\}$ | `energy_3_p2_q_lt` |
| $3p^{2}q$ | $5\le q<p$ | $38p^{2}q-48p^{2}-58pq+76p+28q-36$ | $\{1,3p,p^{2},3q,pq\}$; $\{3,p,3p^{2},q,3pq,p^{2}q\}$ | `energy_3_p2_q_gt` |
| $2p^{3}q$ | $3\le p<q$ | $22p^{3}q-28p^{3}-18p^{2}q+24p^{2}-12pq+16p+6q-8$ | $\{1,2,p,2p^{3},2pq,p^{2}q,2p^{2}q,p^{3}q\}$ | `energy_2_p3_q_lt` |
| $2p^{3}q$ | $3\le q<p$ | $\max\{E_1,E_2,E_3,E_4\}$ | $\{1,2p,p^{2},2p^{3},q,2q,p^{2}q,2p^{2}q\}$ with $E_1=22p^{3}q-14p^{3}-36p^{2}q+24p^{2}+24pq-16p-12q+8$; $\{1,2,p,2p^{3},2pq,p^{2}q,2p^{2}q,p^{3}q\}$ with $E_2=22p^{3}q-28p^{3}-18p^{2}q+24p^{2}-12pq+16p+6q-8$; $\{1,2,p^{2},2p^{2},2q,pq,2p^{2}q,p^{3}q\}$ with $E_3=22p^{3}q-14p^{3}-36p^{2}q+24p^{2}+24pq-16p-12q+8$; $\{2,p,2p^{2},p^{3},q,2q,p^{2}q,2p^{2}q\}$ with $E_4=22p^{3}q-14p^{3}-36p^{2}q+24p^{2}+24pq-16p-12q+8$ | `energy_2_p3_q_gt` |
| $6pq$ | $5\le p<q$ | $66pq-84p-84q+112$ | $\{1,2,3,6p,6q,pq,2pq,3pq\}$ | `energy_6_p_q_lt` |
| $6pq$ | $5\le q<p$ | $66pq-84p-84q+112$ | $\{1,2,3,6p,6q,pq,2pq,3pq\}$ | `energy_6_p_q_gt` |
| $15pq$ | $7\le p<q$ | $252pq-324p-324q+428$ | $\{1,15,3p,5p,3q,5q,pq\}$; $\{3,5,p,15p,q,15q,3pq,5pq\}$ | `energy_15_p_q_lt` |
| $15pq$ | $7\le q<p$ | $252pq-324p-324q+428$ | $\{1,15,3p,5p,3q,5q,pq\}$; $\{3,5,p,15p,q,15q,3pq,5pq\}$ | `energy_15_p_q_gt` |
| $35pq$ | $3\le p<q,\ p,q\notin\{5,7\}$ | $844pq-1092p-1092q+1436$ | $\{1,35,5p,7p,5q,7q,pq\}$; $\{5,7,p,35p,q,35q,5pq,7pq\}$ | `energy_35_p_q_lt` |
| $35pq$ | $3\le q<p,\ p,q\notin\{5,7\}$ | $844pq-1092p-1092q+1436$ | $\{1,35,5p,7p,5q,7q,pq\}$; $\{5,7,p,35p,q,35q,5pq,7pq\}$ | `energy_35_p_q_gt` |

<!-- END GENERATED MULTI TABLE -->

The table and the Lean theorems are generated from `checks/expected/icg-families.json` by `python -m scripts.lean_icg_families`.

## Method

1. **Spectral bridge for $k$ primes.** `Solved.ICG.Multi.energy_icgAdj_multi` proves, for pairwise distinct primes $r_0,\dots,r_{k-1}$, that the energy of $\mathrm{ICG}(\prod r_i^{a_i},S)$ is $\sum_u\bigl|\sum_c[\prod r_i^{c_i}\in S]\prod_i T(r_i,a_i,u_i,c_i)\bigr|$ over the exponent box, with local Ramanujan factors $T$. It generalizes H. Dong's two-prime bridge, reusing its circulant-spectrum and character-sum lemmas, and replaces the two-prime steps by inclusion–exclusion over subsets of the primes.
2. **Regions.** On $p<q$ the substitution $p=p_0+x$, $q=p_0+2+x+y$ covers every pair of distinct odd primes $p_0\le p<q$ by $x,y\ge0$; on $p>q$, $q=q_0+y$ and $p=q_0+2+x+y$. Every cell contribution becomes a polynomial in $x,y$, and a polynomial with nonnegative coefficients and a positive constant term is positive on the region.
3. **Search.** The same proved packed branch-and-bound as for $2^ap^b$ runs on the coefficient tables, with monomial weights $x^iy^j$; the maximisers' exact energies are checked by coefficient signs.
4. **Candidate regions.** For $2p^2q$ and $2p^3q$ with $p>q$, `certifyMax` runs the search against one candidate energy $E_{i_0}$, allowing every candidate and a list of residual sets to survive. For each residual set $R$ the kernel checks that $8$ times its coefficientwise absolute energy bound is below a mixture $\sum_jm_jE_j$ with $\sum_jm_j=8$, $m_j\ge0$, so $E(R)<\max_jE_j$. For $2p^2q$ no residual sets remain; for $2p^3q$ seven remain, five bounded by $E_2$ alone and two by $(E_1+3E_2)/4$.

The twenty certificates check in about two minutes.

## Which candidate wins for $2p^2q$

**Corollary.** Let $p,q$ be primes with $3\le q<p$, and put $A=\{1,2,p^2,2p^2,q,2pq,p^2q\}$ and $B=\{1,p,2p,2p^2,2q,p^2q\}$. Then $E(A)-E(B)=2(5p^2-6pq+9q-8)$, and $5p^2-6pq+9q-8\ne0$. If it is positive, $A$ is the unique maximiser; if negative, $B$ is. Both cases occur: $A$ wins at $(p,q)=(5,3)$, and $B$ at $(103,101)$.

*Packaged Lean statement:* `sign_rule_2_p2_q` proves, for all primes $3\le q<p$ and every set $S$ of proper divisors of $2p^2q$ and with no sign hypothesis, that $5p^2+9q\ne6pq+8$, $E(S)\le\texttt{maxEnergy2p2q}(p,q)$, and equality holds iff $S=\texttt{maxSet2p2q}(p,q)$; here the maximal energy and set are $E(A)$ and $A$ if $5p^2-6pq+9q-8>0$ and $E(B)$ and $B$ otherwise.

*Proof* (`sign_rule_2_p2_q`, from `ratio_ne_zero`, `energy_2_p2_q_gt_A`, `energy_2_p2_q_gt_B`). The difference is a polynomial identity. A zero would give $(2p-3)(12q-10p-15)=13$ with $2p-3\ge7$, so $2p-3=13$ and $p=8$, which is not prime. The rest follows from the candidate row. $\square$

**Corollary.** Let $p,q$ be primes with $3\le q<p$ and $n=2p^3q$. Three candidates, $A_1=\{1,2p,p^2,2p^3,q,2q,p^2q,2p^2q\}$, $A_2=\{1,2,p^2,2p^2,2q,pq,2p^2q,p^3q\}$ and $A_3=\{2,p,2p^2,p^3,q,2q,p^2q,2p^2q\}$, share the energy $E_1$; the fourth is $B=\{1,2,p,2p^3,2pq,p^2q,2p^2q,p^3q\}$ with energy $E_2$. Then $E_1-E_2=2(7p^3-9p^2q+18pq-16p-9q+8)$, which never vanishes. If it is positive, the maximisers are exactly $A_1,A_2,A_3$; if negative, $B$ is the unique maximiser. $A$ wins at $(5,3)$ and $B$ at $(103,101)$.

*Packaged Lean statement:* `sign_rule_2_p3_q` proves, for all primes $3\le q<p$ and every set $S$ of proper divisors of $2p^3q$, that $7p^3+18pq+8\ne9p^2q+16p+9q$, $E(S)\le\texttt{maxEnergy2p3q}(p,q)$, and equality holds iff `IsMaxSet2p3q p q S`, that is $S\in\{A_1,A_2,A_3\}$ when the difference is positive and $S=B$ when it is negative.

*Proof* (`sign_rule_2_p3_q`, from `ratio3_ne_zero`, `energy_2_p3_q_gt_A`, `energy_2_p3_q_gt_B`). A zero would give $(p-1)\bigl(9q(p-1)-7p^2-7p+9\bigr)=-1$ with $p-1\ge3$. $\square$

## Trusted base

The Lean kernel, Mathlib and Dong's bridge lemmas; every registered theorem depends only on `propext`, `Classical.choice` and `Quot.sound` ([axiom audit](../../formal/FormalTests/Axioms.lean)); no `native_decide`. The certificate generator is not trusted: wrong data makes the kernel reject a certificate. Tests compare the generated data at concrete prime pairs with exhaustive search using the definitional energy formula. An independent oracle, `tests/test_icg_spectrum.py`, computes energies from the actual adjacency spectrum (interval arithmetic on the cosine sums of the circulant matrix, each eigenvalue enclosure required to contain exactly one integer) and not from Ramanujan sums. It reproduces the formula for every divisor set of the orders 2, 3, 4, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24 and 30, the k-prime formula on random sets of orders 36 to 105, the candidate energies and the winner of $2p^2q$ at $(p,q)=(5,3),(7,3),(7,5)$ over all 2,047 sets (A wins at each), the four candidate energies and the three maximisers of $2p^3q$ at $(5,3)$ over all 32,768 sets, and the three maximisers of $2pq$ for $q<p$. This is finite evidence at small primes, not a proof; the Lean theorems cover all primes.

## Prior work

Literature checked 27 November 2026; see the [companion entry](../icg-energy-exceptional-orders/PROOF.md) for the sources.

- Jiang and Yang [JY26a] settle odd orders with odd total exponent when every prime with an odd exponent is at least 5; $3pq$ is outside that range because 3 has an odd exponent. [JY26b] treats two primes with exponents of equal parity.
- T. A. Le and J. W. Sander, *Extremal energies of integral circulant graphs via multiplicativity*, Linear Algebra Appl. 437 (2012) 1408-1421 (DOI 10.1016/j.laa.2012.04.012), with its companion *Convolutions of Ramanujan sums and integral circulant graphs*, Int. J. Number Theory 8 (2012) 1777-1788 (DOI 10.1142/S1793042112501023), were not read directly (the publisher refused automated access on 6 December 2026); they were assessed through the survey X. Liu, S. Zhou, *Eigenvalues of Cayley graphs*, arXiv:1809.09829, Section 6.2 (Theorems 137-140), which reports them theorem by theorem. According to the survey, Le and Sander determine the maximum $\widetilde E_{\max}(n)=\prod_i\theta(p_i^{\alpha_i})$ over multiplicative loop-free divisor sets (a set is multiplicative if it is the product of its projections onto the prime-power parts) together with its maximisers, the corresponding minimum $2n(1-1/p_1)$, and bounds $\widetilde E_{\max}\le E_{\max}\le\tau(n)\widetilde E_{\max}$; the survey's account of these results contains no determination of $E_{\max}$ for a non-prime-power order, so they do not appear to anticipate the maximisers here. This is a second-hand reading. As a check, none of the maximisers and candidates in this entry is a multiplicative set (`MultiplicativeSetTests` in `tests/test_icg_spectrum.py`).
- W. Garcia, *Energy Maximization for Integral Circulant Graphs of Square-Free Order n = pqr*, Zenodo, 2 December 2026, doi:10.5281/zenodo.24763575 (preprint, DataCite record verified 6 December 2026), proves that for odd primes $p<q<r$ the unique maximiser is $\{1,pq,pr,qr\}$. For $p=3$ and $5\le q<r$ this is the $3pq$ row of this entry (`energy_3_p_q_lt`, `energy_3_p_q_gt`). Our certificate was recorded on 27 November 2026, before Garcia's note, and the two treatments are independent as far as we know; Garcia's is a Ramanujan-sum comparison of 128 sets, ours is Lean-verified. The $3pq$ row is therefore not new in the sense of first treatment alone.

We found no earlier determination of the maximisers for these orders, which have three or four prime factors; the search may be incomplete.

## Reproduction

```sh
python -m scripts.lean_icg_families --check
python -m unittest tests.test_lean_icg
cd formal && lake exe cache get && lake build
```

## References

- [JY26a] J. Jiang, C. Yang, Ramanujan transforms and maximum energy of odd-total-exponent integral circulants, arXiv:2608.29523, <https://arxiv.org/abs/2608.29523>.
- [JY26b] J. Jiang, C. Yang, Maximum energy of integral circulant graphs with same-parity exponents, arXiv:2610.36883, <https://arxiv.org/abs/2610.36883>.
- [G26] W. Garcia, Energy Maximization for Integral Circulant Graphs of Square-Free Order n = pqr, Zenodo, 2 December 2026, <https://doi.org/10.5281/zenodo.24763575>.
- [LS12] T. A. Le, J. W. Sander, Extremal energies of integral circulant graphs via multiplicativity, Linear Algebra Appl. 437 (2012) 1408-1421, <https://doi.org/10.1016/j.laa.2012.04.012>; assessed through [LZ18] X. Liu, S. Zhou, Eigenvalues of Cayley graphs, <https://arxiv.org/abs/1809.09829>.
- H. Dong, ai4math-results, Lean sources at <https://github.com/Horace-Maxwell/ai4math-results/tree/6334a95f2e0c2396f492f3476c1d4ce80e4106ab/lean>.
