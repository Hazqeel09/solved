# SE(d) local frames: FAPE invariance, chirality, softmax Invariant Point Attention, and the additive-versus-pairwise obstruction

## Setting

- A rigid frame is a pair $T = (R, t)$ with $R \in \mathbb{R}^{d\times d}$, $R^\top R = I$, $t \in \mathbb{R}^d$. It acts by $T\circ x = Rx + t$; the local coordinates of a global point are $T^{-1}\circ x = R^\top(x - t)$.
- A global rigid motion is $G = (Q, a)$ with $Q^\top Q = I$. It acts on a frame by $(R, t) \mapsto (QR, Qt + a)$ and on points by $x \mapsto Qx + a$. Theorems 2 and 4 hold for every orthogonal $Q$, reflections included; the statements are about frames *transformed* by $G$, not about frames re-derived from a reflected structure (which AlphaFold's frame construction does not map to $QR_i$ for a reflection).
- Invariant Point Attention (IPA, AlphaFold 2 Supplementary Information §1.8.2, Algorithm 22), single head: residues $j = 1..n$ with frames $T_j = (R_j, t_j)$; invariant scalar queries and keys $q_i, k_j \in \mathbb{R}^c$; invariant pair bias $b_{ij} \in \mathbb{R}$; local query, key and value points $\tilde q_i^p, \tilde k_j^p \in \mathbb{R}^d$ ($p \le P$), $\tilde v_j^p$ ($p \le P'$). With real parameters $\alpha, \gamma$:
  $$\ell_{ij} = \alpha\langle q_i, k_j\rangle + b_{ij} - \gamma\sum_{p}\|T_i\circ\tilde q_i^p - T_j\circ\tilde k_j^p\|^2,\qquad a_{ij} = \frac{e^{\ell_{ij}}}{\sum_{j'}e^{\ell_{ij'}}},$$
  $$o_i^p = \sum_j a_{ij}\,(T_j\circ\tilde v_j^p),\qquad \tilde o_i^p = T_i^{-1}\circ o_i^p .$$
  In Algorithm 22 line 7 the logit is $w_L\bigl(c^{-1/2}\langle q_i,k_j\rangle + b_{ij} - \tfrac{\gamma^h w_C}{2}\sum_p\|\cdot\|^2\bigr)$, so $\alpha = w_L c^{-1/2}$, $\gamma = w_L\gamma^h w_C/2$ and $b$ absorbs $w_L$. Only the invariance structure matters here; no values of the constants are used. Multiple heads and the output linear layer (line 11) act on invariant or equivariant quantities and are not modelled.
- Frame-Aligned Point Error (AlphaFold 2 SI §1.9.2, Algorithm 28): with predicted frames/points $(T_i, x_j)$ and true frames/points $(\hat T_i, \hat x_j)$, $d_{ij} = \sqrt{\|T_i^{-1}\circ x_j - \hat T_i^{-1}\circ\hat x_j\|^2 + \varepsilon}$ and the loss is a normalised sum of $\min(d_{\mathrm{clamp}}, d_{ij})$. We prove invariance of the unnormalised sum (the normalising constants do not depend on the motions).
- Monge obstruction: $M \in \mathbb{R}^{n\times n}$, an additive model $f(i) + g(j)$, indices $i_1, i_2, j_1, j_2$ and $\Delta = M_{i_1j_1} + M_{i_2j_2} - M_{i_1j_2} - M_{i_2j_1}$.
- No modelling assumptions beyond the definitions above.

## Results

1. (Textbook.) For orthogonal $R_1, R_2$: composition law $(R_1R_2, R_1t_2 + t_1)\circ x = T_1\circ(T_2\circ x)$; $T^{-1}$ is a two-sided inverse of $T$; and $\|T\circ x - T\circ y\|^2 = \|x - y\|^2$. Lean: `Formal.Geometry.SE3Frames.se3_group_action_laws`.
2. (AF2 SI §1.9.2, the invariance remark.) Applying independent global rigid motions $(Q,a)$ to the predicted frames and points and $(Q',a')$ to the true frames and points leaves every local coordinate $T_i^{-1}\circ x_j$, $\hat T_i^{-1}\circ\hat x_j$ and the clamped FAPE sum unchanged, for every clamp value and every $\varepsilon$. Lean: `fape_se3_invariance`.
3. (Elementary.) For orthogonal $Q$: $\det Q = \pm 1$; $\det(QM) = \det M$ if $\det Q = 1$ and $\det(QM) = -\det M$ if $\det Q = -1$, so $\det(QM) \ne \det M$ when $\det M \ne 0$. Combined with Result 1 (isometry), a reflection preserves all pairwise distances but flips signed volumes. Lean: `reflection_signed_vol_flip` (with `se3_group_action_laws` for the distances). Consequence: features that are functions of pairwise distances alone cannot distinguish a configuration from its mirror image.
4. (a) (Elementary lemma.) For fixed weights $\alpha_j$ (not computed from the data), the aggregate $\sum_j\alpha_j\,T^{-1}\circ v_j$ computed in the frame $T$ is unchanged when $T\mapsto (QR, Qt + a)$ and $v_j\mapsto Qv_j + a$; and $T'\circ\mathrm{agg}' = G\circ(T\circ\mathrm{agg})$. Lean: `frame_aggregation_equivariance`.
   (b) (AF2 SI §1.8.2, Algorithm 22; the invariance argument in the SI is Eqs. (3)–(6).) Assume $n > 0$. Replace every frame by $(QR_j, Qt_j + a)$, keeping $q, k, b, \tilde q, \tilde k, \tilde v$ fixed, and let $\alpha,\gamma$ be arbitrary reals. Then (i) every logit $\ell_{ij}$ is unchanged, hence every softmax weight $a_{ij}$ is unchanged; (ii) $a_{ij} > 0$ and $\sum_j a_{ij} = 1$; (iii) $o_i^p\mapsto Qo_i^p + a$; (iv) $\tilde o_i^p$ is unchanged. Lean: `ipa_softmax_equivariance`, with the definitions `ipaLogit`, `ipaAttn`, `ipaGlobalOut` and `softmax`.
5. (Elementary; ANOVA / two-way interaction.) (a) An additive $f(i) + g(j)$ satisfies the Monge four-point identity: `additive_monge_identity`. (b) For any $f, g$ the four residuals $r = M - (f + g)$ on the block satisfy $r_{11}^2 + r_{22}^2 + r_{12}^2 + r_{21}^2 \ge \Delta^2/4$: `pair_monge_1d_obstruction`. (c) $\max(|r_{11}|, |r_{22}|, |r_{12}|, |r_{21}|) \ge |\Delta|/4$: `pair_monge_linf_floor`. (d) Both bounds are attained: for every $2\times 2$ matrix $M$ there are $f, g$ with all four residuals of absolute value exactly $|\Delta|/4$, so the $\ell_\infty$ residual is $|\Delta|/4$ and the squared residual is $\Delta^2/4$: `pair_monge_floor_attained`. (A bound on a $2\times2$ block is a bound for the whole matrix, since the whole-matrix error is at least the block error; sharpness is stated only for $2\times2$ matrices.)

## Proofs

1. Matrix–vector associativity; $R^\top R = RR^\top = I$ (for the square matrix $R$, $R^\top R = I$ implies $RR^\top = I$); $\|Rv\|^2 = v^\top R^\top R v$.
2. $(QR)^\top\bigl((Qx + a) - (Qt + a)\bigr) = R^\top Q^\top Q(x - t) = R^\top(x - t)$. Thus both local coordinates are unchanged, hence so is every term of the sum.
3. $\det(Q)^2 = \det(Q^\top Q) = 1$; multiplicativity of the determinant.
4. (a) The same cancellation as in 2. (b) (i) $T_i'\circ\tilde q = Q(T_i\circ\tilde q) + a$, so $T_i'\circ\tilde q_i^p - T_j'\circ\tilde k_j^p = Q\bigl(T_i\circ\tilde q_i^p - T_j\circ\tilde k_j^p\bigr)$ and Result 1 gives equal squared norms. The scalar terms do not involve frames. Equal logits give equal softmax. (ii) $e^{\ell} > 0$, and the weights are the exponentials divided by their sum. (iii) $\sum_j a_{ij}(Q w_j + a) = Q\sum_j a_{ij}w_j + (\sum_j a_{ij})a = Q o_i^p + a$ with $w_j = T_j\circ\tilde v_j^p$, using (ii). (iv) By (iii) and the cancellation of Result 2.
5. Write $r_{ab} = M_{ab} - f_a - g_b$. Then $\Delta = r_{11} + r_{22} - r_{12} - r_{21}$ because $f, g$ cancel. (b) $\Delta^2 = (1,1,-1,-1)\cdot r \le 4\|r\|^2$ (Cauchy–Schwarz; in Lean as a sum of squares). (c) $|\Delta| \le \sum|r| \le 4\max|r|$. (d) Take $r = \frac{\Delta}{4}(1,-1,-1,1)$ in the order $(r_{00}, r_{01}, r_{10}, r_{11})$; then $M - r$ has zero cross-difference, hence is additive: $f = (0, A_{10} - A_{00})$, $g = (A_{00}, A_{01})$ with $A = M - r$.

## Novelty and prior work

**Known.** Results 1–3 and 5 are elementary. Result 2 is the invariance statement made in AlphaFold 2's Supplementary Information (§1.9.2). Result 4(b) formalizes the invariance argument in the same document (§1.8.2, Eqs. (3)–(6)). The content added here is a machine-checked proof of these statements, with softmax weights computed from the invariant logits (an earlier version used fixed weights and discarded the normalisation hypothesis; that statement is now Result 4(a), an elementary lemma, not IPA). No claim of new mathematics is made; no literature search for novelty was run.

## Verification

- Lean: `formal/Formal/Geometry/SE3Frames.lean`, see FORMALIZATION.md.
- Python (`solved/se3_frames.py`, `tests/test_rigid_frames.py`): exact rational checks that composition, inversion, local coordinates and the squared clamped FAPE terms $\min(c^2, \|\cdot\|^2 + \varepsilon)$ are unchanged under independent random rational rotations and translations (edge cases: clamp $0$, $\varepsilon = 0$); exact equality of the IPA logits (rational) before and after a motion, with a negative control showing a non-invariant logit changes; mpmath (60 digits, labelled non-certificate) checks that softmax weights sum to 1, the global output equals $Qo + a$ and the local output is unchanged; brute-force search over a grid of $(f, g)$ confirming the $\ell_\infty$ floor $|\Delta|/4$ and the squared floor $\Delta^2/4$ are attained and not beaten on $2\times 2$ matrices; random fits on a $4\times4$ matrix; the determinant sign flip. Invalid inputs.

## Scope and limitations

- IPA: one head, one layer, exact real arithmetic. Learned linear maps, multiple heads, the output projection and numerical issues (softmax overflow) are not modelled. No statement is made about the full Structure Module or about prediction accuracy.
- The equivariance is with respect to proper or improper orthogonal $Q$ acting on given frames; it says nothing about how frames are constructed from atoms.
- The ground truth is untouched in Result 4; Result 2 allows independent motions of prediction and truth.
- The sharpness in Result 5 is proved for $2\times 2$ matrices. For larger matrices the block bound is a lower bound only.
- No application claim (protein modelling performance) is made.

## References

- J. Jumper et al., "Highly accurate protein structure prediction with AlphaFold", *Nature* 596 (2021) 583–589, doi:10.1038/s41586-021-03819-2; Supplementary Information §1.8.2 (Algorithm 22), §1.9.2 (Algorithm 28).
