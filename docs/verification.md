# Proof scope and reproducibility

## Status vocabulary

| Status | Meaning |
|---|---|
| `open` | A precise question without a claimed proof. |
| `proof-draft` | A written proposed argument, awaiting independent mathematical review. |
| `finite-verification` | Exhaustive or exact evidence for a specified finite set or range. |
| `reviewed-proof` | A written proof with a linked independent review record. |
| `withdrawn` | A claim retained for traceability but no longer asserted. |

The README displays ✅ for a completely formalized main claim, 🟡 for checked supporting lemmas, and ⬜ when there is no Lean formalization. Its table is generated from `catalogue.json`; `python -m scripts.check_catalogue --write-index` refreshes it, and CI rejects stale labels. Complete ticks link to the statement correspondence.

Formalization is a separate field: `none`, `supporting-lemmas`, or `complete`. Complete formalization requires an explicit statement correspondence. Independent-review records are pending. The [squaring-instability entry](../results/square-instability/PROOF.md), the [main additive subtraction-gap theorem](../results/subtraction-gap/PROOF.md), its [computable-threshold extension](../results/effective-control-cutoffs/PROOF.md), and the [marked-root obstruction](../results/root-retention-obstruction/PROOF.md) have complete formalizations of their stated main claims. Their written presentations and publication priority still await independent review.

## Python checks

Use a fresh Python 3.12+ virtual environment and `python -m pip install -e .`. SymPy is pinned to 1.14.0. No customized package fork or external dataset is required. Arithmetic remains exact; Fraction, integer division and integer roots replace floating-point equality tests.

```sh
python -m scripts.check_catalogue
python -m scripts.verify all
python -m scripts.verify guarded-product-paths
python -m scripts.check_certificates
```

For the pinned formatting and static checks, install `python -m pip install -e ".[dev]"`, then run `ruff check .` and `ruff format --check .`.

The full suite includes exhaustive small assignments, independent operation replay, randomized tests with fixed seeds, empty and inconsistent domains, repeated operands, destructive overwrites, exact-division guards, magnitude boundaries and failed-domain cases. The certificate command independently reproduces every stored mathematical record under [checks/expected](../checks/expected/chains.json), including the complete level-12 census. Timing values are excluded from mathematical certificates. Local-link and catalogue validation catch missing evidence paths, inconsistent statuses and dependency cycles. External URLs are not fetched during CI.

Some algorithms are exhaustive and intentionally exponential in their stated parameters. A finite search has the coverage described by its generator and tests. Unsupported instances and resource limits must not be reported as mathematical impossibility.

## Lean checks

Install the [official Lean toolchain](https://lean-lang.org/lean4/doc/quickstart.html) identified in [lean-toolchain](../lean-toolchain), or use that release's `lean` and `lake` binaries on PATH. Run:

```sh
python -m scripts.check_formalization
```

This builds the complete import closure and prints the axiom dependencies of every theorem declaration registered in [formalization.json](formalization.json). It rejects missing theorem reports, unfinished proofs and project-specific axioms. Only Lean's standard `propext`, `Classical.choice` and `Quot.sound` are permitted. These are not a claim of axiom-free mathematics. The command also kernel-checks the [Python/Lean profile comparison](../checks/verify_profile_formalization.py) on 779 profiles, 1,558 endpoints and 3,073 box decisions. This finite comparison is separate from the universal arithmetic oracle proof. A second checker compares compiled execution of the proved Lean basis function against Python on 1,551 cases; its finite outputs are execution evidence, not kernel-evaluated equality proofs. UniversalCutoff component checks add 10,640 kernel-checked clipping/cost assertions, six small finite aggregates and six guard cases. They never evaluate the universal threshold itself.

| Module | What the formal statements cover |
|---|---|
| [SquareInstability](../lean/SquareInstability.lean) | Complete chain-search argument, exact eight-write minima for 267 and its square, and the iterated-square construction. See its [statement correspondence](../results/square-instability/FORMALIZATION.md). |
| [BoundedControls](../lean/BoundedControls.lean) | Bounded control fields, Dickson comparison and the eventual Mersenne lower bound for increasing AM chains. |
| [AMNormalization](../lean/AMNormalization.lean) | Arbitrary AM programs normalize to increasing chains without increasing cost; the lower bound transfers. |
| [AdditiveSeparation](../lean/AdditiveSeparation.lean) | Integer signed constructions, minimum-cost existence and uniqueness, and the full main additive-gap conclusion. |
| [MarkedEncoding](../lean/MarkedEncoding.lean) | Every increasing AM chain has legal marked code preserving its endpoint and exact write count, with bounded size and operand addresses. |
| [NonsquareBound](../lean/NonsquareBound.lean) | Integer Fibonacci envelopes from the initial seed or an arbitrary prefix, canonical step counting, the bound p≤4s+4 and a two-nonsquare cubic barrier. |
| [ControlInflation](../lean/ControlInflation.lean) | Comparable control programs, exact cost differences, and domination by the corresponding iterated square. |
| [EffectiveCutoffs](../lean/EffectiveCutoffs.lean) | Integer ratio witnesses and leading-profile upper/lower decisions. |
| [DiagonalProfiles](../lean/DiagonalProfiles.lean) | Whole-program coefficient profiles, saved-history invariants, exact cost correspondence and the complete diagonal criterion. |
| [IdealOracle](../lean/IdealOracle.lean) | Box cofinality, Boolean ideal-intersection decisions and computed witnesses. |
| [FiniteLists](../lean/FiniteLists.lean) | Shared list membership and duplicate-removal facts. |
| [FiniteBasis](../lean/FiniteBasis.lean) | A total recursive reference search, strict box-rank descent, exact coverage and minimal-generator pruning. |
| [ArithmeticBasis](../lean/ArithmeticBasis.lean) | Complete basis membership, exact-solution inclusion and safe per-domain cutoffs using the concrete arithmetic oracle. |
| [RootSectorLemmas](../lean/RootSectorLemmas.lean) | Elementary square gaps, power-of-two factors, a complete three-operation/four-operation exchange identity, and paired-cofactor/boundary-square identities and universal first-big-prefix growth inequalities and two explicit GSGG source/root programs supporting the partial root-closure result. |
| [RootRetention](../lean/RootRetention.lean) | Complete marked-search argument, exact costs 6/7/7 for 2000, its square, and the joint requirement {10,2000}; a shortest defect-two source refutes uniform marked-root reconstruction. |
| [PowerChainLift](../lean/PowerChainLift.lean) | A valid AM chain from any increasing addition-only chain, with the initial 2 write charged and the endpoint/root identity proved. The low-step classification and exponent extraction remain outside this formalization. |
| [UniversalCutoff](../lean/UniversalCutoff.lean) | Finite clipping/control coverage and a computable universal threshold for arbitrary AM programs and the additive subtraction gap. |
| [DirectedRecovery](../lean/DirectedRecovery.lean) | Agreement along functional paths and uniqueness under signed-cycle and seed coverage, given certified transport hypotheses. |
| [ChainCoverage](../lean/ChainCoverage.lean) | Nonsquare-predecessor marking and reconstruction of gaps between marks in increasing AM chains. |
| [Compression](../lean/Compression.lean) | Common-power compression of ordinary intervals with local multiplication and square runs. |
| [MarkedComparison](../lean/MarkedComparison.lean) | Squared domination after one additional square, including saved-history reads. |
| [FiniteControls](../lean/FiniteControls.lean) | Finite-dimensional thinning and a no-descending-sequence implication. |
| [PositiveExpressions](../lean/PositiveExpressions.lean) | Monotonicity for positive expressions under supplied order assumptions. |
| [TwoSmallBlocks](../lean/TwoSmallBlocks.lean) | Proper-sum and inner-run lag inequalities. |
| [SignedEnvelope](../lean/SignedEnvelope.lean) | A nonmaximal-operation estimate and a record-growth bound. |
| [ProductIntervals](../lean/ProductIntervals.lean) | Narrow-interval transport, unique neighbors and antitone fixed-point uniqueness. |
| [SubtractionGap](../lean/SubtractionGap.lean) | Strict power inequalities, upward-region exclusion, a finite-family obstruction, and the concrete Mersenne-program antichain theorem. |

The main additive-gap dependency chain is now formalized through the asymptotic conclusion. Ordinal-type conclusions, the other separation families and concrete polynomial recovery retain the scopes stated in their entries. The nonsquare count bound and comparable-program cost domination now have universal integer proofs. Read each entry's `formalization.scope` before interpreting its formal evidence. The earlier SubtractionGap module contains intermediate lemmas; the final unbounded theorem is in AdditiveSeparation and is mapped to the mathematical statement in its [correspondence document](../results/subtraction-gap/FORMALIZATION.md).

## Mathlib project

[`formal/`](../formal/Formal.lean) is a separate Lake project on Lean 4.34.1 and Mathlib v4.34.1. It depends, at a pinned commit, on H. Dong's [ai4math-results](https://github.com/Horace-Maxwell/ai4math-results/tree/6334a95f2e0c2396f492f3476c1d4ce80e4106ab/lean) (Apache-2.0), whose spectral bridge identifies the energy of an integral circulant graph with sums of Ramanujan sums.

```sh
cd formal
lake exe cache get   # Mathlib build cache
lake build           # certificates, theorems, regression tests and the axiom audit
```

The project holds reflective certificate checkers with soundness proofs; certificates are checked by kernel reduction (`decide +kernel`), never `native_decide`. [`formal/FormalTests/Axioms.lean`](../formal/FormalTests/Axioms.lean) fails the build unless every theorem in [formalization-mathlib.json](formalization-mathlib.json) depends exactly on `propext`, `Classical.choice` and `Quot.sound`. `python -m scripts.check_catalogue` checks that the audit covers exactly the registered theorems, that each is declared in its file, and that the files contain no `sorry`, `admit` or `native_decide`. The certificate files are generated by `python -m scripts.lean_icg_families`; `--check` confirms they are current. CI builds the project with the Lean release pinned by its published SHA-256.

| Module | What the formal statements cover |
|---|---|
| [Cert/Pack](../formal/Formal/Cert/Pack.lean) | Fields packed in one natural number: decoding, fieldwise and, positive parts and block sums, all evaluated by the kernel with GMP. |
| [Cert/PackedBB](../formal/Formal/Cert/PackedBB.lean) | Branch and bound over subsets with interval bounds on packed tables, and its soundness under one size condition. |
| [Cert/BranchBound](../formal/Formal/Cert/BranchBound.lean) | The same search on polynomial lists, used for single primes and as a reference. |
| [ICG/EvenGraph](../formal/Formal/ICG/EvenGraph.lean), [ICG/EvenAt](../formal/Formal/ICG/EvenAt.lean) | From a successful certificate to the energy of every `ICG(2^a p^b, S)`. |
| [ICG/EvenFamilies](../formal/Formal/ICG/EvenFamilies.lean) | Generated certificates and maximal-energy theorems for nineteen families and `n = 24`; see the [statement correspondence](../results/icg-energy-even-orders/FORMALIZATION.md). |
| [ICG/MultiFamilies](../formal/Formal/ICG/MultiFamilies.lean), [ICG/TwoPb/Max](../formal/Formal/ICG/TwoPb/Max.lean) | Maximal-energy theorems for twenty two-symbolic-prime regions and all orders `2 p^b`; see the correspondences for [two symbolic primes](../results/icg-energy-two-symbolic-primes/FORMALIZATION.md) and [`2p^b`](../results/icg-energy-2pb/FORMALIZATION.md). |
| [Stats/Divergence](../formal/Formal/Stats/Divergence.lean), [Stats/Certification](../formal/Formal/Stats/Certification.lean) | Le Cam, Gibbs, log-sum, data processing, KL tensorization, Pinsker, Bretagnolle–Huber, and exact certification sample lower bounds; see [certification-samples](../results/certification-samples/FORMALIZATION.md). |
| [Stats/RankingEnvelopes](../formal/Formal/Stats/RankingEnvelopes.lean) | Sharp ROC-AUC, two-sided PR-AUC, Enrichment Factor, and population BEDROC($\alpha$) envelopes under total variation overlap; see [separability-ceiling](../results/separability-ceiling/FORMALIZATION.md). |
| [Stats/ThresholdScreening](../formal/Formal/Stats/ThresholdScreening.lean) | Adaptive sequential KL decomposition, Kaufmann–Cappé–Garivier transportation lemma, FWER lower bound, and matching sub-Gaussian allocation; see [cohort-classification-cost](../results/cohort-classification-cost/FORMALIZATION.md). |
| [Stats/PortfolioBounds](../formal/Formal/Stats/PortfolioBounds.lean) | Submodular greedy and online certificates, Dawson–Sankoff, Chung–Erdős, Hunter–Worsley, and sharp exchangeable moment envelopes; see [correlated-portfolio-bounds](../results/correlated-portfolio-bounds/FORMALIZATION.md). |
| [Stats/GoodhartBounds](../formal/Formal/Stats/GoodhartBounds.lean) | Gibbs–Donsker–Varadhan duality, fluctuation–dissipation, Sanov/sub-Gaussian/$\chi^2$/Kish-ESS/Rényi Goodhart rescue, Catastrophic Goodhart KL impossibility, non-Gaussian phase transitions, echo-chamber consensus floor, and CVaR duality; see [variational-goodhart-bounds](../results/variational-goodhart-bounds/FORMALIZATION.md). |
| [Stats/ExperimentalDesign](../formal/Formal/Stats/ExperimentalDesign.lean) | Exact Sherman–Morrison rank-1 update, Schur-complement Matrix Determinant Lemma, Gaussian MI submodularity, 2-candidate and equicorrelated $k$-batch correlation collapse, finite-space Kiefer–Wolfowitz D/G-optimality Equivalence Theorem, A-opt/D-opt/trace chain, and Nemhauser–Wolsey–Fisher greedy submodular optimality; see [active-design-optimality](../results/active-design-optimality/FORMALIZATION.md). |
| [Stats/DistributionShift](../formal/Formal/Stats/DistributionShift.lean) | Sharp oscillation TV risk-shift bounds with attainment, covariate-shift importance-weight variance decomposition, constant-1 Ben-David and concept-drift floors, Kantorovich–Rubinstein couplings, multi-target Pythagorean Bayes-conflict floors, arbitrary-support active target-domain anchoring $\chi^2$ collapse, and sharp $1/(4M)$ clipped-IW bias-variance bounds; see [distribution-shift-barriers](../results/distribution-shift-barriers/FORMALIZATION.md). |
| [Geometry/SphericalSeparation](../formal/Formal/Geometry/SphericalSeparation.lean) | Inner-product Huygens–Steiner, barycenter–dispersion and two-sided clearance obstructions, Jung-type simplex bounds, MEB uniqueness, and weighted bipartite reconciliation duality; see [spherical-epitope-separation](../results/spherical-epitope-separation/FORMALIZATION.md). |
| [Geometry/ParetoRMSD](../formal/Formal/Geometry/ParetoRMSD.lean) | Exact bi-objective linear-scalarization gap identity and $t=1/2$ phase transition, weighted and augmented Chebychev Pareto completeness with quantitative $\varepsilon \le \gamma/m$ threshold, exact 2D hypervolume improvement and insertion formulas, inner-product centroid optimality and isometric-subgroup superposition RMSD triangle inequality, and the deterministic sharp $\sqrt{2}$ dRMSD ceiling with finite-$N$ $\sqrt{2N/(N-1)}$ scaling, even-$N$ attainment, and 3D regular-tetrahedron $SO(3)$ chiral blindness; see [pareto-procrustes-geometry](../results/pareto-procrustes-geometry/FORMALIZATION.md). |
| [Biophysics/HopfieldBarrier](../formal/Formal/Biophysics/HopfieldBarrier.lean) | Multi-species equilibrium Hopfield barriers, single-point and finite-fold Hill rigidity, superselectivity conservation, and therapeutic-window valency lower bounds; see [equilibrium-hopfield-barrier](../results/equilibrium-hopfield-barrier/FORMALIZATION.md). |
| [Biophysics/NonequilibriumResponse](../formal/Formal/Biophysics/NonequilibriumResponse.lean) | Exact finite-perturbation nonlinear odds-ratio and two-tanh occupancy-shift ceilings, strict sub-linear dominance over integrated OGH, simultaneous attainment, multi-edge composition, minimum cycle affinity, and first-principles continuous-time Markov $N$-ring proofs; see [nonequilibrium-nonlinear-response](../results/nonequilibrium-nonlinear-response/FORMALIZATION.md). |
| [Biophysics/KineticProofreading](../formal/Formal/Biophysics/KineticProofreading.lean) | Reversible 1-stage Hopfield–Ninio steady state, speed monotonicity, exact finite-dissipation error floor and inverse minimum affinity, $M$-checkpoint yield–error Pareto frontier with equal-allocation optimality, and the universal stage-independent conservation law $\eta \ge Y^{\gamma - 1}$ with $M \to \infty$ attainment; see [kinetic-proofreading-barriers](../results/kinetic-proofreading-barriers/FORMALIZATION.md). |
| [Biophysics/WymanLinkage](../formal/Formal/Biophysics/WymanLinkage.lean) | Wyman proton-linkage derivative and uptake monotonicity, universal coupled $k$-site pH-switch ceiling, exact finite-$\Delta\mathrm{p}K_a$ switch ceiling with geometric-midpoint rigidity, single-site and $k$-site switch-vs-affinity Pareto conservation laws, and Henderson–Hasselbalch solubility–permeability complementarity; see [wyman-ph-switch-barriers](../results/wyman-ph-switch-barriers/FORMALIZATION.md). |
| [Biophysics/Preorganization](../formal/Formal/Biophysics/Preorganization.lean) | Boltzmann conformational reorganization strain–entropy identity, exact subspace rigidification shift $\beta^{-1}\ln(p_A/q_A)$ and over-rigidification penalty, global 3-state Conformational-Selection kinetic-reversal tricotomy, unique 4-state CS/IF flux crossover concentration, and quadratic interaction-variance ceiling; see [preorganization-binding-barriers](../results/preorganization-binding-barriers/FORMALIZATION.md). |
| [Biophysics/Allostery](../formal/Formal/Biophysics/Allostery.lean) | Exact $n$-site MWC Hill-slope variance decomposition, universal ceiling $1+(n-1)((1-\sqrt{c})/(1+\sqrt{c}))^2$, and unique rigidity; 2-site KNF vs. MWC negative-cooperativity separation; 4-state EAM $\tanh(|\ln\gamma|/4)$ coupling ceiling; $m$-link serial allosteric cascade attenuation; and uniform coupling-budget optimality; see [allosteric-coupling-barriers](../results/allosteric-coupling-barriers/FORMALIZATION.md). |
| [Physics/DiscreteTUR](../formal/Formal/Physics/DiscreteTUR.lean) | Universal 2-state discrete-time counterexample to the continuous-time TUR, Vincze–Le Cam triangular-discrimination TUR and optimal hyperbolic-tangent current, universal discrete linear second-moment TUR, tightest fluctuation-theorem TUR, Hasegawa–Van Vu exponential TUR, and multi-current orthogonal precision saturation with dissipation-independent $1/(k-1)$ simultaneous-SNR impossibility; see [discrete-tur-barriers](../results/discrete-tur-barriers/FORMALIZATION.md). |
| [Biophysics/Epistasis](../formal/Formal/Biophysics/Epistasis.lean) | Walsh–Hadamard orthonormality, inversion, Parseval additive-model $L^2$ floor, exact wild-type single-mutant extrapolation penalty with $k^2-k+2$ parity blowup, Dirichlet edge energy epistatic sandwich, spectral-Dirichlet sign-epistasis impossibility certificates, and quantitative Hamming multi-peak sign-epistasis rigidity; see [epistasis-fourier-barriers](../results/epistasis-fourier-barriers/FORMALIZATION.md). |
| [Biophysics/DrugResist](../formal/Formal/Biophysics/DrugResist.lean) | Global Bliss vs. Loewe Hill phase diagram and exact ray crossover curve ($ab=2$ hyperbola at $h=2$), multi-drug orthogonal barrier vs. $k$-independent cross-resistance collapse, Eigen quasispecies error threshold, broad-spectrum Log-Sum-Exp minimax/KL duality, and exact Hill therapeutic-window selectivity ratio law; see [drug-resistance-barriers](../results/drug-resistance-barriers/FORMALIZATION.md). |
| [Biophysics/AvidityHook](../formal/Formal/Biophysics/AvidityHook.lean) | Exact finite-concentration three-body hook-effect peak $L^* = \sqrt{K_1 K_2}$, global log-symmetry, universal ternary ceiling and symmetric $A=B$ yield, exact $\cosh$ prozone window and cooperativity threshold, 4-state bivalent chelate avidity phase transition ($C_{\mathrm{eff}} = 2 K_d$) and self-hook ceiling $C_{\mathrm{eff}}/(C_{\mathrm{eff}}+4K_d)$, off-target-governed bivalent selectivity amplification and $S_{\mathrm{mono}}^{3/2}$ midpoint, and $m$-valent chelate recruitment threshold; see [avidity-hook-barriers](../results/avidity-hook-barriers/FORMALIZATION.md). |
| [Biophysics/KineticsResidence](../formal/Formal/Biophysics/KineticsResidence.lean) | Exact Morrison tight-binding root, $\mathrm{IC}_{50} = K_i + E_T/2$, and potency-resolution collapse wall; exact pulse-plus-washout Area-Under-Occupancy conservation law $\theta_{\mathrm{eq}} T < \mathrm{AUO} < (L/K_d)T$ with opposite onset-vs-AUO monotonicity in $k_{\mathrm{off}}$; acute pathogen treatment timing impossibility horizon; periodic-dosing therapeutic-window interval ceiling $\tau \le \ln(\mathrm{TI})/k_e$ and logarithmic-mean sandwich; and exact concave Langmuir occupancy Jensen-gap dominance of constant-rate infusion over pulsatile dosing; see [kinetics-residence-barriers](../results/kinetics-residence-barriers/FORMALIZATION.md). |
| [Stats/ConformalShift](../formal/Formal/Stats/ConformalShift.lean) | Finite-sample weighted and exchangeable conformal coverage sandwich, exact $p_k > \alpha$ trivial-set characterization, sharp Kish-$n_{\mathrm{eff}}$ triviality-mass lower bound and $1/\alpha^2$ sufficiency threshold, TV/Pinsker/Bretagnolle–Huber weight-misspecification floors, and Kish–$\chi^2$ identity; see [conformal-shift-barriers](../results/conformal-shift-barriers/FORMALIZATION.md). |
| [Stats/Consensus](../formal/Formal/Stats/Consensus.lean) | Brier strict propriety and Krogh–Vedelsby ambiguity decomposition, log-pool Chernoff ambiguity and forward-KL centroid optimality, exact linear-vs.-log-pool gap and Jeffreys disagreement symmetry, JSD centroid and weight-entropy ceiling, and Bayes prior-shift log-odds recalibration; see [consensus-scoring-barriers](../results/consensus-scoring-barriers/FORMALIZATION.md). |
| [Stats/Reliability](../formal/Formal/Stats/Reliability.lean) | Shrout–Fleiss $\mathrm{ICC}(1,k)$ Spearman–Brown inversion and diminishing returns, exact assay-noise $R^2$ attenuation ceiling and MSE floor, first-principles optional stopping and Ville's maximal inequality, GRO $e$-value optimality and logarithmic mixture regret, and 2-step peeking $p$-value inflation; see [reliability-attenuation-barriers](../results/reliability-attenuation-barriers/FORMALIZATION.md). |
| [Physics/JarzynskiBounds](../formal/Formal/Physics/JarzynskiBounds.lean) | Zwanzig FEP, forward/reverse KL dissipated work, Crooks fluctuation ratio, BAR Fermi root uniqueness and minimax variance optimality, bidirectional BAR dominance over unidirectional $\chi^2$ FEP, exact leave-one-out monotone decay of finite-$N$ Jarzynski bias, and Thermodynamic Integration with $1/M^2$ alchemical staging collapse; see [jarzynski-fep-barriers](../results/jarzynski-fep-barriers/FORMALIZATION.md). |
| [Physics/FeynmanKacSMC](../formal/Formal/Physics/FeynmanKacSMC.lean) | Discrete-time Feynman–Kac telescoping normalizer, Kish empirical ESS bounds and rigidity, unresampled SIS exponential ESS collapse, non-asymptotic Chatterjee–Diaconis KL + varentropy $L^1$ sample-size barrier, sharp $D_2 \le V\Delta^2$ SMC annealing bridge collapse and Cauchy–Schwarz optimal schedule, multinomial resampling variance, Rao–Blackwell Law of Total Variance, and exact $N$-sample IS relative variance $\chi^2 / N$; see [feynman-kac-smc-barriers](../results/feynman-kac-smc-barriers/FORMALIZATION.md). |
| [Physics/ThermoComp](../formal/Formal/Physics/ThermoComp.lean) | Exact finite-sample Krug–Hunter–Grieger van 't Hoff harmonic-mean slope, OLS correlation $\bar{x}^2/(\bar{x}^2+s_x^2)$, and Popoviciu narrow-window spurious-EEC floor; constant-$\Delta C_p$ Gibbs–Helmholtz cold/hot denaturation stability peak and exact two-sided quadratic envelopes; Gibbs–Bogoliubov–Peierls free-energy identities and non-negative KL reorganization penalty; symmetrized Jeffreys work-dissipation identity; and isoequilibrium detuning law; see [thermo-compensation-barriers](../results/thermo-compensation-barriers/FORMALIZATION.md). |

## Audit priorities

For fixed-defect counting, check that every future read inside a long square run is preserved by a marker. For ordinal lower bounds, check the finite coloring by actual shortening: the constructed witnesses need not be shortest. For bounded ordinal slices, check that normalized corrections are locally finite away from zero and that a proper initial segment bounds at least one reset parameter. For the additive gap, check normalization, bounded nonsquare count and finite-control coverage before applying Dickson's lemma.

For arithmetic domains, check every executed prefix. Algebraic cancellation does not erase exact divisibility or an intermediate magnitude limit. For register statements, distinguish one-shot execution from recomputation and specify initial occupancy, destructive overwrites, target visits and exit pins.

## Provenance

The mathematical material was reorganized into a standalone collection on 26 November 2026. [import-record.json](import-record.json) stores digests of original verification sources before namespace and dependency extraction. Each manuscript's catalogue entry records its source digest. These identify the import inputs; they are not hashes of the edited public files or proof certificates. Git records the public versions. Expected mathematical outputs are regenerated by the commands above.

Source URLs carry their catalogue-record date, not a claim that every later paper has been surveyed. The initial literature review examined primary sources on 25–26 November 2026. Research drafts should retain their status until review resolves correctness and scope.
