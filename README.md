# Solved

A growing collection of mathematical problems, constructions, proof drafts and reproducible checks. Entries are organized by subject and can extend to any area of mathematics.

The entries fall into three groups. The arithmetic-complexity entries study addition-multiplication (AM) programs, the minimum number of +,× instructions computing an integer from 1, together with straight-line programs and related arithmetic constraint problems; their Lean lemmas live in the core project `lean/`. The integral-circulant-graph entries determine maximal-energy divisor sets for families of orders, formalized in the Mathlib project `formal/`. The remaining entries collect finite-dimensional inequalities, identities and extremal statements from statistics, optimization, information theory, numerical analysis and mathematical physics, each stated with explicit hypotheses and checked in `formal/`. Most of these are known results re-proved in Lean; each manuscript says which of its claims are new, and a novelty label records a dated literature search that may be incomplete.

[Browse the catalogue](CONTENTS.md) · [Verification guide](docs/verification.md) · [Open questions](docs/open-questions.md) · [Contributing](CONTRIBUTING.md)

## Work awaiting Lean verification

These entries rest on exact computer certificates in Python, not on Lean proofs.

- [Roldán's conjecture for ICG(p²q³)](results/icg-energy-p2q3/PROOF.md): an exact certificate
  for a known result (Jiang–Yang for q ≥ 5; Dong, with a Lean formalization; Park and Schreib in
  unreviewed repository manuscripts).
- [Integral circulant graphs at the primes 2 and 3](results/icg-energy-exceptional-orders/PROOF.md):
  certificates for 49 order families. The 19 families 2^a p^b and the two-symbolic-prime orders
  are Lean-verified in their own entries; the 19 families 3^a p^b reproduce known theorems; the
  3·5·7·p family is Python-only. For the other 30 families no earlier treatment was found, except
  that W. Garcia's Zenodo preprint (2 December 2026) independently proves the 3pq maximiser; the
  search may be incomplete.
- [Matroid polynomial checks on q-uniform matroids](results/q-uniform-matroid-checks/PROOF.md):
  an exact computation on 9,371 matroids that finds no counterexample to four open conjectures in
  that range. This is finite evidence, not a proof.

## Results

<!-- BEGIN GENERATED LEAN STATUS -->

**Catalogue:** 168 entries (162 proof drafts, 6 finite verification records). Lean: 133 complete, 14 supporting lemmas only, 21 not formalized. Novelty: 1 new, 49 mixed, 118 known results. Independently reviewed: 0 of 168.

✅ Complete formalization of the entry's stated main claim · 🟡 Checked supporting lemmas · ⬜ No Lean formalization.

| Result | Lean verification |
|---|---|
| [An unbounded additive advantage for subtraction](results/subtraction-gap/PROOF.md) | [✅ Complete](results/subtraction-gap/FORMALIZATION.md) |
| [A counterexample to universal AM squaring stability](results/square-instability/PROOF.md) | [✅ Complete](results/square-instability/FORMALIZATION.md) |
| [Effective cutoffs for square-run arithmetic controls](results/effective-control-cutoffs/PROOF.md) | [✅ Complete](results/effective-control-cutoffs/FORMALIZATION.md) |
| [An obstruction to simultaneous square-root retention](results/root-retention-obstruction/PROOF.md) | [✅ Complete](results/root-retention-obstruction/FORMALIZATION.md) |
| [Maximal-energy integral circulant graphs of order 2^a p^b](results/icg-energy-even-orders/PROOF.md) | [✅ Complete](results/icg-energy-even-orders/FORMALIZATION.md) |
| [Maximal-energy integral circulant graphs with two symbolic primes](results/icg-energy-two-symbolic-primes/PROOF.md) | [✅ Complete](results/icg-energy-two-symbolic-primes/FORMALIZATION.md) |
| [The maximal energy of integral circulant graphs of order 2p^b](results/icg-energy-2pb/PROOF.md) | [✅ Complete](results/icg-energy-2pb/FORMALIZATION.md) |
| [Zero-violation sample sizes, two-point detection lower bounds, and the bounding-versus-detecting gap](results/certification-samples/PROOF.md) | [✅ Complete](results/certification-samples/FORMALIZATION.md) |
| [Measurement cost of adaptive threshold screening: transportation lower bounds and a product-separable cohort bound](results/cohort-classification-cost/PROOF.md) | [✅ Complete](results/cohort-classification-cost/FORMALIZATION.md) |
| [Correlated portfolio hit-probability bounds: submodular certificates, pairwise union bounds and an exchangeable moment envelope](results/correlated-portfolio-bounds/PROOF.md) | [✅ Complete](results/correlated-portfolio-bounds/FORMALIZATION.md) |
| [Dispersion obstructions to spherical separation, a simplex pairwise-span bound, minimum enclosing ball uniqueness, and bipartite cover weak duality](results/spherical-epitope-separation/PROOF.md) | [✅ Complete](results/spherical-epitope-separation/FORMALIZATION.md) |
| [Equilibrium binding responses: pointwise occupancy bound (Owen-Horowitz), finite-fold odds-ratio and tanh ceilings](results/equilibrium-hopfield-barrier/PROOF.md) | [✅ Complete](results/equilibrium-hopfield-barrier/FORMALIZATION.md) |
| [Finite-perturbation response bounds for rank-1 tree-partitioned steady states, with a Markov-ring instance](results/nonequilibrium-nonlinear-response/PROOF.md) | [✅ Complete](results/nonequilibrium-nonlinear-response/FORMALIZATION.md) |
| [Finite-space KL, chi-squared and Gibbs bounds for proxy over-optimization (Goodhart)](results/variational-goodhart-bounds/PROOF.md) | [✅ Complete](results/variational-goodhart-bounds/FORMALIZATION.md) |
| [Error floor of the reversible one-stage Hopfield-Ninio scheme and yield-error inequalities for irreversible proofreading cascades](results/kinetic-proofreading-barriers/PROOF.md) | [✅ Complete](results/kinetic-proofreading-barriers/FORMALIZATION.md) |
| [Free-energy perturbation, Bennett acceptance ratio, estimator bias, alchemical staging, and a finite-state Jarzynski equality](results/jarzynski-fep-barriers/PROOF.md) | [✅ Complete](results/jarzynski-fep-barriers/FORMALIZATION.md) |
| [Rank-one precision updates, submodularity of Gaussian information gain, Kiefer-Wolfowitz equivalence, and greedy selection](results/active-design-optimality/PROOF.md) | [✅ Complete](results/active-design-optimality/FORMALIZATION.md) |
| [Finite-space distribution-shift bounds: TV, importance weights, anchoring, and a Ben-David d_HΔH bound](results/distribution-shift-barriers/PROOF.md) | [✅ Complete](results/distribution-shift-barriers/FORMALIZATION.md) |
| [Feynman-Kac normalizer identity and finite-space importance-sampling, effective-sample-size and tempering bounds](results/feynman-kac-smc-barriers/PROOF.md) | [✅ Complete](results/feynman-kac-smc-barriers/FORMALIZATION.md) |
| [Wyman proton linkage: pH-switch ceilings and single-site trade-offs](results/wyman-ph-switch-barriers/PROOF.md) | [✅ Complete](results/wyman-ph-switch-barriers/FORMALIZATION.md) |
| [Conformational pre-organization, rigidification and conformational-selection kinetics (re-derivations)](results/preorganization-binding-barriers/PROOF.md) | [✅ Complete](results/preorganization-binding-barriers/FORMALIZATION.md) |
| [Allosteric cooperativity and coupling bounds: MWC Hill-slope ceiling, KNF separation, EAM link shift, serial chains](results/allosteric-coupling-barriers/PROOF.md) | [✅ Complete](results/allosteric-coupling-barriers/FORMALIZATION.md) |
| [Discrete-time thermodynamic uncertainty relations: violation of the continuous-time form, triangular-discrimination hierarchy, and a multi-current SNR ceiling](results/discrete-tur-barriers/PROOF.md) | [✅ Complete](results/discrete-tur-barriers/FORMALIZATION.md) |
| [Walsh-Hadamard epistasis: additive approximation, wild-type extrapolation error, Dirichlet energy, and peaks versus sign epistasis](results/epistasis-fourier-barriers/PROOF.md) | [✅ Complete](results/epistasis-fourier-barriers/FORMALIZATION.md) |
| [Combination pharmacology and resistance bounds: Bliss versus Loewe, escape probabilities, sharp-peak quasispecies, log-sum-exp potency, Hill windows](results/drug-resistance-barriers/PROOF.md) | [✅ Complete](results/drug-resistance-barriers/FORMALIZATION.md) |
| [Weighted conformal prediction under covariate shift: pooled coverage sandwich, triviality, and effective-sample-size floors](results/conformal-shift-barriers/PROOF.md) | [✅ Complete](results/conformal-shift-barriers/FORMALIZATION.md) |
| [Opinion pools over finite outcomes: Brier ambiguity, logarithmic and linear pool KL identities, prior-shift recalibration](results/consensus-scoring-barriers/PROOF.md) | [✅ Complete](results/consensus-scoring-barriers/FORMALIZATION.md) |
| [Reliability attenuation, optional stopping for finite filtrations, and e-value inequalities](results/reliability-attenuation-barriers/PROOF.md) | [✅ Complete](results/reliability-attenuation-barriers/FORMALIZATION.md) |
| [Pareto scalarization, 2D hypervolume arithmetic, and superposition-RMSD / dRMSD geometry](results/pareto-procrustes-geometry/PROOF.md) | [✅ Complete](results/pareto-procrustes-geometry/FORMALIZATION.md) |
| [Ternary-complex hook effect (free-ligand parametrization) and multivalent avidity](results/avidity-hook-barriers/PROOF.md) | [✅ Complete](results/avidity-hook-barriers/FORMALIZATION.md) |
| [Morrison tight-binding kinetics, pulse-plus-washout occupancy, a toy delayed-suppression model, and periodic dosing](results/kinetics-residence-barriers/PROOF.md) | [✅ Complete](results/kinetics-residence-barriers/FORMALIZATION.md) |
| [Van 't Hoff least squares and statistical compensation, heat-capacity stability window, and Gibbs-Bogoliubov identities](results/thermo-compensation-barriers/PROOF.md) | [✅ Complete](results/thermo-compensation-barriers/FORMALIZATION.md) |
| [Euclidean distance matrices (Schoenberg), a three-point triangle repair floor, and the TM-score of a fixed deviation profile](results/distance-geometry-barriers/PROOF.md) | [✅ Complete](results/distance-geometry-barriers/FORMALIZATION.md) |
| [Correlation transitivity cone, mediation identity, Simpson reversal, and Manski partial-identification bounds](results/surrogate-paradox-barriers/PROOF.md) | [✅ Complete](results/surrogate-paradox-barriers/FORMALIZATION.md) |
| [Screening cascades, two-model control variates, right-censoring, and the Scarf/Lo expected-improvement bound](results/multifidelity-funnel-barriers/PROOF.md) | [✅ Complete](results/multifidelity-funnel-barriers/FORMALIZATION.md) |
| [Group testing: counting bound, Dorfman cutoff, adaptive pair threshold, and disjunct decoding](results/combinatorial-pooling-barriers/PROOF.md) | [✅ Complete](results/combinatorial-pooling-barriers/FORMALIZATION.md) |
| [Potts zero-sum gauge optimality, multi-information floor, and Chow-Liu optimisation over rooted spanning trees](results/potts-gauge-barriers/PROOF.md) | [✅ Complete](results/potts-gauge-barriers/FORMALIZATION.md) |
| [Split leakage, Kish design effect, isotropic projection nulls, McShane-Whitney envelopes, and ridge leave-one-out](results/split-leakage-barriers/PROOF.md) | [✅ Complete](results/split-leakage-barriers/FORMALIZATION.md) |
| [Elementary bounds relating TM-score, GDT-TS and mean-square deviation of a fixed deviation profile](results/structural-metric-barriers/PROOF.md) | [✅ Complete](results/structural-metric-barriers/FORMALIZATION.md) |
| [Fixed-bond-length chains: reachability bounds, two-link closure, three-bond span, and the discrete Fenchel theorem](results/backbone-kinematics-barriers/PROOF.md) | [✅ Complete](results/backbone-kinematics-barriers/FORMALIZATION.md) |
| [Discrete transition path theory: committor existence and uniqueness, Thomson duality, cut-set bound, and a replica-exchange inequality](results/transition-path-barriers/PROOF.md) | [✅ Complete](results/transition-path-barriers/FORMALIZATION.md) |
| [e-value validity, self-consistent e-BH FDR control, test-supermartingale anytime validity, and selection ceilings](results/anytime-evalue-barriers/PROOF.md) | [✅ Complete](results/anytime-evalue-barriers/FORMALIZATION.md) |
| [Weight-perturbation bounds: Schur norm certificate, layer and depth propagation, quantization ceiling, Net2WiderNet widening, and argmax margin stability](results/weight-perturbation-barriers/PROOF.md) | [✅ Complete](results/weight-perturbation-barriers/FORMALIZATION.md) |
| [Ridge optimality, Sherman-Morrison inversion, OBS pruning, and the Eckart-Young-Mirsky theorem (no leave-one-out result)](results/ridge-loo-capacity-barriers/PROOF.md) | [✅ Complete](results/ridge-loo-capacity-barriers/FORMALIZATION.md) |
| [Finite discrete optimal transport: Kantorovich duality, entropic regularisation and Sinkhorn scaling, Wasserstein–TV sandwich, and a score-matching blindness envelope](results/optimal-transport-barriers/PROOF.md) | [✅ Complete](results/optimal-transport-barriers/FORMALIZATION.md) |
| [SE(d) local frames: FAPE invariance, chirality, softmax Invariant Point Attention equivariance, and the additive-versus-pairwise obstruction](results/se3-frame-equivariance/PROOF.md) | [✅ Complete](results/se3-frame-equivariance/FORMALIZATION.md) |
| [RMSNorm orthogonal gauge invariance, optimal scalar rescaling, transport consistency, FFN-to-GLU identity, and linear CKA invariance and decoupling](results/orthogonal-gauge-transfer/PROOF.md) | [✅ Complete](results/orthogonal-gauge-transfer/FORMALIZATION.md) |
| [Online e-LOND FDR control under arbitrary dependence](results/online-elond-barriers/PROOF.md) | [✅ Complete](results/online-elond-barriers/FORMALIZATION.md) |
| [Attention window truncation, softmax stability, iterated Dobrushin contraction, and the rank-d linear-attention wall](results/attention-geometry-barriers/PROOF.md) | [✅ Complete](results/attention-geometry-barriers/FORMALIZATION.md) |
| [Rounding-error bounds in a floating-point format model, with abstract-grid and recurrence lemmas](results/precision-diffusion-barriers/PROOF.md) | [✅ Complete](results/precision-diffusion-barriers/FORMALIZATION.md) |
| [Steric packing: radius-of-gyration floor and its attainment, excluded-volume wall from disjoint balls, Lennard-Jones minimum, clash repair with attainment, and cosine/simplex ceilings](results/steric-packing-barriers/PROOF.md) | [✅ Complete](results/steric-packing-barriers/FORMALIZATION.md) |
| [Generator/selector bookkeeping, Best-of-K thresholds, diminishing returns, and scorer-noise regret](results/generator-selector-barriers/PROOF.md) | [✅ Complete](results/generator-selector-barriers/FORMALIZATION.md) |
| [Mass-action reaction networks: Horn-Jackson Lyapunov function and uniqueness of the complex-balanced steady state per compatibility class](results/crn-lyapunov-barriers/PROOF.md) | [✅ Complete](results/crn-lyapunov-barriers/FORMALIZATION.md) |
| [Weighted-graph Laplacian identities and Cheeger's inequality with a variational lambda_2](results/spectral-graph-barriers/PROOF.md) | [✅ Complete](results/spectral-graph-barriers/FORMALIZATION.md) |
| [SIR peak from the ODE, Michaelis-Menten exposure, antiviral threshold algebra, and the Moran fixation probability as the unique solution of the first-step equations](results/viral-moran-barriers/PROOF.md) | [✅ Complete](results/viral-moran-barriers/FORMALIZATION.md) |
| [Actuator-disc momentum theory, streamtube capture radius, Stokes particle response, and vortex-cylinder axis flow](results/rotor-inflow-capture-barriers/PROOF.md) | [✅ Complete](results/rotor-inflow-capture-barriers/FORMALIZATION.md) |
| [Rectified-stereo triangulation error: exact depth-error envelope with attainment, first-order sensitivities, and exact baseline threshold](results/shared-frame-stereo-bounds/PROOF.md) | [✅ Complete](results/shared-frame-stereo-bounds/FORMALIZATION.md) |
| [Blind-window pursuit: reachable balls and the exact minimax miss value for bounded-acceleration double integrators](results/delayed-intercept-miss-barriers/PROOF.md) | [✅ Complete](results/delayed-intercept-miss-barriers/FORMALIZATION.md) |
| [Aliasing, jitter attenuation, Poisson clutter, and Wald's identity with the SPRT sample-size lower bound](results/event-spectral-discrimination-barriers/PROOF.md) | [✅ Complete](results/event-spectral-discrimination-barriers/FORMALIZATION.md) |
| [Discrete-time control barrier functions: forward invariance with sharp rate and threshold, standoff kinematics, sampling margin, and the CBF-QP half-space filter](results/dynamic-geofence-safety-barriers/PROOF.md) | [✅ Complete](results/dynamic-geofence-safety-barriers/FORMALIZATION.md) |
| [Erlang-B blocking probability: recursion, monotonicity in servers and load, and elementary perch-queue algebra](results/perch-ambush-queueing-bounds/PROOF.md) | [✅ Complete](results/perch-ambush-queueing-bounds/FORMALIZATION.md) |
| [Superposed Gaussian beams through a common focus: power conservation, unique focal maximum, contrast bound and exact jitter average](results/multi-beam-voxel-safety-bounds/PROOF.md) | [✅ Complete](results/multi-beam-voxel-safety-bounds/FORMALIZATION.md) |
| [Minnaert bubble resonance and stage-structured Leslie R0: textbook computations](results/bubble-resonance-stage-leverage/PROOF.md) | [✅ Complete](results/bubble-resonance-stage-leverage/FORMALIZATION.md) |
| [Null-space constrained linear edits: least-norm solutions of linear constraints](results/nullspace-edit-barriers/PROOF.md) | [✅ Complete](results/nullspace-edit-barriers/FORMALIZATION.md) |
| [Distillation cross-entropy identity, corpus-coverage arithmetic, optimal blending, softmax temperature, pigeonhole quantisation floor](results/distillation-corpus-barriers/PROOF.md) | [✅ Complete](results/distillation-corpus-barriers/FORMALIZATION.md) |
| [Scalar Kalman filter: Joseph-form gain, Riccati fixed point and information-form fusion](results/kalman-fusion-barriers/PROOF.md) | [✅ Complete](results/kalman-fusion-barriers/FORMALIZATION.md) |
| [Coherent combining SNR gain, ULA Dirichlet beampattern, spatial Nyquist, phase-error floor and matched filter](results/phasor-beamforming-barriers/PROOF.md) | [✅ Complete](results/phasor-beamforming-barriers/FORMALIZATION.md) |
| [Kabsch–Umeyama alignment: trace form, O(3) versus SO(3) optima with a 2σ₃ trace gap, and centroid decoupling](results/kabsch-procrustes-rigidity/PROOF.md) | [✅ Complete](results/kabsch-procrustes-rigidity/FORMALIZATION.md) |
| [Triangle-inequality closure, Heron and Cayley-Menger identities, and elementary pair facts](results/triangle-pair-closure-barriers/PROOF.md) | [✅ Complete](results/triangle-pair-closure-barriers/FORMALIZATION.md) |
| [Low-rank adapter parameter count, Eckart-Young floor for LoRA products, and task-vector merging algebra](results/lora-subspace-merge-barriers/PROOF.md) | [✅ Complete](results/lora-subspace-merge-barriers/FORMALIZATION.md) |
| [Discrete-time Lyapunov decay, ISS tubes, one-step scalar LQR, actuator-saturation escape, and deadzone steps](results/lyapunov-stability-control/PROOF.md) | [✅ Complete](results/lyapunov-stability-control/FORMALIZATION.md) |
| [Epipolar ghost statistics derived on a finite uniform model, with elementary marker-constellation identifiability bounds](results/marker-constellation-epipolar-barriers/PROOF.md) | [✅ Complete](results/marker-constellation-epipolar-barriers/FORMALIZATION.md) |
| [Rate-limited tilt: extremal endpoints and exact blind-window lateral miss floor, with elementary thrust-vectoring lemmas](results/underactuated-thrust-intercept-barriers/PROOF.md) | [✅ Complete](results/underactuated-thrust-intercept-barriers/FORMALIZATION.md) |
| [Assignment margins, LP integrality via Birkhoff-von Neumann, Kuhn dual certificates, and an occlusion horizon derived from a variance recursion](results/assignment-occlusion-barriers/PROOF.md) | [✅ Complete](results/assignment-occlusion-barriers/FORMALIZATION.md) |
| [Capture region of a conical funnel wall under Coulomb friction, with elementary supporting lemmas](results/funnel-docking-capture-barriers/PROOF.md) | [✅ Complete](results/funnel-docking-capture-barriers/FORMALIZATION.md) |
| [Bradley-Terry and Elo: transitivity, cycle impossibility, NLL curvature, Hoeffding sample size, and Elo update moments](results/bradley-terry-elo-barriers/PROOF.md) | [✅ Complete](results/bradley-terry-elo-barriers/FORMALIZATION.md) |
| [Holdout statistics: inverse-variance blending, public/private split variance, sub-Gaussian selection bias, leakage, and update counts](results/leaderboard-overfit-barriers/PROOF.md) | [✅ Complete](results/leaderboard-overfit-barriers/FORMALIZATION.md) |
| [Proper scoring rules, Brier calibration decomposition, log-loss clipping, ECE sandwich, and temperature scaling](results/proper-scoring-calibration/PROOF.md) | [✅ Complete](results/proper-scoring-calibration/FORMALIZATION.md) |
| [Ensemble blending: Krogh-Vedelsby ambiguity identity, equicorrelated variance, and two-predictor blends](results/ensemble-blending-diversity/PROOF.md) | [✅ Complete](results/ensemble-blending-diversity/FORMALIZATION.md) |
| [Mixture-of-Experts routing: auxiliary-loss range, capacity token drop, collision floor, and top-k renormalization](results/moe-routing-capacity-barriers/PROOF.md) | [✅ Complete](results/moe-routing-capacity-barriers/FORMALIZATION.md) |
| [Speculative sampling over a finite vocabulary: losslessness, acceptance rate, tokens per round, and a speedup cost model](results/speculative-decoding-barriers/PROOF.md) | [✅ Complete](results/speculative-decoding-barriers/FORMALIZATION.md) |
| [Structured state-space recurrences: discretization stability, BIBO envelope, memory horizon, and state-dimension bounds](results/ssm-recurrence-stability-barriers/PROOF.md) | [✅ Complete](results/ssm-recurrence-stability-barriers/FORMALIZATION.md) |
| [Welch coherence bound, Gershgorin lower frame bound, and regular-simplex attainment in R^d](results/superposition-welch-barriers/PROOF.md) | [✅ Complete](results/superposition-welch-barriers/FORMALIZATION.md) |
| [Finite flow-matching identities: straight-path kinetic-energy floor, conditional-mean decompositions, and 1D sorted matching](results/flow-matching-straightness/PROOF.md) | [✅ Complete](results/flow-matching-straightness/FORMALIZATION.md) |
| [One-compartment IV-bolus repeated dosing: accumulation, loading dose, concentration-window interval, and steady-state AUC](results/pk-compartment-dosing-barriers/PROOF.md) | [✅ Complete](results/pk-compartment-dosing-barriers/FORMALIZATION.md) |
| [Hessian-weighted rounding bounds, two-variable OBS/OBQ compensation, and the high-resolution bit-allocation optimum](results/hessian-quantization-barriers/PROOF.md) | [✅ Complete](results/hessian-quantization-barriers/FORMALIZATION.md) |
| [UCB1 pull counts on the good event, alpha-beta correctness on finite game trees, and elementary rollout and verifier bounds](results/mcts-uct-search-barriers/PROOF.md) | [✅ Complete](results/mcts-uct-search-barriers/FORMALIZATION.md) |
| [Alternating projections between subspaces (von Neumann), Fejer and nonexpansiveness of convex projections](results/pocs-alternating-projection-barriers/PROOF.md) | [✅ Complete](results/pocs-alternating-projection-barriers/FORMALIZATION.md) |
| [Velocity-Verlet and explicit Euler for the harmonic oscillator, and the variance fixed point of a discrete Ornstein-Uhlenbeck step](results/symplectic-verlet-md-barriers/PROOF.md) | [✅ Complete](results/symplectic-verlet-md-barriers/FORMALIZATION.md) |
| [Hard-sphere probe accessibility: probe-center locus, cap solid angle, cap union bound and cleft clearance](results/glycan-shield-accessibility/PROOF.md) | [✅ Complete](results/glycan-shield-accessibility/FORMALIZATION.md) |
| [Cheng-Prusoff IC50 relations derived from Michaelis-Menten kinetics, and ADME factor arithmetic](results/enzyme-inhibition-bioavail/PROOF.md) | [✅ Complete](results/enzyme-inhibition-bioavail/FORMALIZATION.md) |
| [Zero partial correlation along a linear (wide-sense Markov) chain, 2x2 precision inverse, and MSA reweighting arithmetic](results/msa-covariation-precision-barriers/PROOF.md) | [✅ Complete](results/msa-covariation-precision-barriers/FORMALIZATION.md) |
| [Gaussian-chain loop entropy term and the constant-DeltaCp Gibbs-Helmholtz stability curve](results/loop-closure-thermostability/PROOF.md) | [✅ Complete](results/loop-closure-thermostability/FORMALIZATION.md) |
| [Debye-Huckel screened potential from the radial linearised Poisson-Boltzmann equation](results/debye-huckel-electrostatics/PROOF.md) | [✅ Complete](results/debye-huckel-electrostatics/FORMALIZATION.md) |
| [Turing onset conditions and the linear Fisher-KPP spreading speed](results/turing-fisher-reaction-diffusion/PROOF.md) | [✅ Complete](results/turing-fisher-reaction-diffusion/FORMALIZATION.md) |
| [Quadratic-drag fall, source-disc axial inflow integral, and the Stokes-Newton drag crossover](results/bluff-drag-finite-disk-inflow/PROOF.md) | [✅ Complete](results/bluff-drag-finite-disk-inflow/FORMALIZATION.md) |
| [Spherical decay from power conservation, a critical approach speed, and the dipole sixth-power law](results/acoustic-startle-stealth-barriers/PROOF.md) | [✅ Complete](results/acoustic-startle-stealth-barriers/FORMALIZATION.md) |
| [Maximum power transfer with uniqueness and constant-current optimality under Peukert's law](results/battery-sag-peukert-barriers/PROOF.md) | [✅ Complete](results/battery-sag-peukert-barriers/FORMALIZATION.md) |
| [Optimal gated integration (matched filter), strobe gain, and elementary optics facts](results/optical-bloom-strobe-barriers/PROOF.md) | [✅ Complete](results/optical-bloom-strobe-barriers/FORMALIZATION.md) |
| [Register need of binary expression trees (Ershov/Sethi-Ullman/Strahler number) with elementary memory-accounting lemmas](results/tape-dag-pebble-memory-barriers/PROOF.md) | [✅ Complete](results/tape-dag-pebble-memory-barriers/FORMALIZATION.md) |
| [Exact ridge risk and Mallows C_p unbiasedness for diagonal smoothers, a per-coordinate ridge-versus-OLS criterion, and elementary scaling-law facts](results/three-axis-noise-scaling-barriers/PROOF.md) | [✅ Complete](results/three-axis-noise-scaling-barriers/FORMALIZATION.md) |
| [Sterbenz's lemma and round-to-odd double rounding on binary floating-point grids](results/ieee-round-to-odd-sterbenz/PROOF.md) | [✅ Complete](results/ieee-round-to-odd-sterbenz/FORMALIZATION.md) |
| [Noiseless search, betting test martingales on finite spaces, growth-rate sample sizes and e-value peeking costs](results/noisy-bisect-eprocess-power/PROOF.md) | [✅ Complete](results/noisy-bisect-eprocess-power/FORMALIZATION.md) |
| [Principal-angle projector distance, two-constraint minimum-norm edits, and Mahalanobis invariance](results/subspace-principal-angle-imprint/PROOF.md) | [✅ Complete](results/subspace-principal-angle-imprint/FORMALIZATION.md) |
| [LLL-reduced bases: first-vector bound, Hadamard's inequality, and the 2D Hermite equality case](results/lll-lattice-reduction-barriers/PROOF.md) | [✅ Complete](results/lll-lattice-reduction-barriers/FORMALIZATION.md) |
| [Addition chains: doubling cap, length floor, binary-method upper bound, and SLP degree cap](results/addition-chain-slp-barriers/PROOF.md) | [✅ Complete](results/addition-chain-slp-barriers/FORMALIZATION.md) |
| [Lagrangian weak duality, complementary slackness, pruning, Polyak steps, and dual concavity](results/lagrangian-duality-branch-bound/PROOF.md) | [✅ Complete](results/lagrangian-duality-branch-bound/FORMALIZATION.md) |
| [Newsvendor optimality, linear Cournot equilibrium, equal-split quadratic cost, and binary Kelly growth](results/newsvendor-cournot-market-barriers/PROOF.md) | [✅ Complete](results/newsvendor-cournot-market-barriers/FORMALIZATION.md) |
| [Von Neumann minimax for finite zero-sum games, exploitability, and replicator KL conservation](results/nash-minimax-replicator-barriers/PROOF.md) | [✅ Complete](results/nash-minimax-replicator-barriers/FORMALIZATION.md) |
| [Common random numbers, antithetic variates for monotone functions, and law-of-total-variance stratification on finite probability spaces](results/crn-paired-seed-variance-barriers/PROOF.md) | [✅ Complete](results/crn-paired-seed-variance-barriers/FORMALIZATION.md) |
| [Anytime stopping and water-filling time allocation (given a feasible level mu): Lagrangian optimality with uniqueness, plus lockstep quantization](results/realtime-anytime-lockstep-barriers/PROOF.md) | [✅ Complete](results/realtime-anytime-lockstep-barriers/FORMALIZATION.md) |
| [Ledoit-Wolf oracle shrinkage intensity and elementary conditioning facts](results/ledoit-wolf-shrinkage-barriers/PROOF.md) | [✅ Complete](results/ledoit-wolf-shrinkage-barriers/FORMALIZATION.md) |
| [Neyman-Pearson lemma, Chernoff bound for i.i.d. tests, and a finite-n Stein converse](results/chernoff-stein-attribution-barriers/PROOF.md) | [✅ Complete](results/chernoff-stein-attribution-barriers/FORMALIZATION.md) |
| [Le Cam, Pinsker, Fano and Assouad minimax lower bounds on finite spaces](results/fano-lecam-minimax-barriers/PROOF.md) | [✅ Complete](results/fano-lecam-minimax-barriers/FORMALIZATION.md) |
| [L-smooth gradient descent, Polyak-Lojasiewicz convergence and Nesterov acceleration for strongly convex functions](results/smooth-pl-nesterov-barriers/PROOF.md) | [✅ Complete](results/smooth-pl-nesterov-barriers/FORMALIZATION.md) |
| [Online gradient descent regret bounds, strongly convex logarithmic regret, and a scalar AdaGrad lemma](results/online-convex-regret-barriers/PROOF.md) | [✅ Complete](results/online-convex-regret-barriers/FORMALIZATION.md) |
| [Renyi divergence on finite spaces: composition, post-processing, order monotonicity, and the Gaussian mechanism](results/renyi-dp-composition-barriers/PROOF.md) | [✅ Complete](results/renyi-dp-composition-barriers/FORMALIZATION.md) |
| [Top-k contraction, error feedback, client-drift decomposition and compressed averaging](results/federated-drift-compression-barriers/PROOF.md) | [✅ Complete](results/federated-drift-compression-barriers/FORMALIZATION.md) |
| [Singleton, binary Plotkin, Hamming and Gilbert-Varshamov bounds for block codes](results/coding-singleton-plotkin-hamming/PROOF.md) | [✅ Complete](results/coding-singleton-plotkin-hamming/FORMALIZATION.md) |
| [Finite reversible Markov chains: L2(pi) contraction, total-variation mixing bound, and Cheeger inequality](results/markov-mixing-spectral-gap/PROOF.md) | [✅ Complete](results/markov-mixing-spectral-gap/FORMALIZATION.md) |
| [Compressed sensing: null-space property, stable (noiseless) l1 stability, RIP injectivity, and the spark / measurement lower bound](results/compressed-sensing-nsp-barriers/PROOF.md) | [✅ Complete](results/compressed-sensing-nsp-barriers/FORMALIZATION.md) |
| [Clausius-Carnot, Curzon-Ahlborn, and finite-state Landauer-type and Sagawa-Ueda-type work bounds](results/sagawa-ueda-carnot-thermo/PROOF.md) | [✅ Complete](results/sagawa-ueda-carnot-thermo/FORMALIZATION.md) |
| [Robertson and Schrodinger uncertainty, no-cloning, a Heisenberg-scaling bound on phase QFI, and classical Fuchs-van de Graaf](results/quantum-heisenberg-fidelity-barriers/PROOF.md) | [✅ Complete](results/quantum-heisenberg-fidelity-barriers/FORMALIZATION.md) |
| [InfoNCE lower bound on mutual information (finite), with elementary alignment-uniformity, EWC-quadratic, KV-cache and attention-sink identities](results/contrastive-ewc-kv-barriers/PROOF.md) | [✅ Complete](results/contrastive-ewc-kv-barriers/FORMALIZATION.md) |
| [Amdahl, Roofline algebra and successive-halving budget bounds](results/parallel-compute-elementary-bounds/PROOF.md) | [✅ Complete](results/parallel-compute-elementary-bounds/FORMALIZATION.md) |
| [Series decomposition of black pebbling and the pebbling number of stacked transformer DAGs](results/transformer-dag-pebbling/PROOF.md) | [✅ Complete](results/transformer-dag-pebbling/FORMALIZATION.md) |
| [Two random-feature ridge plateaus cannot identify the Bayes noise: confounding, stability and nearest-neighbour upper bounds](results/noise-misspecification-confounding/PROOF.md) | [✅ Complete](results/noise-misspecification-confounding/FORMALIZATION.md) |
| [e-LOND on a reused panel: validity under adaptive queries with one-bit feedback](results/elond-adaptive-reuse/PROOF.md) | [✅ Complete](results/elond-adaptive-reuse/FORMALIZATION.md) |
| [Integer bit allocation as a multiple-choice knapsack: exactness conditions for the Lagrangian greedy and a computable gap certificate](results/mixed-precision-bit-allocation/PROOF.md) | [✅ Complete](results/mixed-precision-bit-allocation/FORMALIZATION.md) |
| [A computable per-sample certificate for approximate leave-one-out in L2-penalised multinomial logistic regression](results/certified-alo-multinomial/PROOF.md) | [✅ Complete](results/certified-alo-multinomial/FORMALIZATION.md) |
| [The kissing number in dimension 3 is 12: a Delsarte linear program with a Gram-determinant cap analysis](results/kissing-number-three/PROOF.md) | [✅ Complete](results/kissing-number-three/FORMALIZATION.md) |
| [Exact series reduction for black pebbling with recomputation, and series-parallel DAGs](results/sp-recompute-pebbling/PROOF.md) | [✅ Complete](results/sp-recompute-pebbling/FORMALIZATION.md) |
| [A verified floating-point path for the certified approximate leave-one-out theorem: a-posteriori rational verification of float64 approximations](results/certified-alo-float/PROOF.md) | [✅ Complete](results/certified-alo-float/FORMALIZATION.md) |
| [An all-length block classification of two-small-step chains](results/two-small-steps/PROOF.md) | 🟡 Supporting lemmas |
| [The counting exponent at every fixed AM defect](results/fixed-defect-counting/PROOF.md) | 🟡 Supporting lemmas |
| [Well-ordering and global order type of real AM defects](results/am-defect-order/PROOF.md) | 🟡 Supporting lemmas |
| [The order type ω^k of each bounded AM-defect slice](results/am-defect-slices/PROOF.md) | 🟡 Supporting lemmas |
| [Extremal values and optimal simultaneous cancellation](results/signed-growth/PROOF.md) | 🟡 Supporting lemmas |
| [Unique integer recovery from narrow product intervals](results/narrow-products/PROOF.md) | 🟡 Supporting lemmas |
| [Directed recovery from monotone polynomial intervals](results/directed-monotone-recovery/PROOF.md) | 🟡 Supporting lemmas |
| [Square-root reconstruction in low-defect sectors](results/root-closure-sectors/PROOF.md) | 🟡 Supporting lemmas |
| [Ranking-metric ceilings under total variation overlap](results/separability-ceiling/PROOF.md) | 🟡 Supporting lemmas |
| [Bregman identity, Hoeffding's lemma, Hedge, Gibbs mirror step, and greedy submodular maximization with curvature](results/mirror-descent-barriers/PROOF.md) | 🟡 Supporting lemmas |
| [Diffusion log-SNR schedules, finite-mixture Tweedie identity, additive-noise-channel Wiener risk, and uniform log-SNR discretization](results/diffusion-snr-schedule-barriers/PROOF.md) | 🟡 Supporting lemmas |
| [Gaussian shrinkage: Stein lemma, the James-Stein risk identity (conditional) and scalar empirical-Bayes closed forms](results/james-stein-shrinkage-dominance/PROOF.md) | 🟡 Supporting lemmas |
| [Little's law on finite sample paths and the algebra of the Pollaczek-Khinchine, Kingman and speed-up formulas](results/mg1-queue-heavy-traffic-barriers/PROOF.md) | 🟡 Supporting lemmas |
| [Interaction-aware certified bounds for mixed-precision bit allocation: a quadratic multiple-choice knapsack with exact positive-semidefinite certificates](results/bit-allocation-interactions/PROOF.md) | 🟡 Supporting lemmas |
| [At most two assignments from an informative arithmetic cycle](results/informative-cycles/PROOF.md) | ⬜ Not formalized |
| [Complete bounded enumeration of two-small-step AM chains](results/bounded-am-chains/PROOF.md) | ⬜ Not formalized |
| [Exact affine root domains in balanced components](results/affine-domains/PROOF.md) | ⬜ Not formalized |
| [Divisor certificates for nonlinear fractional-linear domains](results/nonlinear-domains/PROOF.md) | ⬜ Not formalized |
| [Twelve squaring rays with seven canonical nonsquares](results/seven-nonsquares/PROOF.md) | ⬜ Not formalized |
| [Infinitely many primitive rays with six nonsquares](results/six-nonsquares/PROOF.md) | ⬜ Not formalized |
| [Sharp counting order for shortest defect-two endpoints](results/two-defect-counting/PROOF.md) | ⬜ Not formalized |
| [Sharp completion and increment bounds from an AM prefix](results/prefix-extrema/PROOF.md) | ⬜ Not formalized |
| [A sharp nonsquare bound for positive arithmetic with arbitrary seeds](results/record-defect/PROOF.md) | ⬜ Not formalized |
| [Exact synthesis by target saturation and helper branching](results/target-saturation/PROOF.md) | ⬜ Not formalized |
| [A complete finite menu for the final helper](results/final-helper/PROOF.md) | ⬜ Not formalized |
| [Product constraints over finite palettes: feasibility and costs](results/product-palettes/PROOF.md) | ⬜ Not formalized |
| [Factor recovery through guarded arithmetic paths](results/guarded-product-paths/PROOF.md) | ⬜ Not formalized |
| [Exact computation costs for the integer 255](results/integer-255/PROOF.md) | ⬜ Not formalized |
| [Exact register requirements for a fixed one-shot DAG](results/one-shot-registers/PROOF.md) | ⬜ Not formalized |
| [Star-chain lifting and finite Scholz–Brauer certificates](results/scholz-finite/PROOF.md) | ⬜ Not formalized |
| [An elementary eventually-periodic case of essential components](results/periodic-essential-components/PROOF.md) | ⬜ Not formalized |
| [Matroid polynomial conjectures on q-uniform matroids with free points](results/q-uniform-matroid-checks/PROOF.md) | ⬜ Not formalized |
| [The maximal-energy divisor set of integral circulant graphs of order p^2q^3](results/icg-energy-p2q3/PROOF.md) | ⬜ Not formalized |
| [Exact certificates for maximal-energy integral circulant graphs at the primes 2 and 3](results/icg-energy-exceptional-orders/PROOF.md) | ⬜ Not formalized |
| [A seven-vertex DAG on which no visit rule bounds the pebbling number exactly](results/dag-visit-bound-gap/PROOF.md) | ⬜ Not formalized |

<!-- END GENERATED LEAN STATUS -->

Each entry has an exact statement, assumptions, manuscript, primary references, executable checks where available, and explicit formalization scope in [catalogue.json](catalogue.json). A successful finite search establishes its stated finite claim. A supporting Lean lemma establishes its formal statement. The ticks refer to the exact claims linked in the table; they do not certify broader conjectures, novelty or independent review. These labels are generated from the catalogue and checked by CI.

## Reproduce

The checks need Python 3.12 or newer. The core project `lean/` uses Lean 4.8.0 and the Mathlib
project `formal/` uses Lean 4.34.1; each pins its toolchain. From a fresh checkout:

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -e ".[dev]"
python -m scripts.check_catalogue
python -m scripts.lean_registry --check
python -m scripts.lean_icg_families --check
python -m scripts.verify all
python -m scripts.check_certificates
python -m scripts.check_formalization        # needs Lean 4.8.0 on PATH
(cd formal && lake exe cache get && lake build)
```

The Python dependencies are pinned in [pyproject.toml](pyproject.toml). Installation, expected
evidence and audit limitations are described in the [verification guide](docs/verification.md).
CI runs these steps on every push and pull request.

## Layout

- `results/`: self-contained mathematical manuscripts, with a statement correspondence for each
  Lean formalization.
- `catalogue.json` and `CONTENTS.md`: structured records and generated navigation.
- `solved/`, `checks/` and `tests/`: exact arithmetic implementations, independent enumerations
  and differential tests.
- `lean/`: Lean 4.8.0 core lemmas, with a hand-maintained
  [theorem registry](docs/formalization.json).
- `formal/`: the Lean 4.34.1 / Mathlib project. Its
  [theorem registry](docs/formalization-mathlib.json) and the axiom audit
  `formal/FormalTests/Axioms.lean` are generated from the catalogue by `scripts.lean_registry`.
- `scripts/`: the catalogue, registry, certificate and source checks.
- `docs/`: evidence standards, open questions and provenance.

This collection uses the [MIT license](LICENSE). Its catalogue-and-verification organization takes inspiration from [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures). That reference is organizational inspiration, not mathematical evidence. The initial research was developed with assistance from OpenAI Codex and Anthropic Claude; independent mathematical review is pending.
