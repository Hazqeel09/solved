# Solved

A growing collection of mathematical problems, constructions, proof drafts and reproducible checks. Entries are organized by subject and can extend to any area of mathematics.

**Current catalogue:** 118 entries, comprising 113 research proof drafts and 5 finite verification records (90 with complete Lean formalizations). Twenty-seven core Lean 4.8.0 modules (`lean/`) include supporting lemmas and complete formalizations of the squaring counterexample, the main additive subtraction-gap theorem, its computable-threshold extension, and the obstruction to marked-root reconstruction. A separate Lean 4.34.1 / Mathlib project, `formal/` (see the [verification guide](docs/verification.md#mathlib-project)), kernel-checks maximal-energy theorems for integral circulant graphs (orders $2^ap^b$, $2p^b$ for all $b$ and odd primes $p$, and twenty two-symbolic-prime regions including prime-dependent maximisers of $2p^2q$ and $2p^3q$), mathematical statistics, numerical analysis, estimation, search, and optimization (certification, ranking envelopes, threshold screening, portfolio bounds, variational Goodhart theory, active experimental design, distribution shift, weighted conformal prediction, consensus scoring, reliability attenuation, anytime-valid $e$-values, arbitrary-dependence $e$-BH FDR and $e$-Bonferroni FWER, Arnold–Groeneveld and sub-Gaussian winner's-curse ceilings, surrogate-paradox and Simpson cones, Manski partial identification, Smith-rule screening cascades, multi-fidelity control variates, right-censoring and VoI stopping, combinatorial group testing with Dorfman/Ungar cutoffs and $d$-disjunct decoding, scaffold-split leakage, Y-randomization projection floors, McShane–Whitney minimax envelopes, LOO leverage, compositional weight-perturbation propagation, Schur spectral bounds, quantization/widening and argmax stability, ridge global optimality, Sherman–Morrison rank-one inversion, OBS pruning, Eckart–Young–Mirsky rank-capacity floors, RMSNorm orthogonal gauge invariance and scaled Procrustes transport, online $e$-LOND arbitrary-dependence FDR with Amdahl/Roofline/successive-halving ceilings, attention truncation/Dobrushin collapse and linear-attention rank walls, Higham multiplicative precision drift and sub-ULP/double-rounding walls, generator-vs-selector Best-of-$K$ regret and scorer-noise bounds, Bregman mirror descent, Hoeffding MGF, Hedge regret, Conforti–Cornuéjols curvature submodularity, event-stream spectral discrimination and Wald SPRT barriers, perch-and-ambush Erlang-B queueing and Péclet flux envelopes, null-space projected rank-one weight editing, knowledge-distillation KL decomposition and retrieval variance reduction, Kalman Joseph optimality and information-form fusion, low-rank adapter subspace merging and sign-conflict bounds, multi-target Hungarian assignment and safe occlusion horizons, Bradley–Terry/Elo transitivity and cycle walls, CV-vs-holdout shake-up and adaptive probing ceilings, strictly proper Brier/log-loss calibration and ECE sandwiches, Krogh–Vedelsby ensemble diversity floors, Mixture-of-Experts load-balancing and token-drop bounds, lossless speculative decoding acceptance–TV duality and speedup crossovers, Hessian/GPTQ Schur quantization and AM–GM bit allocation, and UCB1/UCT pull ceilings, alpha–beta soundness, and verifier Bayes lift in `Formal/Stats/*`), metric, convex, projective, and contact geometry (spherical separation obstructions, bipartite reconciliation duality, Pareto scalarization completeness, 2D hypervolume monotonicity, sharp dRMSD–Procrustes alignment, Schoenberg Euclidean distance geometry, metric triangle repair, simplex dimension obstructions, sharp two-sided TM-score–RMSD and four-threshold GDT-TS layer-cake envelopes, superposition objective conflict, kinematic chain reachability, loop closure, dimension-free discrete Fenchel total-turning-angle rigidity, dihedral lever-arm bounds, $\mathrm{SE}(3)$ local-frame equivariance with FAPE/IPA/chiral reflection/1D-Monge obstructions, steric packing $R_g$/excluded-volume/Lennard-Jones/clash-repair/Rankin ceilings, spectral graph Laplacian with Easy and Hard Cheeger sweep-cut bounds, shared-frame stereo triangulation and common-mode cancellation, dynamic geofence standoff and discrete-time CBF-QP invariance, Kabsch–Umeyama algebraic $\mathrm{SO}(3)$ chiral $4\sigma_3$ rigidity, Cayley–Menger triangle-closure and rank-1 expressivity separation, rigid marker-constellation $4\varepsilon$ identifiability and epipolar ghost elimination, conical funnel friction self-jamming and magnetic capture basins, and Welch (1974) coherence and Donoho–Elad sparse-recovery superposition bounds in `Formal/Geometry/*`), mathematical biophysics (Hopfield barriers, nonequilibrium response, kinetic proofreading, Wyman pH linkage, preorganization, MWC/KNF/EAM allostery, epistasis Fourier landscapes, multi-drug resistance, three-body hook-effect and multivalent avidity barriers, tight-binding Morrison kinetics, residence-time conservation, dosing horizons, Horn–Jackson complex-balanced CRN Lyapunov dissipation and Birch equilibrium uniqueness, within-host antiviral $R_0$ clearance, Kermack–McKendrick SIR peak invariant, Michaelis–Menten super-proportional AUC, Moran fixation, Minnaert acoustic bubble resonance with stage-structured Leslie elasticity leverage, and multi-dose pharmacokinetic steady-state accumulation, loading doses, and therapeutic interval walls in `Formal/Biophysics/*`), and non-asymptotic statistical physics, wave optics, fluid mechanics, and control theory (Jarzynski/BAR free-energy perturbation, Feynman–Kac / SMC steering, discrete-time thermodynamic uncertainty relations, enthalpy–entropy compensation and Gibbs–Bogoliubov reorganization, Potts zero-sum gauge and Chow–Liu tree KL optimality, discrete Transition Path Theory Dirichlet/Thomson duality and REMD overlap ceilings, Kantorovich/Sinkhorn optimal transport and Gaussian-mixture score-matching blindness, actuator-disc rotor inflow and Stokes relaxation capture envelopes, delayed-intercept miss-distance and ZEM barriers, multi-beam converging Gaussian voxel optics, coherent phasor array Dirichlet beampatterns and spatial Nyquist bounds, diffusion log-SNR schedules with Tweedie score and Gaussian I-MMSE identities, discrete-time Lyapunov contraction, ISS disturbance tubes, LQR Riccati optimality, and actuator-saturation escape walls, underactuated thrust-tilt Pareto envelopes and ceiling-suction escape walls, structured state-space ZOH/Tustin stability and BIBO memory horizons, and Benamou–Brenier flow-matching straightness and CFM objective equivalence in `Formal/Physics/*`). Independent mathematical review remains pending.

[Browse the catalogue](CONTENTS.md) · [Verification guide](docs/verification.md) · [Open questions](docs/open-questions.md) · [Contributing](CONTRIBUTING.md)

## Work awaiting Lean verification (27 November 2026)

These are exact computer certificates in Python. They are **not claimed as results** until each has a Lean formalization and a statement correspondence. That work is in progress.

- [Integral circulant graphs at the primes 2 and 3](results/icg-energy-exceptional-orders/PROOF.md): certificates for 49 order families. The 19 families $3^ap^b$ reproduce known theorems (Jiang–Yang, Dong). No earlier treatment was found for the other 30, which include every even order listed and a ratio-dependent maximiser for $2p^2q$. The 19 families $2^ap^b$ among them are now [Lean-verified](results/icg-energy-even-orders/PROOF.md), and so are the orders with two symbolic primes ([entry](results/icg-energy-two-symbolic-primes/PROOF.md)), including the ratio-dependent maximisers of $2p^2q$ and $2p^3q$.
- [Roldán's conjecture for ICG(p²q³)](results/icg-energy-p2q3/PROOF.md): an independent re-verification of a result already proved by Park, Schreib, Jiang–Yang and Dong.
- [Matroid polynomial checks on q-uniform matroids](results/q-uniform-matroid-checks/PROOF.md): negative evidence on 9,371 matroids for open conjectures.

## Results

<!-- BEGIN GENERATED LEAN STATUS -->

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
| [Exact sample requirements for certifying a bounded violation rate](results/certification-samples/PROOF.md) | [✅ Complete](results/certification-samples/FORMALIZATION.md) |
| [Sharp ranking envelopes under total variation overlap](results/separability-ceiling/PROOF.md) | [✅ Complete](results/separability-ceiling/FORMALIZATION.md) |
| [Measurement complexity of adaptive threshold screening](results/cohort-classification-cost/PROOF.md) | [✅ Complete](results/cohort-classification-cost/FORMALIZATION.md) |
| [Sharp correlated portfolio hit-probability bounds and submodular certificates](results/correlated-portfolio-bounds/PROOF.md) | [✅ Complete](results/correlated-portfolio-bounds/FORMALIZATION.md) |
| [Spherical separation obstructions and bipartite reconciliation duality](results/spherical-epitope-separation/PROOF.md) | [✅ Complete](results/spherical-epitope-separation/FORMALIZATION.md) |
| [Multi-species equilibrium Hopfield barriers and therapeutic-window limits](results/equilibrium-hopfield-barrier/PROOF.md) | [✅ Complete](results/equilibrium-hopfield-barrier/FORMALIZATION.md) |
| [Sharp nonlinear thermodynamic response bounds for nonequilibrium Markov networks](results/nonequilibrium-nonlinear-response/PROOF.md) | [✅ Complete](results/nonequilibrium-nonlinear-response/FORMALIZATION.md) |
| [Variational Goodhart theory, heavy-tail Renyi/chi-squared rescue, and Gibbs phase transitions](results/variational-goodhart-bounds/PROOF.md) | [✅ Complete](results/variational-goodhart-bounds/FORMALIZATION.md) |
| [Exact kinetic proofreading error-dissipation and multi-stage yield-error barriers](results/kinetic-proofreading-barriers/PROOF.md) | [✅ Complete](results/kinetic-proofreading-barriers/FORMALIZATION.md) |
| [Exact non-asymptotic free-energy perturbation, Bennett acceptance ratio, and Jarzynski bias barriers](results/jarzynski-fep-barriers/PROOF.md) | [✅ Complete](results/jarzynski-fep-barriers/FORMALIZATION.md) |
| [Information-geometric active experimental design, Kiefer-Wolfowitz duality, and batch correlation loss](results/active-design-optimality/PROOF.md) | [✅ Complete](results/active-design-optimality/FORMALIZATION.md) |
| [Non-asymptotic distribution-shift risk envelopes, active target-domain anchoring, and multi-target conflict](results/distribution-shift-barriers/PROOF.md) | [✅ Complete](results/distribution-shift-barriers/FORMALIZATION.md) |
| [Feynman-Kac and Sequential Monte Carlo steering, importance-sampling collapse, and optimal annealing barriers](results/feynman-kac-smc-barriers/PROOF.md) | [✅ Complete](results/feynman-kac-smc-barriers/FORMALIZATION.md) |
| [Wyman protonation-linkage thermodynamics and sharp recycling-antibody pH-switch ceilings](results/wyman-ph-switch-barriers/PROOF.md) | [✅ Complete](results/wyman-ph-switch-barriers/FORMALIZATION.md) |
| [Conformational pre-organization, subspace rigidification laws, and CS/IF kinetic reversal](results/preorganization-binding-barriers/PROOF.md) | [✅ Complete](results/preorganization-binding-barriers/FORMALIZATION.md) |
| [Quantitative barriers in allosteric cooperativity and multi-domain coupling](results/allosteric-coupling-barriers/PROOF.md) | [✅ Complete](results/allosteric-coupling-barriers/FORMALIZATION.md) |
| [Discrete-time thermodynamic uncertainty relations: counterexamples, sharp hierarchy, and multi-current saturation](results/discrete-tur-barriers/PROOF.md) | [✅ Complete](results/discrete-tur-barriers/FORMALIZATION.md) |
| [Walsh-Hadamard epistasis barriers, wild-type extrapolation bias, and spectral ruggedness](results/epistasis-fourier-barriers/PROOF.md) | [✅ Complete](results/epistasis-fourier-barriers/FORMALIZATION.md) |
| [Quantitative barriers in multi-drug synergy, resistance escape, and broad-spectrum pharmacology](results/drug-resistance-barriers/PROOF.md) | [✅ Complete](results/drug-resistance-barriers/FORMALIZATION.md) |
| [Weighted conformal prediction under covariate shift: coverage sandwiches and ESS barriers](results/conformal-shift-barriers/PROOF.md) | [✅ Complete](results/conformal-shift-barriers/FORMALIZATION.md) |
| [Probabilistic consensus scoring, log-odds ambiguity, and prior-shift calibration](results/consensus-scoring-barriers/PROOF.md) | [✅ Complete](results/consensus-scoring-barriers/FORMALIZATION.md) |
| [Assay reproducibility attenuation, optional stopping, and anytime-valid e-value barriers](results/reliability-attenuation-barriers/PROOF.md) | [✅ Complete](results/reliability-attenuation-barriers/FORMALIZATION.md) |
| [Pareto scalarization completeness, hypervolume monotonicity, and sharp dRMSD-Procrustes geometry](results/pareto-procrustes-geometry/PROOF.md) | [✅ Complete](results/pareto-procrustes-geometry/FORMALIZATION.md) |
| [Ternary complex hook-effect and multivalent avidity barriers](results/avidity-hook-barriers/PROOF.md) | [✅ Complete](results/avidity-hook-barriers/FORMALIZATION.md) |
| [Tight-binding Morrison kinetics, residence-time conservation, and dosing-horizon barriers](results/kinetics-residence-barriers/PROOF.md) | [✅ Complete](results/kinetics-residence-barriers/FORMALIZATION.md) |
| [Enthalpy-entropy compensation, heat-capacity stability windows, and Gibbs-Bogoliubov reorganization](results/thermo-compensation-barriers/PROOF.md) | [✅ Complete](results/thermo-compensation-barriers/FORMALIZATION.md) |
| [Euclidean distance matrix realizability, metric repair, and sharp TM-score-RMSD geometry](results/distance-geometry-barriers/PROOF.md) | [✅ Complete](results/distance-geometry-barriers/FORMALIZATION.md) |
| [Surrogate-paradox correlation geometry, Simpson reversal cones, and partial-identification bounds](results/surrogate-paradox-barriers/PROOF.md) | [✅ Complete](results/surrogate-paradox-barriers/FORMALIZATION.md) |
| [Optimal screening cascades, multi-fidelity control variates, right-censoring, and VoI stopping](results/multifidelity-funnel-barriers/PROOF.md) | [✅ Complete](results/multifidelity-funnel-barriers/FORMALIZATION.md) |
| [Combinatorial group testing, Dorfman and Ungar phase transitions, and disjunct decoding](results/combinatorial-pooling-barriers/PROOF.md) | [✅ Complete](results/combinatorial-pooling-barriers/FORMALIZATION.md) |
| [Potts sequence-model zero-sum gauge optimality, Chow-Liu tree KL, and multi-information barriers](results/potts-gauge-barriers/PROOF.md) | [✅ Complete](results/potts-gauge-barriers/FORMALIZATION.md) |
| [Scaffold-split leakage, Y-randomization projection floors, and applicability-domain minimax envelopes](results/split-leakage-barriers/PROOF.md) | [✅ Complete](results/split-leakage-barriers/FORMALIZATION.md) |
| [Multi-threshold structural metric envelopes and superposition objective conflict](results/structural-metric-barriers/PROOF.md) | [✅ Complete](results/structural-metric-barriers/FORMALIZATION.md) |
| [Discrete kinematic chain reachability, loop closure, and Fenchel curvature rigidity](results/backbone-kinematics-barriers/PROOF.md) | [✅ Complete](results/backbone-kinematics-barriers/FORMALIZATION.md) |
| [Discrete Transition Path Theory duality, cut-set bottlenecks, and replica-exchange overlap ceilings](results/transition-path-barriers/PROOF.md) | [✅ Complete](results/transition-path-barriers/FORMALIZATION.md) |
| [Arbitrary-dependence e-BH false discovery control, e-Bonferroni FWER, and winner's-curse ceilings](results/anytime-evalue-barriers/PROOF.md) | [✅ Complete](results/anytime-evalue-barriers/FORMALIZATION.md) |
| [Compositional weight-perturbation propagation, Schur spectral bounds, and quantization ceilings](results/weight-perturbation-barriers/PROOF.md) | [✅ Complete](results/weight-perturbation-barriers/FORMALIZATION.md) |
| [Ridge optimality, Sherman-Morrison inversion, OBS pruning, and rank-capacity floors](results/ridge-loo-capacity-barriers/PROOF.md) | [✅ Complete](results/ridge-loo-capacity-barriers/FORMALIZATION.md) |
| [Discrete optimal transport duality, Sinkhorn entropic sandwiches, and score-matching blindness](results/optimal-transport-barriers/PROOF.md) | [✅ Complete](results/optimal-transport-barriers/FORMALIZATION.md) |
| [SE(3) local-frame equivariance, FAPE invariance, chiral reflection sign flip, and 1D pair obstructions](results/se3-frame-equivariance/PROOF.md) | [✅ Complete](results/se3-frame-equivariance/FORMALIZATION.md) |
| [RMSNorm orthogonal gauge invariance, scaled Procrustes transport, GLU morphs, and CKA decoupling](results/orthogonal-gauge-transfer/PROOF.md) | [✅ Complete](results/orthogonal-gauge-transfer/FORMALIZATION.md) |
| [Online e-LOND arbitrary-dependence FDR, Amdahl and Roofline ceilings, and successive halving budgets](results/online-elond-barriers/PROOF.md) | [✅ Complete](results/online-elond-barriers/FORMALIZATION.md) |
| [Attention window truncation, softmax Lipschitz stability, Dobrushin collapse, and linear-attention rank walls](results/attention-geometry-barriers/PROOF.md) | [✅ Complete](results/attention-geometry-barriers/FORMALIZATION.md) |
| [Floating-point precision drift, hybrid trunk-denoiser bounds, sub-ULP walls, and double rounding](results/precision-diffusion-barriers/PROOF.md) | [✅ Complete](results/precision-diffusion-barriers/FORMALIZATION.md) |
| [Steric packing radius floors, Lennard-Jones global minimum, clash repair, and Rankin ceilings](results/steric-packing-barriers/PROOF.md) | [✅ Complete](results/steric-packing-barriers/FORMALIZATION.md) |
| [Generator-vs-selector regret decomposition, Best-of-K sample walls, and scorer noise bounds](results/generator-selector-barriers/PROOF.md) | [✅ Complete](results/generator-selector-barriers/FORMALIZATION.md) |
| [Chemical reaction network Horn-Jackson Lyapunov dissipation and Birch equilibrium uniqueness](results/crn-lyapunov-barriers/PROOF.md) | [✅ Complete](results/crn-lyapunov-barriers/FORMALIZATION.md) |
| [Spectral graph Laplacian, Easy and Hard Cheeger bounds, and edge-weight monotonicity](results/spectral-graph-barriers/PROOF.md) | [✅ Complete](results/spectral-graph-barriers/FORMALIZATION.md) |
| [Bregman mirror descent, Hoeffding MGF, Hedge regret, and curvature-sharpened submodular greedy](results/mirror-descent-barriers/PROOF.md) | [✅ Complete](results/mirror-descent-barriers/FORMALIZATION.md) |
| [Within-host antiviral R0 clearance, SIR peak invariant, Michaelis-Menten AUC, and Moran fixation](results/viral-moran-barriers/PROOF.md) | [✅ Complete](results/viral-moran-barriers/FORMALIZATION.md) |
| [Actuator-disc rotor inflow, Stokes relaxation, suction funneling, and bluff-body deflection](results/rotor-inflow-capture-barriers/PROOF.md) | [✅ Complete](results/rotor-inflow-capture-barriers/FORMALIZATION.md) |
| [Shared-frame stereo triangulation, common-mode cancellation, and sub-pixel log-contrast floors](results/shared-frame-stereo-bounds/PROOF.md) | [✅ Complete](results/shared-frame-stereo-bounds/FORMALIZATION.md) |
| [Delayed-intercept miss-distance floors, actuator lag, ZEM feasibility, and coast trade-offs](results/delayed-intercept-miss-barriers/PROOF.md) | [✅ Complete](results/delayed-intercept-miss-barriers/FORMALIZATION.md) |
| [Event-stream spectral discrimination, Nyquist aliasing, frequency CRLB, and Wald stopping barriers](results/event-spectral-discrimination-barriers/PROOF.md) | [✅ Complete](results/event-spectral-discrimination-barriers/FORMALIZATION.md) |
| [Dynamic geofence standoff radius, discrete-time CBF forward invariance, and safety QP filter](results/dynamic-geofence-safety-barriers/PROOF.md) | [✅ Complete](results/dynamic-geofence-safety-barriers/FORMALIZATION.md) |
| [Perch-and-ambush energy reduction, Erlang-B blocking, alternating recharge, and Peclet flux](results/perch-ambush-queueing-bounds/PROOF.md) | [✅ Complete](results/perch-ambush-queueing-bounds/FORMALIZATION.md) |
| [Multi-beam converging Gaussian optics, voxel fluence contrast, and pointing-jitter bounds](results/multi-beam-voxel-safety-bounds/PROOF.md) | [✅ Complete](results/multi-beam-voxel-safety-bounds/FORMALIZATION.md) |
| [Acoustic bubble Minnaert resonance, off-resonance safety, and stage-structured Leslie leverage](results/bubble-resonance-stage-leverage/PROOF.md) | [✅ Complete](results/bubble-resonance-stage-leverage/FORMALIZATION.md) |
| [Null-space projected rank-one weight editing, interference bounds, and capacity walls](results/nullspace-edit-barriers/PROOF.md) | [✅ Complete](results/nullspace-edit-barriers/FORMALIZATION.md) |
| [Knowledge distillation KL decomposition, finite-corpus ceilings, and retrieval variance reduction](results/distillation-corpus-barriers/PROOF.md) | [✅ Complete](results/distillation-corpus-barriers/FORMALIZATION.md) |
| [Kalman filter Joseph optimality, DARE steady-state variance, and information-form sensor fusion](results/kalman-fusion-barriers/PROOF.md) | [✅ Complete](results/kalman-fusion-barriers/FORMALIZATION.md) |
| [Coherent phasor array gain, Dirichlet beampatterns, spatial Nyquist, and matched-filter optimality](results/phasor-beamforming-barriers/PROOF.md) | [✅ Complete](results/phasor-beamforming-barriers/FORMALIZATION.md) |
| [Kabsch-Umeyama rigid alignment, algebraic SO(3) chiral reflection gap, and centroid decoupling](results/kabsch-procrustes-rigidity/PROOF.md) | [✅ Complete](results/kabsch-procrustes-rigidity/FORMALIZATION.md) |
| [Diffusion log-SNR schedules, Tweedie score identity, Gaussian I-MMSE, and discretization optimality](results/diffusion-snr-schedule-barriers/PROOF.md) | [✅ Complete](results/diffusion-snr-schedule-barriers/FORMALIZATION.md) |
| [Triangle-inequality pair closure, Cayley-Menger realizability, and multiplicative separation](results/triangle-pair-closure-barriers/PROOF.md) | [✅ Complete](results/triangle-pair-closure-barriers/FORMALIZATION.md) |
| [Low-rank adapter subspace merging, task-vector orthogonality, and sign-conflict loss](results/lora-subspace-merge-barriers/PROOF.md) | [✅ Complete](results/lora-subspace-merge-barriers/FORMALIZATION.md) |
| [Discrete-time Lyapunov contraction, ISS disturbance tubes, LQR Riccati, and saturation walls](results/lyapunov-stability-control/PROOF.md) | [✅ Complete](results/lyapunov-stability-control/FORMALIZATION.md) |
| [Rigid marker-constellation identifiability, altitude orientation walls, and epipolar ghost bounds](results/marker-constellation-epipolar-barriers/PROOF.md) | [✅ Complete](results/marker-constellation-epipolar-barriers/FORMALIZATION.md) |
| [Underactuated thrust-vectoring Pareto envelopes, attitude slew lag, and ceiling-suction walls](results/underactuated-thrust-intercept-barriers/PROOF.md) | [✅ Complete](results/underactuated-thrust-intercept-barriers/FORMALIZATION.md) |
| [Multi-target Hungarian assignment margins, spectral disambiguation, and safe occlusion horizons](results/assignment-occlusion-barriers/PROOF.md) | [✅ Complete](results/assignment-occlusion-barriers/FORMALIZATION.md) |
| [Conical funnel docking capture, friction self-jamming, restitution, and magnetic centering basins](results/funnel-docking-capture-barriers/PROOF.md) | [✅ Complete](results/funnel-docking-capture-barriers/FORMALIZATION.md) |
| [Bradley-Terry and Elo transitivity, intransitive cycle walls, NLL convexity, and sample floors](results/bradley-terry-elo-barriers/PROOF.md) | [✅ Complete](results/bradley-terry-elo-barriers/FORMALIZATION.md) |
| [Cross-validation vs. public holdout variance, shake-up floors, and adaptive probing ceilings](results/leaderboard-overfit-barriers/PROOF.md) | [✅ Complete](results/leaderboard-overfit-barriers/FORMALIZATION.md) |
| [Strictly proper scoring rules, Brier calibration decomposition, clipping regret, and ECE sandwiches](results/proper-scoring-calibration/PROOF.md) | [✅ Complete](results/proper-scoring-calibration/FORMALIZATION.md) |
| [Ensemble blending diversity, Krogh-Vedelsby ambiguity, equicorrelated floors, and extrapolation](results/ensemble-blending-diversity/PROOF.md) | [✅ Complete](results/ensemble-blending-diversity/FORMALIZATION.md) |
| [Mixture-of-Experts load-balancing floors, capacity token-drop bounds, and routing collapse](results/moe-routing-capacity-barriers/PROOF.md) | [✅ Complete](results/moe-routing-capacity-barriers/FORMALIZATION.md) |
| [Lossless speculative decoding preservation, acceptance-TV duality, and speedup ceilings](results/speculative-decoding-barriers/PROOF.md) | [✅ Complete](results/speculative-decoding-barriers/FORMALIZATION.md) |
| [Structured state-space recurrence stability, BIBO gain, memory horizon, and rank bottlenecks](results/ssm-recurrence-stability-barriers/PROOF.md) | [✅ Complete](results/ssm-recurrence-stability-barriers/FORMALIZATION.md) |
| [Welch coherence lower bound, sparse recovery spark, and overcomplete superposition capacity](results/superposition-welch-barriers/PROOF.md) | [✅ Complete](results/superposition-welch-barriers/FORMALIZATION.md) |
| [Flow-matching straightness, Benamou-Brenier action, reflow contraction, and CFM equivalence](results/flow-matching-straightness/PROOF.md) | [✅ Complete](results/flow-matching-straightness/FORMALIZATION.md) |
| [Multi-dose pharmacokinetic steady-state accumulation, loading doses, and therapeutic windows](results/pk-compartment-dosing-barriers/PROOF.md) | [✅ Complete](results/pk-compartment-dosing-barriers/FORMALIZATION.md) |
| [Hessian-weighted post-training quantization, GPTQ Schur compensation, and bit-allocation floors](results/hessian-quantization-barriers/PROOF.md) | [✅ Complete](results/hessian-quantization-barriers/FORMALIZATION.md) |
| [UCB1 and UCT pull ceilings, regret decomposition, alpha-beta soundness, and verifier Bayes lift](results/mcts-uct-search-barriers/PROOF.md) | [✅ Complete](results/mcts-uct-search-barriers/FORMALIZATION.md) |
| [Alternating convex projections (POCS), Friedrichs contraction, and infeasible limit-cycle gaps](results/pocs-alternating-projection-barriers/PROOF.md) | [✅ Complete](results/pocs-alternating-projection-barriers/FORMALIZATION.md) |
| [Symplectic Velocity-Verlet conservation, Euler energy blow-up, and Langevin FDT balance](results/symplectic-verlet-md-barriers/PROOF.md) | [✅ Complete](results/symplectic-verlet-md-barriers/FORMALIZATION.md) |
| [Solvent-accessible surface inflation, glycan-shield solid angles, and steric probe exclusion](results/glycan-shield-accessibility/PROOF.md) | [✅ Complete](results/glycan-shield-accessibility/FORMALIZATION.md) |
| [Enzyme inhibition Cheng-Prusoff crossover and oral bioavailability bottleneck barriers](results/enzyme-inhibition-bioavail/PROOF.md) | [✅ Complete](results/enzyme-inhibition-bioavail/FORMALIZATION.md) |
| [MSA covariation effective depth, partial correlation, and Schur precision barriers](results/msa-covariation-precision-barriers/PROOF.md) | [✅ Complete](results/msa-covariation-precision-barriers/FORMALIZATION.md) |
| [Jacobson-Stockmayer loop entropy, Gibbs-Helmholtz maximum stability, and cold denaturation](results/loop-closure-thermostability/PROOF.md) | [✅ Complete](results/loop-closure-thermostability/FORMALIZATION.md) |
| [Debye-Huckel Yukawa screening, cutoff truncation tails, and Manning condensation walls](results/debye-huckel-electrostatics/PROOF.md) | [✅ Complete](results/debye-huckel-electrostatics/FORMALIZATION.md) |
| [Turing diffusion-driven instability thresholds and Fisher-KPP minimum wave speeds](results/turing-fisher-reaction-diffusion/PROOF.md) | [✅ Complete](results/turing-fisher-reaction-diffusion/FORMALIZATION.md) |
| [Bluff-body quadratic drag, finite-disk axial inflow envelope, and duct aperture barriers](results/bluff-drag-finite-disk-inflow/PROOF.md) | [✅ Complete](results/bluff-drag-finite-disk-inflow/FORMALIZATION.md) |
| [Acoustic startle horizons, closing-speed stealth races, and dipole sixth-power scaling](results/acoustic-startle-stealth-barriers/PROOF.md) | [✅ Complete](results/acoustic-startle-stealth-barriers/FORMALIZATION.md) |
| [Internal-resistance voltage sag, maximum power transfer, and Peukert capacity barriers](results/battery-sag-peukert-barriers/PROOF.md) | [✅ Complete](results/battery-sag-peukert-barriers/FORMALIZATION.md) |
| [Gaussian PSF halo bloom, time-division strobing SNR, and motion-blur ceilings](results/optical-bloom-strobe-barriers/PROOF.md) | [✅ Complete](results/optical-bloom-strobe-barriers/FORMALIZATION.md) |
| [Taped DAG Sethi-Ullman pebbling, cut-glue invariance, and Griewank checkpointing barriers](results/tape-dag-pebble-memory-barriers/PROOF.md) | [✅ Complete](results/tape-dag-pebble-memory-barriers/FORMALIZATION.md) |
| [Three-axis data-parameter-noise risk floors, ridge DoF, and Mallows Cp identities](results/three-axis-noise-scaling-barriers/PROOF.md) | [✅ Complete](results/three-axis-noise-scaling-barriers/FORMALIZATION.md) |
| [Sterbenz exact subtraction, Boldo-Melquiond round-to-odd, and quantization margin barriers](results/ieee-round-to-odd-sterbenz/PROOF.md) | [✅ Complete](results/ieee-round-to-odd-sterbenz/FORMALIZATION.md) |
| [Noisy binary search, Fan-Grama-Liu e-process log-wealth floors, and exposure-ledger barriers](results/noisy-bisect-eprocess-power/PROOF.md) | [✅ Complete](results/noisy-bisect-eprocess-power/FORMALIZATION.md) |
| [Subspace principal angles, two-donor minimum-norm edits, and collinear blow-up barriers](results/subspace-principal-angle-imprint/PROOF.md) | [✅ Complete](results/subspace-principal-angle-imprint/FORMALIZATION.md) |
| [LLL lattice reduction Lovasz bounds, 2^(n-1) SVP factors, and 2D Hermite-Minkowski barriers](results/lll-lattice-reduction-barriers/PROOF.md) | [✅ Complete](results/lll-lattice-reduction-barriers/FORMALIZATION.md) |
| [Addition-chain doubling ceilings, log2 length floors, and straight-line program degree walls](results/addition-chain-slp-barriers/PROOF.md) | [✅ Complete](results/addition-chain-slp-barriers/FORMALIZATION.md) |
| [Lagrangian weak duality, complementary slackness, branch-and-bound pruning, and Polyak steps](results/lagrangian-duality-branch-bound/PROOF.md) | [✅ Complete](results/lagrangian-duality-branch-bound/FORMALIZATION.md) |
| [Newsvendor critical fractile, Cournot profit dissipation, TWAP impact, and Kelly log-growth](results/newsvendor-cournot-market-barriers/PROOF.md) | [✅ Complete](results/newsvendor-cournot-market-barriers/FORMALIZATION.md) |
| [Minimax weak duality, cyclic RPS equilibrium, 2x2 saddles, and replicator KL conservation](results/nash-minimax-replicator-barriers/PROOF.md) | [✅ Complete](results/nash-minimax-replicator-barriers/FORMALIZATION.md) |
| [Common random numbers variance reduction, antithetic coupling, seat swapping, and stratification](results/crn-paired-seed-variance-barriers/PROOF.md) | [✅ Complete](results/crn-paired-seed-variance-barriers/FORMALIZATION.md) |
| [Real-time lockstep grid lag, Zilberstein anytime stopping, and clamped score sensitivity](results/realtime-anytime-lockstep-barriers/PROOF.md) | [✅ Complete](results/realtime-anytime-lockstep-barriers/FORMALIZATION.md) |
| [Ledoit-Wolf optimal covariance shrinkage, condition contraction, and Marchenko-Pastur walls](results/ledoit-wolf-shrinkage-barriers/PROOF.md) | [✅ Complete](results/ledoit-wolf-shrinkage-barriers/FORMALIZATION.md) |
| [Neyman-Pearson likelihood-ratio optimality, Chernoff exponents, and document-length walls](results/chernoff-stein-attribution-barriers/PROOF.md) | [✅ Complete](results/chernoff-stein-attribution-barriers/FORMALIZATION.md) |
| [Empirical-Bayes shrinkage, Baranchik positive-part James-Stein dominance, and target encoding](results/james-stein-shrinkage-dominance/PROOF.md) | [✅ Complete](results/james-stein-shrinkage-dominance/FORMALIZATION.md) |
| [Le Cam two-point, Pinsker-KL, Fano, and Assouad minimax lower-bound barriers](results/fano-lecam-minimax-barriers/PROOF.md) | [✅ Complete](results/fano-lecam-minimax-barriers/FORMALIZATION.md) |
| [L-smooth gradient descent, Polyak-Lojasiewicz convergence, and Nesterov acceleration barriers](results/smooth-pl-nesterov-barriers/PROOF.md) | [✅ Complete](results/smooth-pl-nesterov-barriers/FORMALIZATION.md) |
| [Online gradient descent telescoping regret, AdaGrad bounds, and strongly-convex schedules](results/online-convex-regret-barriers/PROOF.md) | [✅ Complete](results/online-convex-regret-barriers/FORMALIZATION.md) |
| [Renyi differential privacy composition, optimal conversion order, and utility variance floors](results/renyi-dp-composition-barriers/PROOF.md) | [✅ Complete](results/renyi-dp-composition-barriers/FORMALIZATION.md) |
| [Federated client drift, Top-k compression contraction, and error-feedback barriers](results/federated-drift-compression-barriers/PROOF.md) | [✅ Complete](results/federated-drift-compression-barriers/FORMALIZATION.md) |
| [Coding-theoretic Singleton, binary Plotkin, Hamming sphere-packing, and Gilbert-Varshamov bounds](results/coding-singleton-plotkin-hamming/PROOF.md) | [✅ Complete](results/coding-singleton-plotkin-hamming/FORMALIZATION.md) |
| [Markov chain L2 spectral contraction, Cauchy-Schwarz TV bridge, and Cheeger relaxation bounds](results/markov-mixing-spectral-gap/PROOF.md) | [✅ Complete](results/markov-mixing-spectral-gap/FORMALIZATION.md) |
| [Compressed sensing Null-Space Property, robust rho-NSP l1 stability, and RIP barriers](results/compressed-sensing-nsp-barriers/PROOF.md) | [✅ Complete](results/compressed-sensing-nsp-barriers/FORMALIZATION.md) |
| [Little's Law, Pollaczek-Khinchine M/G/1 waiting times, Kingman variability, and pooling](results/mg1-queue-heavy-traffic-barriers/PROOF.md) | [✅ Complete](results/mg1-queue-heavy-traffic-barriers/FORMALIZATION.md) |
| [An all-length block classification of two-small-step chains](results/two-small-steps/PROOF.md) | 🟡 Supporting lemmas |
| [The counting exponent at every fixed AM defect](results/fixed-defect-counting/PROOF.md) | 🟡 Supporting lemmas |
| [Well-ordering and global order type of real AM defects](results/am-defect-order/PROOF.md) | 🟡 Supporting lemmas |
| [The proposed sharp type of each bounded AM-defect slice](results/am-defect-slices/PROOF.md) | 🟡 Supporting lemmas |
| [Extremal values and optimal simultaneous cancellation](results/signed-growth/PROOF.md) | 🟡 Supporting lemmas |
| [Unique integer recovery from narrow product intervals](results/narrow-products/PROOF.md) | 🟡 Supporting lemmas |
| [Directed recovery from monotone polynomial intervals](results/directed-monotone-recovery/PROOF.md) | 🟡 Supporting lemmas |
| [Square-root reconstruction in low-defect sectors](results/root-closure-sectors/PROOF.md) | 🟡 Supporting lemmas |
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

<!-- END GENERATED LEAN STATUS -->

Each entry has an exact statement, assumptions, manuscript, primary references, executable checks where available, and explicit formalization scope in [catalogue.json](catalogue.json). A successful finite search establishes its stated finite claim. A supporting Lean lemma establishes its formal statement. The ticks refer to the exact claims linked in the table; they do not certify broader conjectures, novelty or independent review. These labels are generated from the catalogue and checked by CI.

## Reproduce

Use Python 3.12 or newer and Lean 4.8.0. From a fresh checkout:

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -e .
python -m scripts.check_catalogue
python -m scripts.verify all
python -m scripts.check_certificates
python -m scripts.check_formalization
```

The Python checks need only the dependency declared in [pyproject.toml](pyproject.toml). The Lean library uses Lean core. Installation, expected evidence and audit limitations are described in the [verification guide](docs/verification.md). CI runs the same checks.

## Layout

- `results/`: self-contained mathematical manuscripts.
- `catalogue.json` and `CONTENTS.md`: structured records and generated navigation.
- `solved/`, `checks/` and `tests/`: exact arithmetic implementations, independent enumerations and differential tests.
- `lean/`: formal lemmas, with a [theorem registry](docs/formalization.json).
- `docs/`: evidence standards, open questions and provenance.

This collection uses the [MIT license](LICENSE). Its catalogue-and-verification organization takes inspiration from [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures). That reference is organizational inspiration, not mathematical evidence. The initial research was developed with assistance from OpenAI Codex and Anthropic Claude; independent mathematical review is pending.
