# AMSY-Hk: Alonso–Morimoto–Sun–Yang, Theorems 1.1 and 1.2

The folder formalizes Theorem 1.1 (local well-posedness) and Theorem 1.2 (global stability and
exponential decay) of Alonso–Morimoto–Sun–Yang, *Non-cutoff Boltzmann equation with polynomial
decay perturbations*. [Manuscript](https://arxiv.org/pdf/1812.05299)

Both theorems are proved. `#print axioms` lists `propext`, `Classical.choice` and `Quot.sound`
for `localWellPosedness` and for `globalStabilityDecay`.

Paths below are relative to this folder. `Supplementary/` holds formalized material that the two
main theorems do not use (most of §4, the old Galerkin chain); it is not part of the main build.

## Folders

| Folder | Content |
| --- | --- |
| `Main/` | the statements of Theorems 1.1 and 1.2 and their proofs |
| `Spaces/` | the weighted phase Sobolev spaces `Y_l`, real structure, Gaussian space |
| `Spaces/PaperWeakForm/` | the paper's weak formulation and its equivalence with the mode-wise one |
| `Preliminaries/` | kernel hypotheses (`AMSYKernel`), §2 and Appendix B estimates |
| `UpperBounds/` | Propositions 3.1, 3.3 and 3.4 |
| `Coercivity/` | Proposition 3.2 |
| `Energy/` | continuous collision forms and the energy inequality of §6 |
| `Spectral/` | §4 estimates used by Theorem 1.2; DMS decay in `Spectral/DMS/` |
| `LocalExistence/Linear/` | Lemma 7.1 from the linear evolution framework |
| `LocalExistence/NonNegativity/` | preservation of nonnegativity in Lemma 7.1 |
| `LocalExistence/Iteration/` | the iteration and contraction of Theorem 7.1 |
| `GlobalExistence/` | Theorem 1.2: conservation, Gaussian part, polynomial part, bootstrap |

## Theorem map

### Main theorems

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Thm 1.1, statement | `LocalWellPosedness`, `IsRealLocalSolution` | `Main/LocalStatement.lean` |
| Thm 1.1 | `localWellPosedness` | `Main/LocalTheorem.lean` |
| Thm 1.2, statement | `GlobalStabilityDecay` | `Main/GlobalStatement.lean` |
| Thm 1.2 | `globalStabilityDecay`, `globalStabilityDecay_of_framework_hypotheses` | `Main/GlobalTheorem.lean` |
| Thm 1.2, real from complex | `globalStabilityDecay_of_complex` | `Main/RealLocalSolution.lean` |
| Kernel hypotheses of Thm 1.1 | `AMSYKernel` | `Preliminaries/Kernel.lean` |
| Weak formulation of [11] | `IsPaperWeakSolution` | `Spaces/PaperWeakForm/Basic.lean` |
| Equivalence with the mode-wise form | `isWeakSolution_iff_isPaperWeakSolution` | `Spaces/PaperWeakForm/EquivalenceProof.lean` |

### §2 and §3

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Prop 2.2 (revised, R1) | `exists_weakCollision_weighted_extension` | `Preliminaries/CollisionUpper.lean` |
| Prop 2.3(a) | `lintegral_lintegral_power_mul_comp_postVel_incoming` | `Preliminaries/SingularChange.lean` |
| Prop 2.3(b) | `lintegral_lintegral_power_mul_comp_postVel_partner` | `Preliminaries/SingularChange.lean` |
| Prop 2.4, (B.8) | `exists_enorm_sq_ofSchwartz_le_collisionDifferenceEnergyWith_add` | `Preliminaries/AppendixB.lean` |
| (B.7), perturbative form | `exists_collisionDifferenceEnergy_maxwell_molecules_le_perturbation` | `Preliminaries/AppendixB.lean` |
| Prop 3.1, Schwartz tests | `exists_enorm_weight_commutator_le` | `UpperBounds/CommutatorCutoff.lean` |
| Prop 3.1, regular terms | `exists_lintegral_regular_commutator_le` | `UpperBounds/CommutatorCutoff.lean` |
| Prop 3.1, partner weight | `lintegral_commutator_partner_weight_le` | `UpperBounds/CommutatorPartnerWeight.lean` |
| Prop 3.1, weighted spaces | `exists_strong_weight_commutator_extension` | `Supplementary/UpperBounds/CommutatorExtension.lean` |
| Prop 3.2, (3.14) | `exists_extendedWeightedSelfCollision_coercive_quantitative` | `Coercivity/WeightedSobolev.lean` |
| Prop 3.2, continuous form | `exists_continuous_collision_coercive` | `Energy/ContinuousCoercivity.lean` |
| Prop 3.3 | `exists_norm_maxwellian_collision_schwartz_le` | `UpperBounds/MaxwellianPairing.lean` |
| Prop 3.3, weighted `L²` input | `exists_weakCollision_fixed_schwartz_test_of_weightedL2` | `UpperBounds/MaxwellianWeakTest.lean` |
| Prop 3.4, (3.26) | `exists_spatial_collision_term_le` | `UpperBounds/SpatialCollisionPhaseSobolev.lean` |

### §4

Theorem 4.1, Propositions 4.1, 4.2, 4.8 (on `L²(dv)`) and the DMS decay (R3) are in the main
folder `Spectral/`. The rest of §4 is in `Supplementary/Spectral/`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Prop 4.1 | `exists_grazing_dissipation` | `Spectral/GaussianSpectrum/GrazingDissipation.lean` |
| Prop 4.2 | `exists_cutoff_dissipation_of_small` | `Spectral/GaussianSpectrum/CutoffDissipation.lean` |
| Thm 4.1 | `exists_dissipation_weighted` | `Spectral/GaussianSpectrum/Dissipation.lean` |
| Prop 4.3 | `spectrum_dissipativePhaseOperator_subset` | `Supplementary/Spectral/GaussianSpectrum/Viscosity.lean` |
| Remark 4.1, Prop 4.4 | `exists_hilbertBasis_linearizedOperator_eigenvectors` | `Supplementary/Spectral/GaussianSpectrum/Eigenbasis.lean` |
| Cor 4.1 | `essentialSpectrum_linearizedOperator_subset` | `Supplementary/Spectral/GaussianSpectrum/Eigenbasis.lean` |
| Lemma 4.1 | `isRelativelyCompact_gaussianPhaseBoundedPart` | `Supplementary/Spectral/EssentialSpectrum.lean` |
| Prop 4.5, Thm 4.2 (localization, R2) | `spectrum_phaseSemigroup_generator_inter_subset` | `Supplementary/Spectral/EssentialSpectrum.lean` |
| Thm 4.2 (corrected, R3) | `exists_spectrum_phaseSemigroup_generator` | `Supplementary/Spectral/GeneratorModes.lean` |
| Thm 4.2, null space | `phaseSemigroup_generator_eq_zero_iff_mem` | `Supplementary/Spectral/NullSpace.lean` |
| Prop 4.6 | NOT FOUND as a whole; Thm 4.3 takes its conclusion as the premise `hgraz` | — |
| Prop 4.6, commutator (4.24) only | `exists_enorm_grazing_weight_commutator_le` | `Supplementary/Spectral/GrazingCommutator.lean` |
| Prop 4.7 | `exists_tailPairing_le` | `Supplementary/Spectral/WeightedDissipation/TailWeighted.lean` |
| Thm 4.3 (given Prop 4.6) | `exists_weighted_dissipation_of_grazing` | `Supplementary/Spectral/Dissipativity.lean` |
| Prop 4.8 on `L²(dv)` | `norm_boundedPart_le` | `Spectral/BoundedPart.lean` |
| Prop 4.8 | `norm_weightedBoundedPart_le` | `Supplementary/Spectral/WeightedEmbedding.lean` |
| Thm 4.4 | `exists_spectrum_weightedGenerator_eq` | `Supplementary/Spectral/Enlargement.lean` |
| Cor 4.2 (given Thm 4.3) | `exists_norm_weightedSemigroup_sub_weightedPhaseMacroProj_le` | `Supplementary/Spectral/Enlargement.lean` |
| Cor 4.2 in the Gaussian space (DMS) | `exists_phaseSemigroup_decay` | `Spectral/DMS/GaussianDecay.lean` |

### §7

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Lemma 7.1 | `exists_frozen_linear_solution_of_framework` | `LocalExistence/Linear/FrozenFramework.lean` |
| Lemma 7.1, Gårding bound | `frozen_garding` | `LocalExistence/Linear/FrozenFramework.lean` |
| Lemma 7.1, nonnegativity | `ae_nonnegative_of_negative_part_energy` | `LocalExistence/NonNegativity/FrozenSignEnergy.lean` |
| Thm 7.1, difference estimate (7.21)–(7.25) | `exists_frozen_difference_contraction` | `LocalExistence/Iteration/Estimate.lean` |
| Thm 7.1, limit in the solution class | `exists_localSolution_of_frozen_cauchy` | `LocalExistence/Iteration/Solution.lean` |
| Thm 7.1, uniform constants | `localWellPosedness_uniformWithMargin` | `Main/LocalTheorem.lean` |

### Revisions of the paper

| Item | Change | Lean declaration | File |
| --- | --- | --- | --- |
| R1 | Prop 2.2 for `σ ∈ [−s, s]` (He 2018, Thm 1.1); every use in the paper has this range | `exists_weakCollision_weighted_extension` | `Preliminaries/CollisionUpper.lean` |
| R2 | proof of Prop 4.5 cites Prop 4.3, not "Corollary 4.3" | `spectrum_phaseSemigroup_generator_inter_subset` | `Supplementary/Spectral/EssentialSpectrum.lean` |
| R3 | Thm 4.2 without the eigenpair claim; gap and decay from DMS | `exists_spectrum_phaseSemigroup_generator` | `Supplementary/Spectral/GeneratorModes.lean` |
| R3 | decay in the Gaussian space | `exists_phaseSemigroup_decay` | `Spectral/DMS/GaussianDecay.lean` |
| I3 | constraints `∫∫ f (1, v, \|v\|²) = 0` in (1.7) and Thm 1.2 | `RealPhaseSobolev.HasZeroHydroMoments` | `Main/GlobalStatement.lean` |
| I3 | `π` with orthonormal collision invariants | `phaseMacroProj` | `Spectral/PhaseMacroProjection.lean` |
| I3 | weighted `π` in Thm 4.4 and Cor 4.2 | `weightedPhaseMacroProj` | `Supplementary/Spectral/WeightedMacroProjection.lean` |

### Route deviations

| Deviation | Lean declaration | File |
| --- | --- | --- |
| Continuous collision pairings on the weighted spaces, extended from the Schwartz core | `exists_continuous_collision_coercive` | `Energy/ContinuousCoercivity.lean` |
| Lemma 7.1 from the linear evolution framework (Theorem 4 of the framework), in place of Galerkin, Hahn–Banach and the vanishing-viscosity limit | `LinearEvolutionData.exists_weak_solution` | `Toolkit/PDE/LinearEvolution/Duality/Limit.lean` (library) |
| the frozen source for the framework | `exists_frozen_source` | `LocalExistence/Linear/FrozenFramework.lean` |
| Main statements use the paper's weak formulation (`IsRealLocalSolution.weak`) | `IsPaperWeakSolution` | `Spaces/PaperWeakForm/Basic.lean` |
| Contraction in the zeroth spatial component at weight `k − 4m₀`, then lift, in place of all components at `l' = l − 2` | `exists_frozen_difference_contraction` | `LocalExistence/Iteration/Estimate.lean` |
| Thm 1.2 by DMS decay and splitting, in place of §5 | `globalStabilityDecay_of_finiteHorizonSplitting` | `GlobalExistence/Bootstrap/Continuation.lean` |
| the Gaussian part: Volterra equation on the DMS modes | `exists_gaussianSpatialVolterra` | `GlobalExistence/Gaussian/Construction.lean` |
| the splitting `f = f₁ + f₂` with (S1) | `exists_gaussian_polynomial_splitting` | `GlobalExistence/Polynomial/SplittingWeakEquation.lean` |
| the polynomial part by the framework (E1), Gårding bound | `exists_framework_forwardGarding` | `GlobalExistence/Polynomial/Forward/ForwardProblem.lean` |
| the three framework hypotheses and their constants | `exists_framework_hypotheses` | `GlobalExistence/Polynomial/Profiles/Constants.lean` |
| mixed source | `exists_frameworkMixedSource_constants`, `exists_mixed_force_clause` | `GlobalExistence/Polynomial/Profiles/MixedSource.lean` |
| forward record | `exists_frameworkForwardRecord_constants` | `GlobalExistence/Polynomial/Profiles/Record.lean` |
| profile identification | `exists_frameworkProfileIdentification_radius` | `GlobalExistence/Polynomial/Profiles/LowerTests.lean` |
| The proofs work with the mode-wise weak formulation (`IsWeakSolution`, Fourier moments against Schwartz velocity tests); the main statements use the paper form, and the two agree above weight `9/2` | `isWeakSolution_iff_isPaperWeakSolution`, `isRealLocalSolution_iff` | `Spaces/PaperWeakForm/EquivalenceProof.lean`, `Main/RealLocalSolution.lean` |
| f₂ is constructed as a mild (Volterra) solution and its energy comes from the abstract mild energy identity (the framework is on real Hilbert spaces, the Gaussian spaces are complex) | `C0Semigroup.exists_feedbackVolterra` | `Toolkit/FunctionalAnalysis/Semigroup/CauchyProblem/BoundedFeedback.lean` (library) |

Other deviations: uniqueness in Theorems 1.1 and 1.2 is stated in the solution class of
Theorem 1.1; the polynomial norm in Theorem 1.2 is the `Y_l` norm of `F − µ`; the time and local
bounds are uniform over the initial ball.

The statement log is `LOCAL-STATEMENTS.tsv`. The refactor record (2026-12) is
`../../../Design-Note/AMSY-Hk/REFACTOR-LOG.md`; the README before the refactor is kept as
`../../../Design-Note/AMSY-Hk/README-before-refactor.md`.
