# Supplementary moves, 2026-12-04 (declaration-level split, REFACTOR-ROADMAP §6 / Phase 3)

Closure of `localWellPosedness` and `globalStabilityDecay` computed with the Lean script in
`refactor-baseline/` (`decls.tsv`: every AMSY-Hk constant with its line range and whether the two
theorems use it). Both theorems rebuilt afterwards; `#print axioms`: `propext`, `Classical.choice`,
`Quot.sound` for both.

**Counts.** Before: 88,977 lines (main 86,037, Supplementary 2,940). After: main 70,419 lines
(305 files), Supplementary 20,562 lines (99 files). The total grows by about 2k because each split
file repeats its header (imports, `open`, namespaces, local notation) in its Supplementary copy.

**Rules used** (beyond the roadmap): a declaration moves only if its name appears nowhere in the
remaining main code (comments excluded), because the closure misses names used only in tactics
(`simp [foo]`, `linarith [foo]`); instances never move; `set_option … in`, `variable … in`,
`omit … in` prefixes move with their declaration; local notation, `local instance` and
`attribute [local …]` lines are copied to both sides; files with fewer than 50 unused lines were left
alone (about 2k lines over about 200 files; to be removed by the refactor phases that rewrite them).

**Frozen (do not compile; never built before the split either — unfinished files of the abandoned
projected f₁ chain, no importer):** `Supplementary/ProjectedPolynomial/GlobalPolynomialDualForce.lean`, `Supplementary/ProjectedPolynomial/GlobalPolynomialViscousTrace.lean`, `Supplementary/ProjectedPolynomial/GlobalPolynomialCompactness.lean`.

## Whole files moved (Phase A)

| Old | New |
|---|---|
| `Coercivity/WeightedCoercivity.lean` | `Supplementary/Energy/WeightedCoercivity.lean` |
| `Energy/Regularization.lean` | `Supplementary/Energy/Regularization.lean` |
| `Existence/GlobalCutoffComparison.lean` | `Supplementary/Existence/GlobalCutoffComparison.lean` |
| `Existence/GlobalGaussianDampedMild.lean` | `Supplementary/Existence/GlobalGaussianDampedMild.lean` |
| `Existence/GlobalGaussianDampedSpatial.lean` | `Supplementary/Existence/GlobalGaussianDampedSpatial.lean` |
| `Existence/GlobalGaussianDamping.lean` | `Supplementary/Existence/GlobalGaussianDamping.lean` |
| `Existence/GlobalGaussianKernel.lean` | `Supplementary/Existence/GlobalGaussianKernel.lean` |
| `Existence/GlobalGaussianPart.lean` | `Supplementary/Existence/GlobalGaussianPart.lean` |
| `Existence/GlobalPolynomialAdjoint.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialAdjoint.lean` |
| `Existence/GlobalPolynomialCoercivity.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialCoercivity.lean` |
| `Existence/GlobalPolynomialCompactness.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialCompactness.lean` |
| `Existence/GlobalPolynomialComplexTests.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialComplexTests.lean` |
| `Existence/GlobalPolynomialDerivative.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialDerivative.lean` |
| `Existence/GlobalPolynomialDifference.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialDifference.lean` |
| `Existence/GlobalPolynomialDualForce.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialDualForce.lean` |
| `Existence/GlobalPolynomialEquation.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialEquation.lean` |
| `Existence/GlobalPolynomialForceForm.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialForceForm.lean` |
| `Existence/GlobalPolynomialForward.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialForward.lean` |
| `Existence/GlobalPolynomialForwardBound.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialForwardBound.lean` |
| `Existence/GlobalPolynomialForwardTime.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialForwardTime.lean` |
| `Existence/GlobalPolynomialMixedTest.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialMixedTest.lean` |
| `Existence/GlobalPolynomialRHSIntegrable.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialRHSIntegrable.lean` |
| `Existence/GlobalPolynomialSeparatedTrace.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialSeparatedTrace.lean` |
| `Existence/GlobalPolynomialSource.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialSource.lean` |
| `Existence/GlobalPolynomialTestCore.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialTestCore.lean` |
| `Existence/GlobalPolynomialTrace.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialTrace.lean` |
| `Existence/GlobalPolynomialViscous.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialViscous.lean` |
| `Existence/GlobalPolynomialViscousTrace.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialViscousTrace.lean` |
| `Existence/GlobalProjectedDamping.lean` | `Supplementary/ProjectedPolynomial/GlobalProjectedDamping.lean` |
| `Existence/GlobalSmallness.lean` | `Supplementary/Existence/GlobalSmallness.lean` |
| `Existence/GlobalSplittingGaussianBound.lean` | `Supplementary/Existence/GlobalSplittingGaussianBound.lean` |
| `Existence/GlobalWeightedEnergy.lean` | `Supplementary/Existence/GlobalWeightedEnergy.lean` |
| `Existence/GlobalWeightedLimit.lean` | `Supplementary/Existence/GlobalWeightedLimit.lean` |
| `Existence/RealOperators.lean` | `Supplementary/Existence/RealOperators.lean` |
| `LinearInstance/GaussianProfiles.lean` | `Supplementary/LinearInstance/GaussianProfiles.lean` |
| `Spectral/DMS/GeneratorModes.lean` | `Supplementary/Spectral/GeneratorModes.lean` |
| `Spectral/EnlargedOperator.lean` | `Supplementary/Spectral/EnlargedOperator.lean` |
| `Spectral/GaussianSpectrum/Eigenbasis.lean` | `Supplementary/Spectral/GaussianSpectrum/Eigenbasis.lean` |
| `Spectral/GaussianSpectrum/FormUpperBound.lean` | `Supplementary/Spectral/GaussianSpectrum/FormUpperBound.lean` |
| `Spectral/GaussianSpectrum/RelativeCompactness.lean` | `Supplementary/Spectral/GaussianSpectrum/RelativeCompactness.lean` |
| `Spectral/GaussianSpectrum/SpatialRegularity.lean` | `Supplementary/Spectral/GaussianSpectrum/SpatialRegularity.lean` |
| `Spectral/GaussianSpectrum/Viscosity.lean` | `Supplementary/Spectral/GaussianSpectrum/Viscosity.lean` |
| `Spectral/GaussianSpectrum/Weyl.lean` | `Supplementary/Spectral/GaussianSpectrum/Weyl.lean` |
| `Spectral/WeightedDissipation/CollisionIntegrals.lean` | `Supplementary/Spectral/WeightedDissipation/CollisionIntegrals.lean` |
| `Spectral/WeightedDissipation/TailError.lean` | `Supplementary/Spectral/WeightedDissipation/TailError.lean` |
| `Spectral/WeightedDissipation/TailIdentities.lean` | `Supplementary/Spectral/WeightedDissipation/TailIdentities.lean` |
| `Spectral/WeightedDissipation/TailWeighted.lean` | `Supplementary/Spectral/WeightedDissipation/TailWeighted.lean` |
| `Spectral/WeightedDissipation/WeightDifference.lean` | `Supplementary/Spectral/WeightedDissipation/WeightDifference.lean` |
| `UpperBounds/MaxwellianExtension.lean` | `Supplementary/UpperBounds/MaxwellianExtension.lean` |

## Declarations moved out of mixed files (Phase B)

| Main file (kept) | Supplementary file | Lines | Declarations |
|---|---|---|---|
| `Coercivity/WeightedCutoffDissipation.lean` | `Supplementary/Coercivity/WeightedCutoffDissipation.lean` | 268 | `commutatorAngularMoment_cutoff_le`, `integral_le_of_submeasure`, `exists_cutoff_odd_diagonal_le`, `tendsto_cutoff_weighted_self_atBot_of_infinite_energy`, `tendsto_cutoff_extendedWeightedSelfCollision_of_nonneg`, `tendsto_cutoff_extendedWeightedSelfCollision_maxwellian_add` |
| `Coercivity/WeightedMoment.lean` | `Supplementary/Coercivity/WeightedMoment.lean` | 215 | `weighted_collision_mul_sub_le_square_add`, `integrable_weighted_schwartz_sq`, `cutoff_weighted_self_eq_integral_square_sub_add`, `cutoff_weighted_self_le_integral_square_add`, `cutoff_weighted_self_eq_moment_sub_add`, `weak_weighted_self_le_moment_add_cosine_commutator`, `exists_neg_angularCosineLoss_mul_kinetic_le_of_measurable`, `exists_neg_angularCosineLoss_mul_kinetic_le` |
| `Coercivity/WeightedPairing.lean` | `Supplementary/Coercivity/WeightedPairing.lean` | 161 | `cutoff_weighted_self_eq_cancelled_terms`, `tendsto_cutoff_weighted_self_maxwellian_add_of_energy`, `integrable_collisionDifference_sq_angularTruncation_of_moments`, `tendsto_cutoff_collisionDifferenceEnergyWith_toReal_atTop_of_moments` |
| `Coercivity/WeightedSobolev.lean` | `Supplementary/Coercivity/WeightedSobolev.lean` | 57 | `exists_extendedWeightedSelfCollision_coercive_fracDiff`, `exists_extendedWeightedSelfCollision_coercive` |
| `Energy/CollisionProfiles.lean` | `Supplementary/Energy/CollisionProfiles.lean` | 18 | `integral_adjoint_diagonal_errors_le` |
| `Energy/VelocityDissipation.lean` | `Supplementary/Energy/VelocityDissipation.lean` | 201 | `exists_diagonal_velocity_dissipation`, `frozen_Maxwellian_continuous_le`, `exists_frozen_velocity_dissipation_continuous` |
| `Energy/WeakTimeEnergy.lean` | `Supplementary/Energy/WeakTimeEnergy.lean` | 79 | `weightedJetGelfand`, `weightedJetGelfand_memW_of_dense_tests`, `weightedJetGelfand_energy`, `weightedJetGelfand_energy_bound` |
| `Existence/AdjointCollisionForm.lean` | `Supplementary/Existence/AdjointCollisionForm.lean` | 125 | `exists_adjoint_weak_collision_diagonal_le`, `finite_adjoint_collision_split`, `integral_finite_adjoint_collision_split`, `exists_sum_finite_adjoint_commutator_le` |
| `Existence/AdjointTestModes.lean` | `Supplementary/Existence/AdjointTestModes.lean` | 16 | `sum_modulated_weightedAdjointModeTest` |
| `Existence/AdjointTestSpace.lean` | `Supplementary/Existence/AdjointTestSpace.lean` | 50 | `ae_Icc_of_ae_Ioo`, `HasEnergyBound`, `exists_adjoint_testSpace_energy_bound` |
| `Existence/GlobalEnergyClosure.lean` | `Supplementary/Existence/GlobalEnergyClosure.lean` | 42 | `energy_le_two_initial_of_cubic_bound`, `splitting_weighted_partner_le` |
| `Existence/GlobalPolynomialLowerEnergy.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialLowerEnergy.lean` | 84 | `polynomialLowerCorrection_apply`, `homogeneous_difference_diagonal_le`, `ae_zero_of_collision_diagonal` |
| `Existence/GlobalPolynomialLowerTrace.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialLowerTrace.lean` | 210 | `polynomialLower_phase_pivot`, `lowerPolynomial_real_test`, `polynomialLower_physical_test`, `integrate_homogeneous_phase_test`, `homogeneous_polynomial_residual_integral`, `polynomialLowerDifferenceMemW_of_weakEquation` |
| `Existence/GlobalPolynomialUniqueness.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialUniqueness.lean` | 93 | `ae_zero_of_polynomial_difference_energy`, `PolynomialLowerDifferenceMemW`, `ae_polynomial_difference_eq_zero_of_pivot`, `ae_polynomial_difference_eq_zero_of_diagonal` |
| `Existence/GlobalPolynomialWeakForm.lean` | `Supplementary/ProjectedPolynomial/GlobalPolynomialWeakForm.lean` | 138 | `polynomialPhaseCorrection_re`, `sub_same_data`, `polynomial_test_eq_of_viscous_weakTendsto`, `polynomialWeakEquation_of_projected_weak_limit` |
| `Existence/NonNegativity.lean` | `Supplementary/Existence/NonNegativity.lean` | 130 | `hasDerivAt_negativePartEnergy`, `integral_negativePartEnergy_derivative`, `mul_sub_weighted_min_le`, `integral_collision_negPart_le`, `ae_nonnegative_of_weakTendsto`, `weighted_negativePart_profiles_le`, `tendsto_bilinear_signedNegativePart`, `tendsto_integral_negativePart_dual_pairing` |
| `Existence/PhaseSignPivot.lean` | `Supplementary/Existence/PhaseSignPivot.lean` | 35 | `phaseSignGelfand_negativePart`, `phaseSignGelfand_ae_nonnegative` |
| `Existence/ViscousExistence.lean` | `Supplementary/Existence/ViscousExistence.lean` | 124 | `l2_norm`, `l2_norm_nonneg`, `exists_viscous_transposition_solution`, `inclusion_of_viscous`, `exists_viscous_frozen_weak_solution` |
| `LinearInstance/ForwardSolution.lean` | `Supplementary/LinearInstance/ForwardSolution.lean` | 251 | `exp_time_mul_exp_neg`, `attenuated_test_mem`, `deriv_attenuated_test`, `forward_weakEquation_of_exponential_solution`, `forward_exponential_solution_of_weakEquation`, `exists_forward_solution_with_weighted_energy`, `exists_forward_solution_of_integral_budgets`, `forward_mixed_source_integral_bound`, `forward_energy_of_weakSolution` |
| `LinearInstance/ProfileIdentification.lean` | `Supplementary/LinearInstance/ProfileIdentification.lean` | 48 | `garding_values_from_physical`, `forwardGarding_eq_on_lift_of_physical_fields` |
| `Spaces/RealStructure.lean` | `Supplementary/Spaces/RealStructure.lean` | 64 | `phaseConjugation_commute`, `ae_isReal_map_of_isConjSymmetricFamily`, `im_inner_eq_neg_re_inner_smul`, `inner_map_map_of_conjugateLinear`, `im_inner_eq_zero_of_conjugateLinear`, `inner_eq_ofReal_re_of_ae_isReal`, `inner_eq_ofReal_re` |
| `Spectral/CutoffIdentity.lean` | `Supplementary/Spectral/CutoffIdentity.lean` | 70 | `inner_coreCollisionDifferenceOp`, `integral_collisionMeasure_eq_cutoffKernel_add`, `inner_gaussianDissipativePart` |
| `Spectral/DMS/GaussianDecay.lean` | `Supplementary/Spectral/GaussianDecay.lean` | 77 | `torusModeCoeff_generator`, `norm_diffQuot_le`, `mem_generator_domain_of_forall` |
| `Spectral/FormOperator.lean` | `Supplementary/Spectral/FormOperator.lean` | 93 | `inner_adjointCompSelf_self`, `isFormalAdjoint_adjointCompSelf`, `eq_zero_of_add_adjointCompSelf`, `dense_adjointCompSelf_domain`, `isSelfAdjoint_adjointCompSelf`, `re_inner_adjointCompSelf_nonneg`, `adjoint_neg`, `isSelfAdjoint_neg` |
| `Spectral/GaussianSpectrum/Dissipation.lean` | `Supplementary/Spectral/GaussianSpectrum/Dissipation.lean` | 110 | `neg_re_inner_gaussianDissipativePart`, `exists_coercive_gaussianDissipativePart` |
| `Spectral/GaussianSpectrum/GrazingDissipation.lean` | `Supplementary/Spectral/GaussianSpectrum/GrazingDissipation.lean` | 68 | `narrowGaussian_le_mul_stdMaxwellian`, `exists_lemma23` |
| `Spectral/GaussianSpectrum/SourceRepresentation.lean` | `Supplementary/Spectral/GaussianSpectrum/SourceRepresentation.lean` | 327 | `sobolevData`, `sobolevData_none`, `sobolevData_some`, `norm_sobolevData_sq`, `exists_eq_inner_add_sum_inner_lineDeriv`, `cutoff_eq_zero_of_lt`, `cutoffSchwartz`, `cutoffSchwartz_apply`, `cutoffL2_toLp`, `norm_fderiv_le_sum`, `lintegral_enorm_sq_toLp`, `exists_complexDirichletForm_cutoffSchwartz_le`, `inner_cutoffL2_left`, `transport_inner_eq`, `source_bound`, `exists_isStationaryDivSourceTransportMode_cutoffL2` |
| `Spectral/LinearizedGap.lean` | `Supplementary/Spectral/LinearizedGap.lean` | 79 | `exists_spectralGap`, `macroSubspace_le_linearizedOperator_domain`, `linearizedOperator_eq_zero_iff` |
| `Spectral/LinearizedOperator.lean` | `Supplementary/Spectral/LinearizedOperator.lean` | 38 | `isSelfAdjoint_linearizedOperator`, `re_inner_linearizedOperator_self`, `re_inner_linearizedOperator_self_nonpos`, `inner_linearizedOperator_comm` |
| `Spectral/PhaseMacroProjection.lean` | `Supplementary/Spectral/PhaseMacroProjection.lean` | 120 | `semigroup_comp_eq_of_generator_eq_zero`, `comp_semigroup_eq_of_generator_eq_zero`, `torusModeCoeff_zero_phaseConstEmbedding`, `inner_phaseMacroBasis`, `orthonormal_phaseMacroBasis`, `phaseMacroSubspace_eq_map`, `mem_phaseMacroSubspace_iff`, `phaseMacroProj_mem`, `phaseMacroProj_eq_zero_iff`, `torusModeCoeff_sub_phaseMacroProj`, `inner_sub_phaseMacroProj_eq_zero`, `phaseMacroProj_eq_starProjection`, `phaseMacroProj_comp_self`, `phaseMacroProj_eq_self_iff`, `isExtensionAlong_phaseMacroProj`, `semigroup_comp_phaseMacroProj`, `phaseMacroProj_comp_semigroup`, `exists_linearizedOperator_eq_zero`, `macroProjL2_linearizedOperator`, `isExtensionAlong_macroProjL2_linearizedOperator` |
| `Spectral/WeightedEmbedding.lean` | `Supplementary/Spectral/WeightedEmbedding.lean` | 179 | `compLpL_injective`, `denseRange_compLpL`, `compLpL_comp`, `norm_mulL2CLM_le`, `mulL2_injective`, `denseRange_mulL2`, `gaussianWeightSymbol_pos`, `gaussianEmbedding_injective`, `denseRange_gaussianEmbedding`, `norm_weightedToL2_le`, `weightedToL2_comp_gaussianEmbedding`, `weightedBoundedPart`, `weightedBoundedPart_comp_gaussianEmbedding`, `norm_weightedBoundedPart_le`, `gaussianPhaseEmbedding_injective`, `denseRange_gaussianPhaseEmbedding`, `weightedPhaseBoundedPart`, `gaussianPhaseBoundedPart`, `weightedPhaseBoundedPart_comp_gaussianPhaseEmbedding`, `norm_weightedPhaseBoundedPart_le` |
| `Spectral/WeightedMacroProjection.lean` | `Supplementary/Spectral/WeightedMacroProjection.lean` | 160 | `weightedMacroCoeff_apply`, `weightedPhaseMacroProj`, `weightedPhaseMacroProj_apply`, `weightedMacroPart_mem`, `phaseMacroProj_comp_weightedMacroPart`, `weightedPhaseMacroProj_comp_gaussianPhaseEmbedding`, `weightedPhaseMacroProj_comp_self`, `norm_weightedMacroPart_le`, `norm_weightedPhaseMacroProj_le`, `semigroup_comp_weightedPhaseMacroProj`, `weightedPhaseMacroProj_comp_semigroup`, `exists_generator_weightedPhaseMacroProj_eq_zero`, `weightedPhaseMacroProj_generator`, `isExtensionAlong_weightedPhaseMacroProj`, `norm_semigroup_sub_weightedPhaseMacroProj_le`, `norm_semigroup_sub_weightedPhaseMacroProj_le_of_enlargement` |
| `UpperBounds/CommutatorCutoff.lean` | `Supplementary/UpperBounds/CommutatorCutoff.lean` | 70 | `weightCommutatorIntegrand`, `exists_lintegral_mild_weight_commutator_le` |
| `UpperBounds/CommutatorEnergy.lean` | `Supplementary/UpperBounds/CommutatorEnergy.lean` | 109 | `abs_odd_diagonal_commutator_le`, `lintegral_odd_diagonal_commutator_le`, `abs_integral_odd_diagonal_commutator_le`, `exists_enorm_weight_commutator_energy_le` |
| `UpperBounds/CommutatorExtension.lean` | `Supplementary/UpperBounds/CommutatorExtension.lean` | 131 | `exists_enorm_integral_mild_odd_commutator_le`, `weak_weight_commutator_eq_integral_mild`, `weightedLpSchwartz_eq`, `weightedIntersectionSchwartz_eq`, `enorm_weightedLpIntersectionOfMemLp`, `exists_strong_weight_commutator_extension` |
| `UpperBounds/SpatialCollision.lean` | `Supplementary/UpperBounds/SpatialCollision.lean` | 41 | `finiteWeightedSpatialCommutator_eq_symbol` |
| `UpperBounds/SpatialCollisionJetExtension.lean` | `Supplementary/UpperBounds/SpatialCollisionJetExtension.lean` | 20 | `spatial_collision_weight_of_contraction_range`, `spatial_collision_weight_of_energy_range` |
