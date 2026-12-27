# Heartbeat limits added during the v4.36 migration

The v4.36 migration had added 29 `set_option maxHeartbeats N in` lines: 28 new ones, plus one raise of an existing limit (`Prop95`, 400000 → 509649). All 29 are now removed. Every affected declaration elaborates at Lean's default limit of 200000.

- No theorem statement, name or attribute changed.
- No `sorry`, `admit` or `axiom` was added.
- The only new declaration is the private helper `angularTruncation_ang_congr` in `TestComparison.lean`.
- Each edited file was checked with `lake env lean`.
- The full-build result is recorded at the end of this file.

After round 1, the library still had 85 heartbeat options inherited from the original source. Rounds 2 and 3 (below) reduced them to **1**: `decomp_PB_aux` in `Euler/Compressible/Implosion/Linearized.lean`, lowered from 1,000,000 to 770,000.

There are no "could not remove" cases to record.

## What was actually slow

None of these proofs needed more work. In nearly every case, one elaboration step tried a unification that failed expensively, unfolding `MemLp`, `eLpNorm`, `ContinuousOn`, `𝓝`, Bochner integrals or Haar measure for several seconds up to a minute, before succeeding another way. The fixes give Lean the missing information up front.

| Pattern | Typical trigger in v4.36 | Fix |
| --- | --- | --- |
| Pi form versus lambda form | `ContinuousOn.mul`, `.pow`, `.sub`, `.neg` now give `f * g` or `f ^ n` while the goal is `fun x => f x * g x` | Use `.fun_mul`, `.fun_pow`, `.fun_sub`, `.fun_neg` |
| Unsolved scalar field | `.inner` passed straight into `integrableOn_*` or `intervalIntegrable` while `𝕜` is still a metavariable | `(𝕜 := ℝ)`, or a typed `have hc : ContinuousOn (fun t => ⟪…⟫) s` |
| Higher-order unification of an omitted argument | `_` or an implicit function argument such as `?C`, `?H p.1`, `?G' ?p₀ V` or `?f 0` matched against a big term | Pass it by name, e.g. `(H := fun t y => …)`, `(f := fun t => …)` |
| Expected type pushed into a lemma | `refine foo …` or `exact (a.trans b)` unifying through `eLpNorm` or integrals | Give the intermediate a typed `have`, then `exact` it; `(e :)` to elaborate without the expected type |
| Kernel defeq | `rfl` between structures whose fields are real powers (`min`/`rpow`) | Prove the equation by `simp only [definition, h]` |
| Heavy tactics | `set` rewriting every large hypothesis; `nlinarith` or `congr 1` on large sums | `let`; explicit products plus `linarith`; `congrArg (fun t => c * t)` |

## Per declaration

Counts are from Mathlib's `#count_heartbeats in` unless marked "not measured". "Old limit" is the migration's limit.

| File (under `PDEResLib/`) | Declaration | Old limit | Now | Fix |
| --- | --- | --- | --- | --- |
| `KineticTheory/Implosion/CrossTerms/Split.lean` | `gaussB_projMicro` | 2,985,200 | ~0.3 s | Explicit bound function in `MacroTr.En_le_of_bdd` |
| `KineticTheory/Implosion/Bootstrap/Prop95/Prop95.lean` | `prop95_on_bs` | 509,649 (original 400,000) | 119,877 | `let` instead of `set` |
| `KineticTheory/Implosion/EnergyIdentity.lean` | `hasDerivAt_XnInner_even` | 453,051 | 63,601 | Elaborate `continuous_qf.comp …` without expected type |
| `KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/NearVelocity/TestComparison.lean` | `exists_lintegral_near_testDifference_le` | 1,608,350 | not measured; kernel check 73 s → negligible | Helper `angularTruncation_ang_congr` replaces two kernel `rfl`s |
| `KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/Decompositions/FrequencyDecomposition.lean` | `integrable_fourierCollisionDensity` | 1,519,610 | not measured; slowest step < 0.5 s | `Integrable.comp_sub_left`, `integral_sub_left_eq_self` |
| `KineticTheory/Boltzmann/NonCutoff/NonIsotropicNorm/Maxwellian/MaxwellianBackground.lean` | `HasAngularTailBound.exists_lintegral_fourier_le_collisionDifferenceEnergy_add_sq` | 902,478 | not measured; file checks in 18 s | Typed haves for the complex embedding and Fourier continuity |
| `FluidEquations/Euler/Compressible/Implosion/LinearStability/Coercivity/InterpB.lean` | `level_gradSq` | 1,518,508 | 5,822 | `congrArg` instead of `congr 1` |
| `FluidEquations/Euler/Compressible/Implosion/LinearStability/Coercivity/PrincipalPart.lean` | `top_principal_le` | 318,288 | 31,087 | Typed `h1`, `clear_value`, `linarith` instead of `nlinarith` |
| `ConvexIntegration/Operators/AntidivergenceParam.lean` | `contDiff_bilinearAntidiv_param` | 901,468 | 1,088 | Explicit `(H := …)` |
| `EllipticRegularity/Elliptic/Energy/Euclidean/Sobolev.lean` | `exists_lintegral_max_sub_rpow_le_of_memWkp` | 742,425 | 38,229 | Explicit implicit arguments for `hSob` |
| `EllipticRegularity/Elliptic/Viscosity/ABP.lean` | `exists_le_of_isPucciSuper_halfspace` | 294,273 | 30,924 | Explicit continuity term; `nlinarith` replaced by product facts and `linarith` |
| `KineticTheory/AveragingLemma/TensorTransport.lean` | `toTemperedDistribution_timeSpaceTest_apply` | 249,736 | 97,240 | `.memLp 2 volume` written out |
| same | `isWeakWholeSpaceTransport_of_integral_eq` | 246,082 | 87,865 | same |
| `KineticTheory/Calculus/PhaseSpace/Moments.lean` | `hasFDerivAt_moment_of_contDiff` | 327,100 | 17,004 | Explicit `(G' := …) (p₀ := …)` |
| same | `LocDom.hasFDerivAt_momD` | 350,606 | 30,093 | Explicit integrand, typed `have` |
| `KineticTheory/Landau/Conservation.lean` | `diffMatrix_eq_diffCLM` | 561,378 | 16,175 | Explicit bilinear map `ContinuousLinearMap.lsmul ℝ ℝ` |
| `Toolkit/FunctionSpaces/TimeDependent/LionsMagenes.lean` | `norm_sq_ι_sub_eq_integral` | 357,734 | 4,653 | Typed `ContinuousOn` have |
| `Toolkit/PDE/LinearEvolution/MildEnergy.lean` | `tested_primitive_smooth` | 710,066 | 13,847 | Typed `ContinuousOn` haves for the inner products |
| `Toolkit/Calculus/DivergenceTheorem/Library/DivergenceTheoremApparatus.lean` | `fderiv_slice` | 301,877 | 4,289 | `(f := fun t => …)` in `comp_hasDerivAt` |
| same | `fderiv_shear_horizontal` | 487,800 | 28,671 | same |
| `Toolkit/Calculus/DivergenceTheorem/Library/DivergenceTheorem.lean` | `divergence_theorem_vector_field_of_continuousOn_of_strip` | 400,286 | 38,639 | `.inner (𝕜 := ℝ)` |
| `Toolkit/FunctionSpaces/Sobolev/Calculus/Approximation/Density.lean` | `MemWkp.exists_testFunction_eLpNorm_sub_le` | 626,240 | 10,216 | Typed `eLpNorm_add_le` have |
| `Toolkit/PDE/ClassicalPDE/Elliptic/BoundaryValueProblems/Neumann/NeumannWeakForm.lean` | `integral_boundaryMeasure_mul_inner_gradient_eq` | 297,089 | 2,608 | `(𝕜 := ℝ)`, `fun_` forms |
| `Toolkit/PDE/ClassicalPDE/Parabolic/DirichletDriftUniqueness.lean` | `heat_energy_dissipation_dirichlet_drift` | 309,695 | 5,377 | `fun_` forms |
| `Toolkit/PDE/ClassicalPDE/Parabolic/RobinHeatUniqueness.lean` | `heat_energy_dissipation_robin` | 307,890 | 3,970 | `fun_` forms |
| same | `heat_energy_dissipation_robin_potential` | 310,793 | 6,485 | same |
| same | `heat_energy_dissipation_robin_potential_t` | 312,245 | 7,918 | same |
| `Toolkit/PDE/Continuation/DampedQuadraticExample.lean` | `integral_le_of_isClassicalSegment` | 349,574 | 1,419 | `fun_` forms |
| same | `exists_global_of_norm_le_of_bootstrap` | 359,246 | 10,320 | Typed `ContinuousOn` haves, `fun_` forms |

## Round 2: limits that were already in the original source

After round 1, the library still had 85 heartbeat options (83 `maxHeartbeats`, 2 `synthInstance.maxHeartbeats`) in 52 files, all inherited from the original source. Round 2 left **2**, both lowered; round 3 removed one of them (`decomp_U_aux`).

| Outcome | Count |
| --- | --- |
| Not needed under v4.36: the file checks at the default with the line deleted | 60 lines in 42 files |
| Removed after a proof fix | 23 |
| Lowered | 2 |

### Removed as unneeded

Each of these files was checked with all of its limits stripped, and the edited file is byte-identical to the checked copy. Line counts per file are in parentheses; the paths are under `PDEResLib/`:

`SobolevEmbeddingApparatus` (6), `NonIsotropicEnergyBounds` (5), `NonIsotropicEnergyLower` (3), `MaxwellianBackground` (3), `LinearizedDirichletForm`, `DiscardedPlaneEnergy`, `CollisionDifferenceEnergy`, `WeightedCollision`, `Lemma65` (2 each), and one each in `Torus/Primitive`, `HarnackProof`, `FourierGalerkinTorus/Error`, `WeakSolutionBridge`, `Galerkin/Hyperbolic/SecondOrder/EnergyBound`, `CollisionInvariants`, `BoundedCollisionGain`, `AnnularLowKineticFactor`, `SegmentIntegralBounds`, `CollisionDifferenceMap`, `SmallDisplacementSplit`, `SmallDisplacementTail`, `WeightedCoercivity`, `AxialDifference`, `EnergyVelocityCutoff`, `MaxwellianEnergyComparison`, `NonIsotropicSobolev`, `GroupedWeakForm`, `VelocityAssembly`, `SchwartzVelocityDecomposition`, `SmallOutputBoundedRemainder`, `SoftPotentials`, `Prop95Low`, `TopIBPAlpha`, `Lemma54`, `A2Main`, `B1/EllipticRegularity` (file-wide), `Bessel/Weighted/Real`, `DirichletBoundaryRegularityApparatus`, `SobolevC1Extension`, `TrilinearExtension`, `HeatSolutionPropertyFromPDE` (file-wide), `DifferentiatedBernstein`.

In `SmoothDomains.lean` (6 of 7) and `Elliptic/Library/SobolevSpaces.lean` (5 of 6), most limits were also unneeded.

### Removed after a proof fix

| File | Declaration | Original limit | Now | Fix |
| --- | --- | --- | --- | --- |
| `Toolkit/FunctionSpaces/Sobolev/Library/SmoothDomains.lean` | `eq_zero_on_frontier_of_ae_eq_H1U0` | 4,000,000 | 135,932 | `let` instead of `set`; typed haves; explicit arithmetic instead of `nlinarith` |
| `Toolkit/PDE/ClassicalPDE/Elliptic/Library/SobolevSpaces.lean` | `instInnerProductSpaceH1U0_dual` (instance) | 4,000,000 | 92,608 | Pass `HkU0_riesz`'s arguments explicitly; this avoids a stuck instance search, repeated 8+ times. The elaborated term is unchanged (`pp.explicit` comparison). |
| `EllipticRegularity/Nonlocal/Viscosity/Barrier.lean` | `barrier_key` | 1,000,000 | 110,638 | `linarith` instead of `nlinarith`; term proofs instead of `omega` on a `⌈…⌉₊` variable |
| `KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Extension.lean` | `exists_weakCollision_weighted_extension` | 1,200,000 | 52,117 | `have h := term; obtain … := h` instead of `obtain … := term`, which cost about 80k per call |
| same | `exists_weakCollision_maxwell_extension` | 1,200,000 | 14,835 | same |
| same | `exists_weakCollision_soft_unweighted_extension` | 3,000,000 | 55,737 | same |
| same | `exists_weakCollision_soft_weighted_extension` | 1,200,000 | 52,649 | same |
| `FluidEquations/Euler/Compressible/Implosion/LinearStability/Coercivity/PrincipalPart.lean` | `norm_iteratedFDeriv_matOf_sum_le` | synthInstance 80,000 | default | Explicit type family in `Finset.sum_apply (M := …)` |
| `FluidEquations/Euler/Compressible/Implosion/LinearStability/LaplacianLeibniz.lean` | `norm_iteratedFDeriv_taylorRem` | synthInstance 80,000 | default | `Pi.zero_apply, sub_zero` moved from `rw` to `simp only` |
| `KineticTheory/Implosion/Spaces/ProjMacro.lean` | `SpAux.projMacro_comm_sigma` | 400,000 | 55,302 | Explicit bound proofs for about 29 list indexings `xs[i]'h`; `let` instead of `set`; explicit steps instead of `nlinarith`, `omega` and `congr` |
| `KineticTheory/Implosion/MicroLinear/TransportK.lean` | `transport_term_ge` | 400,000 | 85,438 | Explicit integrands for `integral_split4` |
| `KineticTheory/Landau/Implosion/LocalExistence/Comparison.lean` | `landau_comparison_barrier` | 400,000 | 37,937 | 9 `nlinarith` calls replaced by explicit lemmas and `linarith only` |

### `decomp_U_aux`: removed by splitting (round 3)

`decomp_U_aux` in `FluidEquations/Euler/Compressible/Implosion/Linearized.lean` (originally 1,000,000, then lowered to 400,000) is now proved one coordinate at a time:

- **Coordinate lemmas:** three private lemmas `decomp_U_coord0/1/2` measure 125,598, 119,151 and 119,114 heartbeats.
- **`decomp_U_aux` itself:** now just `ext i; fin_cases i; exacts [...]`, measuring 3,050.
- **Shared proof:** a local tactic macro `decomp_U_coord_tac`, so the proof text is not duplicated.
- **Shared hypotheses:** section `variable`s with `include`, so `decomp_U_aux`'s signature and argument order are unchanged.
- **Verification:** `lake build` passed afterwards (21,630 jobs, 0 errors; log `.lake/migration-v4.36/hb3-full.log`).
- **Backup:** the pre-split file is at `.lake/migration-v4.36/hb3/Linearized.orig.lean`.

### Still raised: could not reach the default

One declaration in `FluidEquations/Euler/Compressible/Implosion/Linearized.lean`, with a measurement comment in the source:

| Declaration | Original | Now | Measured |
| --- | --- | --- | --- |
| `decomp_PB_aux` | 1,000,000 | 770,000 | 640,807 |

- **What is slow:** the proof itself. These are large rational-function identities in `(bg.Cs s X)⁻¹` and `(ρ s X)⁻¹`. Per coordinate or conjunct, `decomp_U_aux` spends about 1.25 s in `simp [...]` and 0.75 s in `field_simp`; `decomp_PB_aux` spends about 2.2 s in `simp`, 3.6 s in `field_simp` and 0.65 s in `ring`. The setup before them is cheap (18k and 24k heartbeats).
- **What was tried:**
  - Clearing the context before `field_simp`: no effect.
  - Generalizing the atoms `Cs s X`, `ρ s X`, `U s X`: about 10% saving.
  - Replacing `simp` with the `simp only` list from `simp?` (about 100 lemmas): 276k and 526k. This was not kept, because both stay above the default and the lemma lists are brittle.
- **Remaining option:** `decomp_U_aux` was split in round 3 (above). The same split would not be enough for `decomp_PB_aux`: each conjunct would still be about 250–275k, so it would need further splitting of the rational identities themselves.
- **Note:** the slow-step measurements above were made for both declarations in round 2.

### Round 2 verification

Ran `lake build` after all round-2 edits, completed 2026-12-11: **Build completed successfully (21630 jobs)**, with 0 errors and object files for all 1,690 modules. Log: `.lake/migration-v4.36/hb2-full.log`.

## Files

- `.lake/migration-v4.36/pre-hb2.patch` is the full diff before round 2; round 1's full build had passed at that point.
- `.lake/migration-v4.36/pre-hb-removal.patch` is the full diff before this cleanup; the full build had passed at that point.
- Profiling copies and logs are in `.lake/migration-v4.36/hb-scratch/`, `hb2-scratch/` and `hb2-triage/`. They are safe to delete.

## Verification

Ran `lake build` after all 29 removals, completed 2026-12-11: **Build completed successfully (21630 jobs)**, with 0 errors and 0 failed modules. Object files exist for all 1,690 library modules. Log: `.lake/migration-v4.36/hb-removal-full.log`.

Some modules show very long wall times in that log (e.g. `Leibniz.Zero`, 3,852 s). The Mac was in idle sleep from 20:51 to 22:10 during the build, so these are not elaboration costs.
