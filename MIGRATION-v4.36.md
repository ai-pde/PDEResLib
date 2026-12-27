# PDEResLib migration to Lean and Mathlib v4.36.0

## Starting point

- Experimental clone on local `main` at `a0a849d3ed170f556521e7d293d301fc1216fc84`. The root toolchain, Lake configuration, and manifest already contain the user's v4.36.0 updates. The remote push URL is disabled.
- Scanned all 1,689 Lean source files, excluding comments and strings. One existing incomplete proof appears in `deltaW_inner_k_pos` in `PDEResLib/KineticTheory/Landau/Implosion/LocalExistence/Lemma104.lean:347`. The scan found zero `admit`, explicit `sorryAx` references, or source axiom declarations.
- `lake build --no-build Mathlib` succeeded before the migration with 18,249 jobs up to date.

## Dependency order

- The internal import graph has 1,689 modules, 4,701 import edges, 136 modules with no internal imports, and a longest chain with 62 edges. It has 507 direct Mathlib entry points and one direct Lean entry point.
- Build the current library once to identify primary errors. Fix affected imports and foundational proofs first, then build their immediate dependents and work up the graph. A skipped target and an import error caused by a failed prerequisite do not count as separate proof failures.
- Verify targeted repairs with Lake, followed by one complete default-target build. Compare every changed declaration against the starting revision, repeat the incomplete-proof scan, check the dependency artifact inventory, and review the full Git diff.

## Initial build

- All 507 directly imported Mathlib targets and the full Mathlib target passed the no-build preflight in 18,249 jobs. The initial default-target build failed with 196 source diagnostics in 46 modules. Many downstream targets could only run their import checks because dependency outputs were missing. The initial log and the dependency graph are under `.lake/migration-v4.36/`.
- The first primary failures include the Sobolev `Lp` core, the torus Sobolev instances, slab Poincaré, radial integrals, Pucci operators, the convex-integration torus, and elliptic geometry. The missing module outputs block their downstream importers.
- Saved the initial sizes, modification times, inodes, and change times of 137,105 dependency build files, along with the status and revision of nine clean dependency checkouts and hashes of the root and blueprint Lake configuration files.

## Files modified and API changes

- `MIGRATION-v4.36.md` records the baseline and migration progress.
- `PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean` adds the pre-v4.36 integral formula and proves that it agrees with Mathlib's current `eLpNorm` on a.e. strongly measurable functions. The [v4.33.0-rc1 definition](https://raw.githubusercontent.com/leanprover-community/mathlib4/v4.33.0-rc1/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean) applies to arbitrary functions. The v4.36.0 definition returns infinity outside the a.e. strongly measurable case. Mathlib's `MemLp` now expresses finiteness directly, so patterns for the former conjunction must use the named measurability and finiteness lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean` uses the integral formula to preserve estimates that quantify over arbitrary functions. Proofs with a.e. strong measurability use the v4.36.0 API.
- The module instances in `Toolkit/FunctionSpaces/Sobolev/{Torus/Basic,Bessel/Space,Bessel/Weighted/Space}.lean` transport the existing operations through an additive equivalence as required by `AddEquiv.module`.
- `Toolkit/ODE/CaratheodoryLpExistence.lean` uses `MemLp.fun_mul` with arguments in product order.
- `Toolkit/FunctionalAnalysis/Operators/StrongConvergence.lean` uses the new positions of the bounded-norm and equicontinuity propositions in `NormedSpace.equicontinuous_tfae`.
- `EllipticRegularity/Elliptic/Viscosity/Pucci.lean` adds imports for real star-order and pointwise set operations. `EllipticRegularity/Geometry.lean` supplies the a.e. measurability proofs now required by `Measure.map_smul`.
- `ConvexIntegration/Torus/Basic.lean` updates the namespace and a.e. measurability argument for the quasi-measure-preserving dilation, and marks the same lattice definition noncomputable.

- `Toolkit/FunctionSpaces/TimeDependent/JointLp.lean`, `Toolkit/MeasureTheory/Lp/LpTensorProduct.lean`, `Toolkit/FunctionSpaces/BMO/Basic.lean`, `Toolkit/PDE/ClassicalPDE/Elliptic/Library/SobolevSpaces.lean`, and `KineticTheory/WeakSolutions/SliceEmbedding.lean` adapt (L^p) proofs to the current membership and lower-integral APIs.
- `Toolkit/FunctionSpaces/Sobolev/Bessel/Fourier.lean` and `Toolkit/MeasureTheory/Integrals/RadialIntegrals.lean` preserve the integral formula for estimates on arbitrary functions and supply measurability in estimates where it was already derivable.
- Other first-round proof repairs use `Finset.prod_le_prod₀` and `Finset.prod_le_one₀` for nonnegative real products, pass explicit functions to `ProbabilityMeasure.map`, select the pointwise set-operation scope, or make the types of sets and functions explicit for Lean's elaborator. Review the full list with `git diff --name-only`.

## Incremental verification

- The extended seminorm compatibility module, Sobolev `Basic.Lp`, torus Sobolev `Basic`, and `CaratheodoryLpExistence` passed a targeted Lake build with 6,189 jobs.

- A subsequent incremental build verified most of the first-round repairs. The next targeted build verified ABP, BMO and classical Sobolev spaces. Joint `Lp` and real tempered distributions passed during the following dependency wave. The smooth-domain integral decomposition was verified in the fourth targeted wave.
- The first downstream dependency build requested 156 targets spanning up to 420 modules and ten dependency layers. It found further primary errors in the torus (L^p) APIs, Sobolev spaces and changes of variables, harmonic analysis, and weighted estimates. See `.lake/migration-v4.36/wave1.log`.
- An intermediate comparison matched all 137,105 dependency artifact records and all protected configuration hashes. All nine dependency source checkouts were clean.
- The third targeted dependency wave reported 20 primary failure modules. The follow-up verified the torus smooth norms, Fourier transport mode, kinetic density, weak Boltzmann phase equation, and isometry-group construction. The fourth targeted wave verified core Sobolev spaces, the smooth-domain integral decomposition, and the divergence theorem apparatus. Logs are `.lake/migration-v4.36/wave3.log`, `wave3a.log`, and `wave4.log`.
- A Lean check in `.lake/migration-v4.36/NormEquivalence.lean` verified that the current `MemLp` is equivalent to a.e. strong measurability plus finiteness of the original seminorm, and that the current real-valued `lpNorm` agrees with the original guarded convention.
- The arbitrary-function audit found public homogeneous and fractional seminorm declarations that need the integral formula even when there is no measurability. The work in `Basic/Homogeneous`, `Basic/Zero`, and `Fractional/{Defs,Seminorm}` preserves those domains and introduces bridges for existing callers with measurable data. Those edits are still undergoing targeted verification.

## Review of SUGGESTIONS-v4.36.md

- Apply the recommendations on elaboration, declaration preservation, scoped notation and computability explanations, round reports, and expanded axiom verification. Profile timeouts before retaining an increased heartbeat limit. Keep the original branch and local diff under review, as required by the migration request.
- Reproduced the default-limit build of `differentiableAt_kernelDeriv` using `clear_value L` after its characterization lemma. Removed that theorem's migration-specific limit.
- Restored Mathlib's `eLpNorm` in the statements of both ball oscillation estimates. On the given ball, the derivative is continuous by the existing hypotheses, and measurability follows. The original integral formula remains necessary for declarations whose hypotheses permit nonmeasurable data.
- The targeted build for those changes passed with 6,501 jobs. Lean reported only `propext`, `Classical.choice`, and `Quot.sound` for the kernel differentiability theorem, the two ball estimates, and the order-zero homogeneous seminorm identity.
- The fourth dependency wave reported 88 source diagnostics in 16 modules. The fifth reported 79 in 15 modules. These runs reach different dependency layers, so the counts describe each run and do not count every outstanding failure. The Mathlib no-build check still passed in 18,249 jobs, the dependency inventory agreed with the baseline, and the source scan found only the original `sorry`.

## Round report

### Build verification

- The previous dependency wave reported 44 source diagnostics in 9 modules. The later wave reported 71 in 17 modules as more prerequisites became available. The counts cover the targets reached by each run.
- Before the endpoint deferral, the focused Lake build passed in 8,015 jobs. It covers the default-heartbeat changes and `Toolkit.MeasureTheory.Library.LpInequalities`. The wrapper statements from that round also typechecked in isolation. The full `Convolution.YoungInequality` module build reached 24 source diagnostics across its prerequisites in `Toolkit.Calculus.Library.RealAnalyticFunctions`, `Toolkit.FunctionSpaces.Sobolev.Library.SobolevBallExtension`, `Toolkit.HarmonicAnalysis.Library.FourierMultipliers`, `Toolkit.HarmonicAnalysis.Library.SchwartzParametricFamilies`, `Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheorem`. The full library build is pending.
- Before the endpoint deferral, Lean checked all four Young endpoint proofs against the original integral seminorm formula in `.lake/migration-v4.36/YoungEndpointCheck.lean`. All four depend only on `propext`, `Classical.choice`, and `Quot.sound`. The last dependency inventory and proof-marker scan matched the baseline.
- Changes remain in the working tree on `main`.

### Heartbeat changes

The default-limit probes passed for the four modules `Commutators`, `MacroMoments`, `SigmaNorm`, and `IntegerOrder`. Those migration overrides were removed. `IntegerOrder` had two overrides. Default-limit checks also supported removing the overrides in `LinearStability.Space` and `ProjMacroAux`. The kernel differentiability override was removed separately after verifying `clear_value L`.

Before the subsequent heartbeat removal, the scoped limits gave 20% above the successful measured count, rounded up. The table includes the early limits that were removed after successful default-limit checks. The earlier default-limit probes and measurements are in `.lake/migration-v4.36/`.

| File | Declaration | Pre-removal limit | Measured heartbeats | Proof and profiling notes |
| --- | --- | --- | --- | --- |
| `ConvexIntegration/Operators/AntidivergenceParam.lean` | `contDiff_bilinearAntidiv_param` | 901,468 | 751,223 | Lean 4.36 measured 751,223 heartbeats for smooth parameter-dependent integral. At the default limit, the proof still timed out after we isolated the kernel continuity arguments. |
| `EllipticRegularity/Elliptic/Energy/Euclidean/Sobolev.lean` | `exists_lintegral_max_sub_rpow_le_of_memWkp` | 742,425 | 618,687 | v4.36: needs about 618,687 heartbeats (count_heartbeats). Slow step: elaborating the cutoff and restricted-measure substitutions. Tried: give the product bound, norm expansions, measurable representative, and restriction measures explicit arguments. |
| `EllipticRegularity/Elliptic/Viscosity/ABP.lean` | `exists_le_of_isPucciSuper_halfspace` | 294,273 | 245,227 | Lean 4.36 measured 245,227 heartbeats for Pucci barrier elaboration. At the default limit, the proof still timed out after we separated derivative and pointwise inequalities. |
| `FluidEquations/Euler/Compressible/Implosion/LinearStability/Coercivity/InterpB.lean` | `level_gradSq` | 1,518,508 | 1,265,423 | v4.36: needs about 1,265,423 heartbeats (count_heartbeats). Slow step: elaborating the iterated differential identities and finite sum of weighted estimates. Tried: name the derivative slices and pass their types and indices explicitly. |
| `FluidEquations/Euler/Compressible/Implosion/LinearStability/Coercivity/PrincipalPart.lean` | `top_principal_le` | 318,288 | 265,240 | Lean 4.36 measured 265,240 heartbeats. The integrated principal bound still exceeds the default after specializing the commutator continuity proof. The scoped limit gives approximately 20% headroom. |
| `KineticTheory/AveragingLemma/TensorTransport.lean` | `isWeakWholeSpaceTransport_of_integral_eq` | 246,082 | 205,068 | Lean 4.36 measured 205,068 heartbeats for distributional rewrite. At the default limit, the proof still timed out after we made the distribution evaluation explicit. |
| `KineticTheory/AveragingLemma/TensorTransport.lean` | `toTemperedDistribution_timeSpaceTest_apply` | 249,736 | 208,113 | Lean 4.36 measured 208,113 heartbeats for integral congruence. At the default limit, the proof still timed out after we supplied the distribution and test function types. |
| `KineticTheory/Boltzmann/NonCutoff/NonIsotropicNorm/Maxwellian/MaxwellianBackground.lean` | `HasAngularTailBound.exists_lintegral_fourier_le_collisionDifferenceEnergy_add_sq` | 902,478 | 752,065 | Lean 4.36 measured 752,065 heartbeats. The Fourier-energy comparison still exceeds the default after typing the pointwise norm and lower integral identities. The scoped limit gives approximately 20% headroom. |
| `KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/NearVelocity/TestComparison.lean` | `NonCutoff.IsPowerLawNonCutoff.exists_lintegral_near_testDifference_le` | 1,608,350 | 1,340,291 | Lean 4.36 measured 1,340,291 heartbeats for the kernel check. Naming the kinetic and angular comparisons and abstracting the replacement kernels still timed out. |
| `KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/Decompositions/FrequencyDecomposition.lean` | `integrable_fourierCollisionDensity` | 1,519,610 | 1,266,341 | v4.36: needs about 1,266,341 heartbeats (count_heartbeats). Slow step: elaborating the product-measure integrability and domination proof. Tried: reuse typed measurable projections, the angular composition, and the shifted velocity map. |
| `KineticTheory/Calculus/PhaseSpace/Moments.lean` | `hasFDerivAt_momD` | 350,606 | 292,171 | Lean 4.36 measured 292,171 heartbeats for iterated differentiation of a velocity integral. At the default limit, the proof still timed out after we named the derivative integrands. |
| `KineticTheory/Calculus/PhaseSpace/Moments.lean` | `hasFDerivAt_moment` | Removed | 261 | Application of the moment derivative. The check measured at the default limit. |
| `KineticTheory/Calculus/PhaseSpace/Moments.lean` | `hasFDerivAt_moment_of_contDiff` | 327,100 | 272,583 | Lean 4.36 measured 272,583 heartbeats for derivative under the integral. At the default limit, the proof still timed out after we made the velocity and parameter arguments explicit. |
| `KineticTheory/Implosion/Bootstrap/Prop95/Prop95.lean` | `prop95_on_bs` | 509,649 | 424,707 | v4.36: needs about 424,707 heartbeats (count_heartbeats). Slow step: elaborating the bootstrap bounds and the initial smallness estimates. Tried: use explicit transitivity and monotonicity and reuse the scalar smallness bounds instead of nonlinear arithmetic. |
| `KineticTheory/Implosion/CrossTerms/Split.lean` | `gaussB_projMicro` | 2,985,200 | 2,487,666 | Measured 2,487,666 heartbeats after moving the Gaussian basis-product bound to its own lemma. The weighted estimates for the projected sum still exceed the default. |
| `KineticTheory/Implosion/EnergyIdentity.lean` | `hasDerivAt_XnInner_even` | 453,051 | 377,542 | Measured 377,542 heartbeats after naming the smooth time slices and specializing the iterated-derivative continuity proofs. The dominated integral argument still exceeds the default. |
| `KineticTheory/Landau/Conservation.lean` | `diffMatrix_eq_diffCLM` | 561,378 | 467,815 | Lean 4.36 measured 467,815 heartbeats for velocity change of variables. At the default limit, the proof still timed out after we supplied the measurability argument for the measure map. |
| `Toolkit/Calculus/DivergenceTheorem/Library/DivergenceTheorem.lean` | `divergence_theorem_vector_field_of_continuousOn_of_strip` | 400,286 | 333,571 | Lean 4.36 measured 333,571 heartbeats for strip exhaustion and integral comparison. At the default limit, the proof still timed out after we typed the subset maps and abstracted the local functions. |
| `Toolkit/Calculus/DivergenceTheorem/Library/DivergenceTheoremApparatus.lean` | `fderiv_shear_horizontal` | 487,800 | 406,500 | Lean 4.36 measured 406,500 heartbeats for chain rule for the sheared map. At the default limit, the proof still timed out after we spelled out the horizontal derivative components. |
| `Toolkit/Calculus/DivergenceTheorem/Library/DivergenceTheoremApparatus.lean` | `fderiv_slice` | 301,877 | 251,564 | Lean 4.36 measured 251,564 heartbeats for chain rule for the slice. At the default limit, the proof still timed out after we spelled out the derivative components. |
| `Toolkit/FunctionSpaces/Sobolev/Calculus/Approximation/Density.lean` | `MemWkp.exists_testFunction_eLpNorm_sub_le` | 626,240 | 521,866 | Lean v4.36 measured 521866 heartbeats for mollification and cutoff across all derivative orders. Giving the final norm comparison named derivatives reduced unfolding. Leave about 20% headroom. |
| `Toolkit/FunctionSpaces/TimeDependent/LionsMagenes.lean` | `norm_sq_ι_sub_eq_integral` | 357,734 | 298,111 | Lean 4.36 measured 298,111 heartbeats. The norm-square integral identity still exceeded the default after splitting the integral equalities into typed steps. |
| `Toolkit/FunctionalAnalysis/Semigroup/Approximation/TrotterKato.lean` | `continuousOn_apply_sub_apply` | Removed | 515 | Semigroup joint continuity. The check supplied the composition map explicitly. |
| `Toolkit/FunctionalAnalysis/Semigroup/Resolvent.lean` | `comp_eq_of_generator_intertwines` | Removed | 10,111 | Continuity of the intertwining path. The check supplied the composition map explicitly. |
| `Toolkit/HarmonicAnalysis/Fourier/ShortTimeFourier.lean` | `smul_shortTimeFourier_smulLeftCLM` | Removed | 19,839 | Schwartz-map scalar identity. The check measured at the default limit. |
| `Toolkit/PDE/ClassicalPDE/Elliptic/BoundaryValueProblems/Neumann/NeumannWeakForm.lean` | `integral_boundaryMeasure_mul_inner_gradient_eq` | 297,089 | 247,574 | Lean 4.36 measured 247,574 heartbeats for boundary integral elaboration. At the default limit, the proof still timed out after we made the gradient integrands explicit. |
| `Toolkit/PDE/ClassicalPDE/Parabolic/DirichletDriftUniqueness.lean` | `heat_energy_dissipation_dirichlet_drift` | 309,695 | 258,079 | Lean 4.36 measured 258,079 heartbeats for differentiation of the energy integral. At the default limit, the proof still timed out after we typed the integrands and derivatives. |
| `Toolkit/PDE/ClassicalPDE/Parabolic/Heat/HeatMaximumPrinciple.lean` | `heat_equation_no_top_edge_max` | Removed | 5,503 | Restriction to space and time slices. The check stated the maps into the cylinder explicitly. |
| `Toolkit/PDE/ClassicalPDE/Parabolic/RobinHeatUniqueness.lean` | `heat_energy_dissipation_robin` | 307,890 | 256,575 | Lean 4.36 measured 256,575 heartbeats for differentiation of the energy integral. At the default limit, the proof still timed out after we named the time-dependent integral. |
| `Toolkit/PDE/ClassicalPDE/Parabolic/RobinHeatUniqueness.lean` | `heat_energy_dissipation_robin_potential` | 310,793 | 258,994 | Lean 4.36 measured 258,994 heartbeats for differentiation of the energy integral with potential. At the default limit, the proof still timed out after we named the time-dependent integral. |
| `Toolkit/PDE/ClassicalPDE/Parabolic/RobinHeatUniqueness.lean` | `heat_energy_dissipation_robin_potential_t` | 312,245 | 260,204 | Lean 4.36 measured 260,204 heartbeats for differentiation with time-dependent potential. At the default limit, the proof still timed out after we named the time-dependent integral. |
| `Toolkit/PDE/Continuation/DampedQuadraticExample.lean` | `exists_global_of_norm_le_of_bootstrap` | 359,246 | 299,371 | Lean 4.36 measured 299,371 heartbeats for continuation inequality elaboration. At the default limit, the proof still timed out after we separated the scalar norm and time bounds. |
| `Toolkit/PDE/Continuation/DampedQuadraticExample.lean` | `integral_le_of_isClassicalSegment` | 349,574 | 291,311 | Lean 4.36 measured 291,311 heartbeats for integrated differential inequality. At the default limit, the proof still timed out after we separated the scalar norm estimates. |
| `Toolkit/PDE/LinearEvolution/MildEnergy.lean` | `tested_primitive_smooth` | 710,066 | 591,721 | Lean 4.36 measured 591,721 heartbeats for time-dependent primitive differentiation. At the default limit, the proof still timed out after we isolated the continuity and integral identities. |

### Young endpoints deferred to the eLpNorm conversion phase

Keep `eLpNorm_convolution_le_top_left`, `eLpNorm_convolution_le_top_right`, `eLpNorm_convolution_le_bilin_top_left`, and `eLpNorm_convolution_le_bilin_top_right` in `Library/LpInequalities.lean` on the temporary v4.33 seminorm throughout each statement. The two public scalar wrappers follow those statements. The endpoint hypotheses are unchanged. The unified inequalities use the existing measurability hypotheses to pass from the temporary formula to Mathlib's `eLpNorm` in their proofs.

Section 4 of `SUGGESTIONS-v4.36.md` schedules these four declarations for the separate conversion phase after the default-target build passes and the passing state is saved. At that point, check measurability of the other factor and the convolution and request approval for any necessary new hypothesis.

After the deferral, the targeted `Library.LpInequalities` build passed in 7,875 jobs. The scalar wrappers typechecked in isolation, and Lean checked the four temporary statements with only the standard axioms. The Mathlib no-build check and the dependency and proof-marker inventories matched the baseline.

### Failures reached by the broader dependency wave

- `Toolkit.HarmonicAnalysis.Interpolation.WeakLpNorm`
- `Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Dirichlet.DirichletPrinciple`
- `KineticTheory.Implosion.MicroLinear.ProjTransport`
- `KineticTheory.Landau.Implosion.SliceEmbedding`
- `Toolkit.FunctionSpaces.Sobolev.Library.HigherOrderSobolev`
- `Toolkit.HarmonicAnalysis.Library.FourierTransform`
- `ConvexIntegration.Torus.Slices`
- `Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Library.HeatKernelEstimatesND`
- `Toolkit.FunctionSpaces.Sobolev.Embeddings.GradientInterpolation.Basic`
- `Toolkit.FunctionSpaces.Sobolev.Contrib.B1.EllipticRegularity`
- `Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.HalfSpace.Reflection`
- `Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheorem`
- `EllipticRegularity.Elliptic.Energy.Class`
- `EllipticRegularity.Tail.Fractional`
- `EllipticRegularity.Parabolic.Strip`
- `Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.CaccioppoliInequality`
- `Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.DuhamelMildSolutionTimeDependent`

### Build continuation

- Wave 9 began with 673 PDEResLib module artifacts and requested 148 targets across 20 dependency layers. Its primary diagnostics reached 21 modules. The targeted follow-up verified the B1 elliptic regularity module, the Fourier–Sobolev apparatus, the Bessel embedding bound, the torus primitive, the B46 convolution proof, and the parabolic oscillation module.
- Wave 10 began with 729 artifacts and found 58 diagnostics in 17 modules. The Sobolev C¹ extension and difference quotient errors had been blocked by the Sobolev ball extension. The wave verified the ball extension, the kinetic convolution kernel estimates, and the Dirichlet principle.
- Wave 11 began with 749 artifacts and requested 112 targets across 26 dependency layers. The generalized divergence theorem and the difference quotients are prerequisites for more than 650 modules each. Their fixes are the current priority. The full default build is pending.
- The C¹ and B1 Sobolev extension proofs now pass null measurability to the indicator lemmas and derive measurability of Jacobian products from existing ContDiff and MemLp hypotheses. The time-space transport and Dirichlet proofs use the current Hölder API and name intermediate functions to limit unfolding.
- Compatibility seminorms preserve Sobolev.eLpNorm_mul_le_of_abs_le in SobolevBallExtension.lean, eLpNorm_two_homMeasure and eLpNorm_two_hsMeasure in FourierSobolevApparatus.lean, and enorm_fourierInv_le in the B46 ConvolutionL2Fourier.lean. The first estimate assumes only a pointwise bound, and the integral identities quantify over arbitrary functions. Existing measurable callers use the equivalence theorem.
- The three endpoint estimates in EllipticRegularity/Kinetic/KernelConvolution.lean quantify over an arbitrary measure. Fubini's measurability theorem here needs SFinite, which the endpoint statements do not assume. The endpoints retain the original integral seminorm. The joint Young estimate has SFinite and bridges back to Mathlib's norm.
- The ball and annulus endpoint bounds in LocalizedPowers.lean, the annulus endpoint in ScaledPowerCommutator.lean, and its dyadic wrapper in DyadicKineticFactor.lean use the original seminorm where one input is arbitrary. The scaled ball and the split estimates have measurability in their existing hypotheses. Their bridges are pending build verification.

- Wave 11 verified the C¹ Sobolev extension and the macro projection transport proof. The latter now uses congruence on the two summands explicitly, avoiding deep reducibility checks in the generic tactic.
- Wave 12 verified the generalized divergence theorem, heat-kernel estimates, and tensor transport. The generalized divergence theorem needs a declaration-scoped limit of 1,000,000 heartbeats after the proof repairs. Its proof still timed out at 200,000 with explicit subset arguments and abstracted local functions. Two tensor transport proofs need declaration-scoped limits of 800,000. They timed out at 200,000 and passed after profiling identified slow integral congruence and distributional rewrites. A similar limit of 900,000 for the mild-energy tested primitive is undergoing build verification.
- A direct Lean check verified DifferenceQuotients.lean at the default limit. The Fubini proofs give the integrands explicit types before taking the two Bochner integrals, and use the resulting exchange equation by rewriting. Wave 13 has 80 requested targets across 36 dependency layers and is verifying those repairs with Lake.
- The recent baseline comparison matched six protected configuration hashes, nine dependency source checkouts, and all 137,105 cached dependency artifact records. The scan found the sole original incomplete proof. The declaration inventory found no apparent removals. The statement comparison is still in progress.
- The bounded multiplication estimates in BilinearAntidivergenceBounds.lean and DirectionalAntidiv.lean use the original seminorm for arbitrary inputs, with bridges for continuous inputs. The same applies to the bounded dot product and absolute-integral estimate in Transport/Limit.lean. Targeted builds are checking these bridges.

- Wave 13 verified the difference quotient module with Lake, along with the mild energy, Galerkin hyperbolic, and Galerkin parabolic modules. Wave 14 verified the fundamental solution, gradient interpolation, the trace operator, Rellich–Kondrachov, and compact semigroup perturbation. Wave 15 began with 854 library artifacts and reached the flat chart regularity, singular integrals, elliptic Galerkin, and Robin heat uniqueness modules.
- The three Robin heat dissipation proofs use declaration-scoped 800,000-heartbeat limits. The default build timed out, and profiling with a 1,000,000 limit measured the time spent elaborating the integral differentiation. The parameterized bilinear antidivergence proof also passed with a declaration-scoped 1,000,000 limit after failing at the default limit.
- ContinuousLp in Transport/LpContinuity.lean preserves the original integral seminorm for arbitrary time slices. The smooth and Lp-valued construction proofs use the comparison or equality with Mathlib's norm. The general lower-integral bound in SingularIntegrals.lean, the arbitrary-function bump bound in BumpEstimates.lean, and the real-to-complex norm identity in CalderonZygmundLaplacian.lean have the same compatibility requirement.
- A recent Mathlib no-build check again passed all 18,249 jobs. The full default build remains pending. The separate blueprint toolchain still points to v4.33.0-rc1.

- Wave 16 began with 885 library artifacts and verified the original-seminorm Young convolution wrappers and the heat solution. Wave 17 began with 921 artifacts. It verified the lower-integral Young convolution inequality, dyadic velocity estimates, B273 Littlewood–Paley reference, and square-function modules. Wave 18 began with 935 artifacts and is checking the next repairs in dependency order.
- `eLpNorm_le_lintegral_mul_of_enorm_le` and its box-kernel specialization take a pointwise bound on an arbitrary output, so the left-hand side retains the original integral seminorm. The lower-integral convolution inequality and Riesz potential have measurable integrands and use Fubini to prove measurability. The weighted norm identity `eLpNorm_hsMeasure_eq_eLpNorm_bracket_mul` uses the original seminorm on both sides for arbitrary functions. Its measurable callers need bridges.
- Timeouts remain under investigation in the phase-regularity scaling proof and the heat maximum principle. The current proof of the scaling estimate uses explicit types for the finitely many summands, their weights, and the integral comparison.

- Wave 18 verified the scaled Schwartz kernels, annular multipliers, Riesz potential and squared Young estimate. Wave 19 verified the phase-regularity scaling proof with explicit summand types and restricted definitional unfolding in the continuity checks. The revised proof also passed a direct Lean check at the default heartbeat limit, and the temporary increase was removed.
- The private bounded-kernel bound `eLpNorm_convolution_le_of_bounded` in Mollifier.lean also takes a kernel with only pointwise constraints. Its proof retains the original output seminorm. Its smooth derivative caller can use the equality with Mathlib's norm.

- Wave 19 also verified the Young interpolation, differentiated Bernstein, square-integrable kernels, and short-time Fourier modules. It reached the approximate identity, Besov multiplier, and macro transport top-term proofs. The source and cache baseline comparison again passed.

- Direct Lean checks passed for the revised approximate-identity module and the heat maximum principle. The heat proof restricts the original maximum to the spatial and time slices via the corresponding maps into the cylinder. Targeted Lake builds are checking their dependents.
- The latest source comparison flagged 110 candidate declaration differences in 59 files and found no apparent deletions. This is a source-level inventory for the declaration review. It does not certify mathematical equivalence.

- Wave 22 verified the slice heat maximum principle, interior approximation, fractional Sobolev seminorm, homogeneous Bessel module, Leibniz estimate, symmetric-system L² Friedrichs approximation, and dyadic kinetic factor. The remaining errors keep later modules out of the build.

- Wave 23 began with 1,038 compiled modules. It verified the density, Sobolev chain and product rules, mollification estimate, homogeneous fractional norm, Bessel integration by parts, and both macro transport proofs. It reached new primary failures in the translation and dilation estimates, Besov paraproducts, and the kinetic micro projection. Wave 24 began with 1,078 artifacts and is checking these and the next dependency layers.
- The Bessel product maps and commutator pass after separating the pointwise and continuity proofs from the bundled maps. The modulation module passes after supplying the phase-space measurability proofs. The weighted inclusion has a separate elaboration failure.
- The original integral formula is used for arbitrary inputs in `homogeneousWspENorm_zero_order`, `PDEResLib.eLpNorm_le_add_of_norm_le`, `HyperbolicEquations.SymmetricSystem.eLpNorm_le_add3`, and `eLpNorm_bracket_smul_sq`. Measurable callers use the bridge to Mathlib's guarded norm. The real-to-complex norm identity in the Laplacian mollification module can retain Mathlib's norm in both places, since complex embedding and taking the real part preserve a.e. strong measurability.
- The cache audit again matched six protected configuration hashes, nine dependency checkouts, and all 137,105 artifact records. The incomplete-proof inventory still has only `deltaW_inner_k_pos` in Landau's Lemma104.lean.

- Waves 24 to 27 verified the symmetric-system generator and weighted generator, the quasilinear energy identity and basic operators, the weighted Bessel inclusion, the fractional Sobolev density result, and the signed collision form. Wave 27 began with 1,163 module artifacts. Remaining primary failures include star-shaped approximation, some Sobolev density and embedding modules, and collision geometry.
- The current declaration inventory found 162 changed source candidates in 82 files and no apparent deletions. This is a lexical comparison for the final mathematical review.

- The follow-up to wave 28 and the targeted `compact30` build verified the Carleman representation, collision perturbation, quasilinear energy, weighted Sobolev density and Rellich estimates, cone discretization, cancellation kernel, and weak Poisson solution. Wave 31 started from 1,280 artifacts and reached Landau's Lemma 10.4, the linearized collision null space, and the next kinetic trilinear layer.
- The compactness proofs now pass explicit measurability proofs for composed functions and differential representatives. The two Besov endpoint multiplication bounds retain the original integral formula for their arbitrary factor. Their callers supply measurability of both factors before using the guarded Mathlib norm. The declaration inventory recorded 177 changed source candidates in 89 files with no apparent deletions. No commits were made.
- The five-minute scratch profile for star-shaped approximation timed out without a count. The convergence under scaled dilations was extracted into a general lemma and the final triangle inequality now uses three named differential functions. Verification is pending at the default limit. No heartbeat limit was added for this proof.
- The latest audit matched all six protected configuration hashes, nine dependency checkouts, and 137,105 cached artifact records. It found the same single pre-existing incomplete proof.

- Waves 32 and 33 passed star-shaped approximation, lattice closure, the Besov commutator, weak regularization, the Landau background construction, the first-order velocity pairing, and joint measurability of the half-space Poisson integral. The five-minute star-shaped profile was superseded by the proof repair and the default-limit build. Wave 34 started with 1,366 artifacts and reached further Sobolev and kinetic estimates.
- Fractional Rellich approximation retains the old integral seminorm for arbitrary pointwise choices of ball averages. The finite-partition caller proves a.e. strong measurability and transfers the estimate to Mathlib's norm. The same integral formula preserves the arbitrary-function identities for a square and for nonnegative real powers.

- Waves 34 and 35 verified the fractional harmonic extension, Hardy's ball estimate, Gagliardo–Nirenberg, the Sobolev segment condition, the mean Poincaré and isoperimetric inequalities, and the relative and first-order velocity pairing modules. The repeat cache check reported all 18,249 Mathlib jobs up to date.
- The raw integral compatibility formula is retained for the multiplier bounds with arbitrary pointwise multipliers and the parabolic embedding with no joint measurability hypothesis on the function. The operator and Euclidean parabolic callers bridge to Mathlib's norm after proving measurability.

- Waves 36 through 38 verified weighted Rellich compactness, the mixed Neumann formulation, fixed-point regularity, compact-support collision energy and the second-order Galerkin energy bound. The polar collision-energy proof passed at the default limit after the Tonelli comparison was separated. Wave 38 began with 1,437 compiled artifacts. Its remaining primary failures include the velocity moment, singular and bounded cutoff estimates, the Gaussian redistribution, and Lions–Magenes. Dependent importers are still pending.
- The Galerkin proof uses the interval primitive's continuity on the unoriented interval and the real inner product through its continuous linear map. The trace kernel now proves a.e. strong measurability of each directional differential before applying the norm bound.

### Heartbeat measurement

Spend at most five minutes attempting a proof-level fix before profiling a declaration that still exceeds the default. Measure the successful declaration in a scratch copy using Mathlib's `#count_heartbeats in`. Set a scoped limit to approximately 120% of the measured count and add a source comment with the measurement and reason in the same edit. Verify the resulting limit in a targeted build. A failed or interrupted measurement supplies no basis for a new limit. Previously added caps are being checked against this rule.

- The targeted builds verified the approximate-identity and mollifier modules, the heat maximum principle, the first Sobolev mollification layer, the top macro-transport estimate, and the scaled kinetic localization and commutator estimates. The Bessel product proof checks are running separately from the independent module wave.

- The main macro transport proof now elaborates continuity of each slice before applying the integration estimate. It measured 68,176 heartbeats. The top-term integration-by-parts proof measured 36,413, and its provisional increase was removed. It will be verified by Lake at the default limit.

- Successful scratch profiles measured 245,227 heartbeats for the ABP barrier, 208,113 and 205,068 for the two tensor transport proofs, and 751,223 for the parameterized antidivergence proof. Their existing caps are part of the post-build cleanup.
- The Sobolev density bridge measured 521,866 heartbeats after reusing the continuity and bound estimates. Its scoped limit of 626,240 passed Lake. The source comment records the measurement and the attempted repair. No new cap was needed for the mollification estimate after the Fubini argument was isolated.

- The kinetic `X^{2m}_η` energy identity measured 377,542 heartbeats after the explicit smooth time slices and continuity specialization still hit the default limit. The scoped 453,051 limit has its measurement and reason in the source. The scoped limit passed Lake.
- The symmetric-system generator initially failed its five-minute scratch profile. Instantiating a general graph-closure dissipativity theorem eliminated the expensive concrete proof and passed the default limit.

- The micro projection proof `gaussB_projMicro` measured 2,487,666 heartbeats after the coefficient estimate was extracted. Its source records the scoped limit of 2,985,200 and the proof repair. Lake verified the limit.
- The zero-trace chain-rule limit measured 11,605 heartbeats after the final norm triangle inequality received explicit function arguments. Lake verified it at the default limit.

- The Fourier collision density integrability proof measured 1,266,341 heartbeats after the product-measure projections and velocity substitution were made explicit. Its scoped 1,519,610 limit passed the targeted `frequency33` build. The source comment was added with the limit.

- The localized Euclidean Sobolev inequality measured 618,687 heartbeats after the restricted-measure and norm expansions were specialized. The 742,425 scoped limit passed `euclidean35`. The polar collision energy and the Landau velocity moment are still undergoing proof-level repairs. An interrupted profile did not justify a limit for either.

- The Euler radial level estimate measured 1,265,423 heartbeats after specializing the differential slices. The scoped 1,518,508 limit passed `interp36`.
- The Proposition 9.5 fixed-point invariant measured 424,707 after reusing explicit arithmetic sub-bounds. Its revised 509,649 limit passed `bootstrap36`.
- The Euler principal part measured 265,240 heartbeats after specializing commutator continuity. The Maxwellian Fourier-energy comparison measured 752,065 after giving the norm and lower integral identities explicit types. The source comments accompany the scoped limits of 318,288 and 902,478. The targeted build `measured39` passed in 18,941 jobs.

- The differentiable Lions–Magenes energy identity measured 298,111 heartbeats after the norm-square integration was expressed in typed steps. The 357,734 limit passed in wave 40. The main continuity and energy theorem measured 109,618 after naming the four pairings in the integral sum. It passed at the default limit.
- The Landau velocity moment, singular input cutoff, and Gaussian redistribution exceeded the diagnostic profile's five-minute wall limit. The two proofs that already passed at the default after further edits are the Landau velocity moment in `foundational41` and Gaussian redistribution in `late41`. The velocity moment uses a generic Schwartz integration-by-parts argument with an explicit affine slice. The Gaussian proof uses congruence on the two lower integrals directly. No increase was needed for either.

### Later dependency builds

- Waves 39 and 40 passed the trace kernel, compact-support collision-energy density, bounded small-output estimates, the particle lower bound, and Euler Theorem 4.2. The weighted velocity energy retains the original lower-integral identity for arbitrary velocity profiles and uses a bridge on a.e. strongly measurable profiles.
- `geometry40` verified the Robin weak formulation and the Maxwell-molecule Sobolev estimate. `late41` verified the Boltzmann moment interaction and the regularized weak energy pairing. The latter uses the a.e. equivalence of the open and half-open time intervals as an implication on each time point.
- Wave 42 began with 1,487 compiled artifacts and checks up to 203 further modules. The full default-target build and final declaration review are pending. The latest cache and source marker check matched the baseline.

- Wave 43 reported 19 diagnostics across 11 reached modules. Later targeted checks passed the singular input cutoff after its near and far weighted densities were compared pointwise, the Landau augmented bounds after the integrals received explicit congruence proofs, and the Gaussian test estimate after the two lower integrals received an explicit congruence. No new limits were needed for these.
- `landau46` passed the Landau solution construction in 6,893 jobs after naming and abstracting the differentiable time slice. `late45` verified the initial-value proof for viscous weak solutions and the entropy-decay estimate at the default limit. The compact Euler perturbation and derivative ladder still need targeted checks. Wave 46 began with 1,527 module artifacts.
- The current declaration audit found 202 candidate source differences in 103 files and no apparent deletions at the wave 43 checkpoint. The representative Lean axiom check in `verified-axioms.log` reported only the standard axioms for eight theorems. Landau's `deltaW_inner_k_pos` also reports its known `sorryAx`.

- Wave 46 verified the compact Euler perturbation at the default limit after the norm parameters and finite-rank operator were introduced without rewriting the goal. The polynomial macro basis now uses `PiLp.single_apply` for coordinate vectors. The targeted `targeted47` build verified smoothness away from the Landau implosion, the small-output bound, the bounded-input estimate, the Stampacchia comparison, and Gårding-form truncation. Its Euler derivative-ladder proof still hit the default limit.
- Wave 47 began with 1,554 module artifacts. It will verify the next independent modules while the derivative-ladder proof is isolated. `mathlib-no-build47` reported all 18,249 jobs up to date. The repeat dependency check matched all 137,105 artifact records, the six protected configuration hashes, the nine dependency checkouts, and the original incomplete proof.

- The next checks passed Euler semigroup generation, the Boltzmann stress pairings, and the torus solution differences. Wave 49 reached six modules with primary failures. A separate Euler derivative-ladder check reduced that proof to an addition-bound type mismatch. Wave 50 began with 1,594 compiled artifacts and checks the remaining 96 modules in dependency order.


- Wave 50 verified linear-evolution uniqueness, the comparable dyadic blocks, the Boltzmann Guo mode, Euler torus uniqueness, and quasilinear domain of dependence. The `basics51` build then passed the Euler time-dependent derivative ladder and the quasilinear Lipschitz norm estimate in 18,795 jobs, with default heartbeat limits for the repaired proofs.
- Wave 51 started from 1,608 compiled artifacts. Its first repairs use explicit continuity and a.e. strong measurability in the collision estimates, and explicit scalar continuity and composition types for the Euler semigroup. The dependency and proof-marker baseline check passed again before this wave.

- Wave 51 verified the weighted Schwartz collision bounds and the regular kinetic estimate. Wave 53 verified the perturbative trilinear and quasilinear block-energy modules. The weighted-square velocity identity retains the original lower-integral seminorm for arbitrary profiles. The form and commutator callers use the current norm after proving measurability.
- The Euler semigroup continuity helper now supplies the composition map explicitly. The helper and the full perturbation invariance theorem measured 499 and 8,062 heartbeats respectively and passed at the default limit. The Euler semigroup estimates, the perturbative extension, and the quasilinear tame-energy modules passed in the wave 54 builds. Downstream checks are in progress.

- Waves 55 to 57 verified Euler far-field and macroscopic stability, the weighted collision form, the angular cancellation estimate, and the Landau field identities. The latest recorded count is 1,663 module artifacts. The collision form now transfers a.e. strong measurability from the positive weighted measure to volume.
- The kernel check of `exists_lintegral_near_testDifference_le` timed out after explicit kinetic and angular comparisons and abstraction of the replacement kernels. The successful scratch run measured 1,340,291 heartbeats. The documented scoped limit of 1,608,350 passed `test57` with 19,113 jobs.
- The declaration review identified arbitrary-function norms in convex integration and the dyadic Littlewood–Paley definitions. Their integral semantics are restored. The weak-limit and step-estimate proofs use existing smoothness and `MemLp` hypotheses when they need Mathlib's current norm. Targeted ConvexIntegration verification is in progress.

- Waves 58 and 59 reached the final Boltzmann continuous and regularized forms and the Landau A2 semigroup assembly. The A2 linear bound passed after supplying the composition map for joint semigroup continuity. The next failure in the A2 orbit module is scalar-continuity inference for the same completed Hilbert space. The local instance uses its existing bounded scalar multiplication.
- The revised convex-integration step-estimate module, abstract scheme, weak limit and summable approximation modules passed their targeted checks. The broader convex-integration target is rechecking downstream imports of the adjusted seminorm definitions.
- The source declaration comparison found 243 candidates in 120 files and no apparent deletions at this checkpoint. The latest baseline verification again matched the protected files, dependency checkouts, cache artifact records, and original single incomplete proof.
- Scratch checks of the earlier Trotter–Kato and resolvent proofs measured 515 and 10,111 heartbeats after supplying the composition map explicitly. The old limits can be removed after saving the first passing full build.

- The full ConvexIntegration target passed in 19,007 jobs. The Landau A2 main target passed in 19,029 jobs, including the orbit function, assembly and uniform bounds. The Landau implosion aggregate and final Boltzmann dependents are still being checked.

- The full Landau implosion aggregate passed in 19,135 jobs. The final kinetic-theory and commutator targets passed in 20,111 jobs, and the complete default build is running. The latest Mathlib no-build preflight again reported 18,249 jobs up to date.
- The second Lean axiom check covered seven additional declarations in the integral-seminorm compatibility module, convex integration, Euler, and Boltzmann. Each reported only `propext`, `Classical.choice`, and `Quot.sound`. The catalog probe encountered an object file that Lake was regenerating during the default build. It will be retried after verification builds finish.

- The first guarded full default-target build passed with 21,630 jobs on Lean and Mathlib v4.36.0. Its log is `.lake/migration-v4.36/full-first.log`. The complete passing source patch and compatibility module are saved under `.lake/migration-v4.36/passing-state/` before the earlier heartbeat settings are normalized.

- The measured heartbeat cleanup changed 23 older settings in 16 files. Five passed at the default and were removed. The other 18 now have limits equal to the measured counts plus 20%, rounded up. A source audit validated the measurement comments and limits for all 29 retained migration changes. The focused build passed in 18,737 jobs. A second full build will verify the downstream effects.

- The post-cleanup full build passed in 21,630 jobs and produced an object file for all 1,690 library modules. The subsequent default-target no-build check reported all 21,630 jobs up to date. Mathlib's no-build check reported all 18,249 jobs up to date. The artifact audit matched all 137,105 cached dependency records, the nine dependency checkouts, and the six protected configuration hashes.
- The source and build-log scans found the original incomplete proof of `deltaW_inner_k_pos` in `Landau/Implosion/LocalExistence/Lemma104.lean` and no new proof placeholders or source axioms. The complete Git comparison checked source declarations, proof changes and build configuration differences. `git diff --check` passed. All edits remain local on `main`, with the disabled push URL intact.

## Declaration and configuration review

- The source comparison flagged 243 candidates across 120 files and no apparent declaration deletions. The report of candidate differences is in `.lake/migration-v4.36/declaration-diff.txt`. After accounting for the original integral formula and namespace qualifications, the remaining theorem-type difference is the eta-equivalent expression `fderiv ℝ F` in `eLpNorm_fderiv_apply_le`.
- After the heartbeat cleanup, Lean verified that the two revised semigroup continuity declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
- The bundled map changes supply updated instances and proof fields for the same underlying functions. The existing `memWkpZero_one_iff` criterion is now shared by the zero-trace chain rule and lattice proofs and retains its original type.
- The documentation workflow selects the root toolchain from the checkout. The blueprint's independent project still pins Lean v4.33.0-rc1 and compatible Verso and ProofWidgets commits. The API renderer still uses the pinned doc-gen4 commit and patch. The full catalog check passed on v4.36.0 and exported all 3,500 selected declarations. Documentation verification covered the Lean catalog and configuration review. The HTML and PDF renderers are outside that verification.


## Post-removal heartbeat and statement audit

- Compared the current source with the saved `pre-hb-removal.patch` from the passing migration. The cleanup touched 23 Lean files and removed all 29 migration heartbeat overrides. It added one private helper, `angularTruncation_ang_congr`, and changed no existing theorem or lemma header. The complete cleanup diff is in `.lake/migration-v4.36/hb-removal-source-diff.txt`.
- Compared with `a0a849d`, the library has 83 live `maxHeartbeats` settings, down from 85, and the same two `synthInstance.maxHeartbeats` settings. The two baseline limits absent today belonged to `prop95_on_bs` and `pointwise_LHS_eq`. No heartbeat increases relative to the baseline remain.
- The full migration does have source-level theorem signature edits relative to `a0a849d`. The source scan found 137 existing theorem or lemma header differences and no deletions. The differences are the compatibility seminorm, namespace qualification, one visibility change, and the eta-equivalent derivative expression already recorded above. The heartbeat cleanup introduced none of these edits.
- The full build for the post-removal tree is still running in `.lake/migration-v4.36/hb-removal-full.log`. The protected file, dependency artifact, and proof-marker baseline checks passed against the current tree.


## Confirmed semantic differences

- Mathlib v4.36 returns infinity for `eLpNorm` when its argument fails a.e. strong measurability. The original lower-integral formula can be finite on such inputs.
- This changes the public `Besov.MomentsAux.moment` for some bounded, boundedly supported inputs. It also changes the `ConvexIntegration.DefectCutoff` bounds on arbitrary defect slices, since `ENNReal.toReal` maps infinity to zero. The public `DefectCutoff.one_sub_sq_mul_le` uses those fields and the same norm expression.
- The same issue affects the private Boltzmann helpers `weightedSize`, `inputSize`, and `oneSidedTerm` on unrestricted inputs. These cases establish that the source comparison alone cannot certify semantic preservation. A complete semantic inventory remains open.

## Separate follow-up work

- The four Young endpoints in `LpInequalities.lean` belong to the separate `eLpNorm` conversion phase.
- The blueprint and doc-gen4 pins belong to the documentation toolchain's upgrade. The library build and catalog verification are complete.

## Current source inventory

- `PDEResLib/ConvexIntegration/BuildingBlocks/BumpDerivEstimates.lean` — Use the current sum bound without obsolete measurability arguments.
- `PDEResLib/ConvexIntegration/BuildingBlocks/BumpEstimates.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/ConvexIntegration/BuildingBlocks/Mikado.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/ConvexIntegration/BuildingBlocks/MikadoDerivatives.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/ConvexIntegration/BuildingBlocks/MovingBump.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/ConvexIntegration/Diffeo/Antidivergence.lean` — Adapt extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/ConvexIntegration/Diffeo/Integral.lean` — Preserve the original integral seminorm on arbitrary functions and bridge to the current norm where measurability is available.
- `PDEResLib/ConvexIntegration/Diffeo/Oscillation.lean` — Adapt extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/ConvexIntegration/Diffeo/Pullback.lean` — Preserve the original integral seminorm on arbitrary functions or justify conversion for measurable data.
- `PDEResLib/ConvexIntegration/Diffeo/Sobolev.lean` — Adapt extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/ConvexIntegration/Flow/TwoTime.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/ConvexIntegration/Operators/Antidivergence.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/ConvexIntegration/Operators/AntidivergenceParam.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/ConvexIntegration/Operators/BilinearAntidivergence.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/ConvexIntegration/Operators/BilinearAntidivergenceBounds.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/ConvexIntegration/Operators/DirectionalAntidiv.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/ConvexIntegration/Schauder/InvLapAux2.lean` — Update finite sums or products to the current Mathlib lemmas.
- `PDEResLib/ConvexIntegration/Schauder/PeriodicAux.lean` — Turn set containment into an a.e. comparison explicitly.
- `PDEResLib/ConvexIntegration/Scheme/ExactPreservation.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/ConvexIntegration/Scheme/Iteration.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/ConvexIntegration/Scheme/LimitContinuity.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/ConvexIntegration/Scheme/LimitSobolev.lean` — Adapt extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/ConvexIntegration/Scheme/LimitWeak.lean` — Use the original locally uniform convergence predicate and show its norm bounds on measurable slices.
- `PDEResLib/ConvexIntegration/Scheme/LpScheme.lean` — Use smoothness to compare the original concrete estimates with the abstract Lp scheme.
- `PDEResLib/ConvexIntegration/Scheme/LpSummable.lean` — Use the original convergence and boundedness predicates for the Lp-valued limit and its representatives.
- `PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean` — Preserve the arbitrary-function W¹ᵖ norm and step-estimate predicates, with an equality for C¹ fields.
- `PDEResLib/ConvexIntegration/Torus/Basic.lean` — Use the current measurability arguments for measure operations.
- `PDEResLib/ConvexIntegration/Torus/Calculus.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/ConvexIntegration/Torus/EstimateTools.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/ConvexIntegration/Torus/Integration.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/ConvexIntegration/Torus/LpNorm.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/ConvexIntegration/Torus/LpReal.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/ConvexIntegration/Torus/LpTools.lean` — Preserve the original integral seminorm on arbitrary functions and bridge to the current norm where measurability is available.
- `PDEResLib/ConvexIntegration/Torus/Primitive.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/ConvexIntegration/Torus/Slices.lean` — Preserve the original integral seminorm on arbitrary functions or justify conversion for measurable data.
- `PDEResLib/ConvexIntegration/Torus/SmoothNorms.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/ConvexIntegration/Transport/CorollaryTools.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/ConvexIntegration/Transport/DefectCutoff.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/ConvexIntegration/Transport/Limit.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/ConvexIntegration/Transport/LpContinuity.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/ConvexIntegration/Transport/SpaceTime.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/EllipticRegularity/ABP.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/EllipticRegularity/Affine.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/EllipticRegularity/Covering/Euclidean.lean` — Specify the measure in the a.e. equality for dyadic cube intersections.
- `PDEResLib/EllipticRegularity/Covering/Parabolic.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/EllipticRegularity/Elliptic/Energy/Class.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/EllipticRegularity/Elliptic/Energy/Euclidean.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/EllipticRegularity/Elliptic/Energy/Euclidean/Sobolev.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/EllipticRegularity/Elliptic/Viscosity/ABP.lean` — Handle proof elaboration timeouts locally.
- `PDEResLib/EllipticRegularity/Elliptic/Viscosity/Harnack.lean` — Apply the same known Mathlib API change to a downstream caller.
- `PDEResLib/EllipticRegularity/Elliptic/Viscosity/LocalMax.lean` — Apply the same known Mathlib API change to a downstream caller.
- `PDEResLib/EllipticRegularity/Elliptic/Viscosity/MeasureEstimate.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/EllipticRegularity/Elliptic/Viscosity/PointEstimate.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/EllipticRegularity/Elliptic/Viscosity/Pucci.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/EllipticRegularity/Elliptic/Viscosity/WeakHarnack.lean` — Apply the same known Mathlib API change to a downstream caller.
- `PDEResLib/EllipticRegularity/Geometry.lean` — Use the current measurability arguments for measure operations.
- `PDEResLib/EllipticRegularity/Harnack.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/EllipticRegularity/Kinetic/KernelConvolution.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/EllipticRegularity/Nonlocal/Energy/LocalBound.lean` — Give Lean explicit expressions for elaboration and congruence.
- `PDEResLib/EllipticRegularity/Nonlocal/Viscosity/NonlocalABP.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/EllipticRegularity/Nonlocal/Viscosity/Operator.lean` — Use the current measurability arguments for measure operations.
- `PDEResLib/EllipticRegularity/Parabolic/Euclidean/Sobolev.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/EllipticRegularity/Parabolic/Oscillation.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/EllipticRegularity/Parabolic/Strip.lean` — Supply the domain and membership types for continuous maps or set inclusions.
- `PDEResLib/EllipticRegularity/Tail/Fractional.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/Coercivity/InterpB.lean` — Verify the declaration-scoped heartbeat setting.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/Coercivity/PrincipalPart.lean` — Verify the declaration-scoped heartbeat setting.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/Coercivity/Theorem42.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/Compact/Proof.lean` — Adapt bundled maps or coordinate operations to the current API.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/L2Energy.lean` — Give the integral or operator congruence explicit functions.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/Main.lean` — Supply scalar continuity for the completed Hilbert space.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/ModifiedProfile.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/Operator.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/Radialize/Norm.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/Semigroup/Estimates.lean` — Supply scalar continuity for the completed Hilbert space.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/Semigroup/FarField.lean` — Supply scalar continuity for the completed Hilbert space.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/Semigroup/Generation.lean` — Supply scalar continuity for the completed Hilbert space.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/Space.lean` — Handle proof elaboration timeouts locally.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/TimeDependent.lean` — Give the integral or operator congruence explicit functions.
- `PDEResLib/FluidEquations/Euler/Compressible/Implosion/LinearStability/Weights/Profile.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/FluidEquations/Euler/Incompressible/LocalExistence/LinearizedTorusHs/Existence.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/FluidEquations/Euler/Incompressible/LocalExistence/LinearizedTorusHs/Transport.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/FluidEquations/Euler/Incompressible/LocalExistence/LinearizedTorusHs/Uniqueness.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/FluidEquations/Euler/Incompressible/LocalExistence/TorusHs/Difference.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/FluidEquations/Euler/Incompressible/LocalExistence/TorusHs/Space.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/FluidEquations/Euler/Incompressible/LocalExistence/TorusHs/Uniqueness.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/FluidEquations/NavierStokes/Incompressible/LocalExistence/TorusHs/Difference.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/FluidEquations/NavierStokes/Incompressible/LocalExistence/TorusHs/Linearized.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/FluidEquations/NavierStokes/Incompressible/LocalExistence/TorusHs/Uniqueness.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/FluidEquations/NavierStokes/Incompressible/SpectralMethod/FourierGalerkinTorus/Error.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Galerkin/Elliptic/GalerkinElliptic.lean` — Give Lean explicit expressions for elaboration and congruence.
- `PDEResLib/Galerkin/Hyperbolic/FirstOrder/GalerkinSystem.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/Galerkin/Hyperbolic/FirstOrder/Pointwise.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Galerkin/Hyperbolic/SecondOrder/EnergyBound.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Galerkin/Hyperbolic/SecondOrder/GalerkinSystem.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/Galerkin/Hyperbolic/SecondOrder/Uniqueness.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Galerkin/Parabolic/EnergyBound.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Galerkin/Parabolic/Existence.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/Galerkin/Parabolic/GalerkinSystem.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Linear/Hk/Friedrichs.lean` — Use the original-seminorm box-kernel bound via the measurable convolution error.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Linear/Hk/Mollifier.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Linear/L2/Friedrichs.lean` — Use the original-seminorm box-kernel bound via the measurable convolution error.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Linear/L2/Generation.lean` — Separate the closed-graph dissipation proof from the concrete L² operator.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Linear/WeightedL2/Generation.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Quasilinear/Basic.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Quasilinear/Continuation/BlockEnergy.lean` — Qualify the library’s Bessel potential space and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Quasilinear/Continuation/LipNorm.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Quasilinear/Continuation/TameEnergy.lean` — Use the current finiteness criterion for MemLp and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Quasilinear/Energy.lean` — Qualify the library’s Bessel potential space.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Quasilinear/EnergyIdentity.lean` — Use typed smooth slices and profile the remaining dominated differentiation proof.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Quasilinear/LocalExistence/Difference.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Quasilinear/LocalExistence/DomainOfDependence.lean` — Pin down continuity or measurability arguments for elaboration.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Quasilinear/LocalExistence/Linear.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Quasilinear/LocalExistence/Pointwise.lean` — Qualify the library’s Bessel potential space.
- `PDEResLib/HyperbolicEquations/SymmetricSystems/Quasilinear/LocalExistence/Uniqueness.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/AveragingLemma/DerivativeSource.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/AveragingLemma/FrequencyMode.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/AveragingLemma/TensorTransport.lean` — Scope the elaboration budget to the proof that exceeded the default limit.
- `PDEResLib/KineticTheory/AveragingLemma/TransportMode.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/KineticTheory/AveragingLemma/WeakSolutionBridge.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/CollisionGeometry/CarlemanRepresentation.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/CollisionGeometry/CollisionInvariants.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/CollisionGeometry/SmulAddNormSmul.lean` — Use explicit continuity of the real cosine and square-root terms.
- `PDEResLib/KineticTheory/Boltzmann/CollisionGeometry/SphereSlicing.lean` — Give the slice map an explicit type before composing its measurability proof.
- `PDEResLib/KineticTheory/Boltzmann/Cutoff/Linearized/BoundedCollisionModel.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/MacroMicro/IntegratedInteraction.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/MacroMicro/MomentInteractionTime.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/MacroMicro/PolynomialBasis.lean` — Adapt bundled maps or coordinate operations to the current API.
- `PDEResLib/KineticTheory/Boltzmann/MacroMicro/StressPairing.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/MacroMicro/WeakMomentProduct.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/AngularKernel/SegmentMoments.lean` — Pin down continuity or measurability arguments for elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/BobylevFormula/KineticFactor.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/CancellationLemma/Cancellation.lean` — Turn set containment into an a.e. comparison explicitly.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/CancellationLemma/CancellationKernelBound.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/CancellationLemma/CancellationMultiplier.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/KineticBlocks/AnnularLowKineticFactor.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/KineticBlocks/AnnularMultipliers.lean` — Prove parameter continuity of the Fourier integrand with explicit continuous compositions.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/KineticBlocks/DyadicKineticFactor.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/KineticBlocks/LocalizedPowers.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/KineticBlocks/ScaledPowerCommutator.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/KineticBlocks/ScaledPowerLocalization.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/CollisionDifferenceMap.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/CompactError.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/Hypocoercivity/GuoModeCollisionBounds.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/Hypocoercivity/GuoModeInstance.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/NullSpace.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/SmallDisplacement/SmallDisplacement.lean` — Pin down continuity or measurability arguments for elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/TripleNormCoercivity/DirichletForm.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/TripleNormCoercivity/KernelFormDomain.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/TripleNormCoercivity/MixedCancellation.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/TripleNormCoercivity/MixedPairing.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/TripleNormCoercivity/ParticleLower.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/TripleNormCoercivity/SchwartzProjection.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/TripleNormCoercivity/Sobolev.lean` — Qualify the library’s Bessel potential space.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/Linearized/WeightedCoercivity.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs, use the current finiteness criterion for MemLp, and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/NonIsotropicNorm/Carleman/CompactSupportEnergy.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/NonIsotropicNorm/CollisionEnergy/CollisionDifferenceEnergy.lean` — Give the integral or operator congruence explicit functions.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/NonIsotropicNorm/CollisionEnergy/EnergyDensity.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/NonIsotropicNorm/CollisionEnergy/SchwartzCutoffPairing.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/NonIsotropicNorm/Maxwellian/MaxwellianBackground.lean` — Verify the declaration-scoped heartbeat setting.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/NonIsotropicNorm/Perturbation.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/NonIsotropicNorm/TripleNorm/NonIsotropicEnergyBounds.lean` — Pin down continuity or measurability arguments for elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/NonIsotropicNorm/TripleNorm/NonIsotropicSobolev.lean` — Qualify the library’s Bessel potential space, use the current finiteness criterion for MemLp, and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/CommutatorAngularCancellation.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/CommutatorEstimate.lean` — Qualify the library’s Bessel potential space and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/CommutatorFar.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/CommutatorNorms.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs, use the current finiteness criterion for MemLp, and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/NearVelocity/Gain.lean` — Qualify the library’s Bessel potential space.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/NearVelocity/RadialDensity.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/NearVelocity/TestAbsolute.lean` — Qualify the library’s Bessel potential space and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/NearVelocity/TestComparison.lean` — Qualify the library’s Bessel potential space and verify the declaration-scoped heartbeat setting.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/NearVelocity/TestDiagonal.lean` — Qualify the library’s Bessel potential space and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/NearVelocity/TestDifference.lean` — Qualify the library’s Bessel potential space.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/NearVelocity/TestEnergy.lean` — Qualify the library’s Bessel potential space and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/NearVelocity/TestFrozen.lean` — Qualify the library’s Bessel potential space.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/NearVelocity/TestRadial.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs, qualify the library’s Bessel potential space, and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/NearVelocity/TestRemainder.lean` — Qualify the library’s Bessel potential space and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/Assembly/ComparableBlocks.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/Assembly/UnlocalizedKineticBlocks.lean` — Use the current finiteness criterion for MemLp and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/Assembly/VelocityRates.lean` — Specify the summands in the ENNReal series bounds.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/Calculations/DyadicL1.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/Calculations/IntegralPartition.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/Decompositions/FrequencyDecomposition.lean` — Verify the declaration-scoped heartbeat setting.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SeparatedBlocks/SeparatedBoundedWeight.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SeparatedBlocks/SeparatedCancellationBound.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SeparatedBlocks/SeparatedLowBound.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SeparatedInput/BoundedCutoffInputBound.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SeparatedInput/InputDifferenceBounds.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SeparatedInput/RelativeVelocityPairing.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SeparatedInput/SingularCutoffInputBound.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SeparatedInput/SingularInputDifference.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SmallOutput/FirstOrderCutoffBound.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SmallOutput/FirstOrderVelocityPairing.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SmallOutput/SmallOutputBoundedBlocks.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SmallOutput/SmallOutputBoundedRemainder.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SmallOutput/SmallOutputBoundedWeight.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SmallOutput/SmallOutputLowBound.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/DyadicMethod/SmallOutput/SmallOutputRemainder.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Extension.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Forms/BoundedInput.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Forms/CollisionForm.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Forms/ContinuousForm.lean` — Use the identity scalar homomorphism in the current bundled multilinear map API.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Forms/FormContinuity.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Forms/GaussianTestBound.lean` — Give the integral or operator congruence explicit functions.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Forms/RegularizedDomain.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Forms/WeightedPairing.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/GaussianLocalization/GaussianRedistribution.lean` — Give the integral or operator congruence explicit functions.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/GaussianLocalization/LocalHardy.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs, qualify the library’s Bessel potential space, and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/GaussianLocalization/LocalizedKineticEstimate.lean` — Qualify the library’s Bessel potential space.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/GaussianLocalization/PerturbativeTrilinear.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/GaussianLocalization/RegularKineticEstimate.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/PerturbativeExtension.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/SoftPotentials.lean` — Qualify the library’s Bessel potential space.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/VelocityDomain/FormApproximation.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/VelocityDomain/MaxwellSobolevUpper.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/VelocityDomain/SliceEnergy.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/VelocityDomain/VelocitySpace.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/VelocityDomain/WeightedEnergy.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/WeightedCollision.lean` — Qualify the library’s Bessel potential space and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Boltzmann/NonCutoff/WeakForm/SignedForm.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Boltzmann/WeakSolutions/PhaseEquation.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/KineticTheory/Calculus/PhaseSpace/DerivBounds.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/KineticTheory/Calculus/PhaseSpace/Moments.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/KineticTheory/Calculus/PhaseSpace/Partials.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/KineticTheory/Calculus/PhaseSpace/Symbols.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/KineticTheory/Implosion/Bootstrap/Prop95/EtaLow/LowAux2.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Implosion/Bootstrap/Prop95/Prop95.lean` — Verify the declaration-scoped heartbeat setting.
- `PDEResLib/KineticTheory/Implosion/Bootstrap/Prop95/Prop95Base.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Implosion/Bootstrap/Setup/LEsRegular.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Implosion/Bootstrap/Setup/SystemAux.lean` — Give velocity integrability proofs explicit types and specialize coordinate identities before rewriting.
- `PDEResLib/KineticTheory/Implosion/Bootstrap/Theorem92/FixedPointConv.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/KineticTheory/Implosion/Bootstrap/Theorem92/FixedPointReg.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Implosion/Calculus/CollisionSmooth.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/KineticTheory/Implosion/Calculus/CollisionSmoothPhase.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/KineticTheory/Implosion/Calculus/CollisionWeightedGamma.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/KineticTheory/Implosion/Calculus/Density.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/KineticTheory/Implosion/Calculus/SymbolCalculus.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/KineticTheory/Implosion/Calculus/SymbolCalculusTime.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/KineticTheory/Implosion/CrossTerms/FMBounds.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Implosion/CrossTerms/MicroForcing.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Implosion/CrossTerms/Split.lean` — Extract the Gaussian coefficient bound and profile the remaining projection estimate.
- `PDEResLib/KineticTheory/Implosion/Decomposition.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/KineticTheory/Implosion/EnergyIdentity.lean` — Use typed smooth slices and profile the remaining dominated differentiation proof.
- `PDEResLib/KineticTheory/Implosion/MicroLinear/Leibniz.lean` — Update the proof to the current upstream API or supply explicit Lean types.
- `PDEResLib/KineticTheory/Implosion/MicroLinear/MacroTransportMain.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Implosion/MicroLinear/MacroTransportPt.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Implosion/MicroLinear/MacroTransportTop.lean` — Name the measurability witnesses for the top-term integration by parts.
- `PDEResLib/KineticTheory/Implosion/MicroLinear/PairingSplit.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Implosion/MicroLinear/ProjTransport.lean` — Give Lean explicit expressions for elaboration and congruence.
- `PDEResLib/KineticTheory/Implosion/Spaces/Commutators.lean` — Adjust proof elaboration locally and make arguments explicit.
- `PDEResLib/KineticTheory/Implosion/Spaces/FMComparableAux.lean` — Update the proof to the current upstream API or supply explicit Lean types.
- `PDEResLib/KineticTheory/Implosion/Spaces/MacroPointwise.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/KineticTheory/Implosion/Spaces/ProfileBounds.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/KineticTheory/Implosion/Spaces/ProjMacroAux.lean` — Adjust proof elaboration locally and make arguments explicit.
- `PDEResLib/KineticTheory/Landau/CollisionLeibniz.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/KineticTheory/Landau/Conservation.lean` — Adjust proof elaboration locally and make arguments explicit.
- `PDEResLib/KineticTheory/Landau/GammaContinuity.lean` — Update the proof to the current upstream API or supply explicit Lean types.
- `PDEResLib/KineticTheory/Landau/Implosion/Bridge/A2/A2Assembly.lean` — Supply scalar continuity for the completed Hilbert space.
- `PDEResLib/KineticTheory/Landau/Implosion/Bridge/A2/A2Linear.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Landau/Implosion/Bridge/A2/A2Main.lean` — Supply scalar continuity for the completed Hilbert space.
- `PDEResLib/KineticTheory/Landau/Implosion/Bridge/A2/Representation/A2Repr.lean` — Adapt bundled maps or coordinate operations to the current API.
- `PDEResLib/KineticTheory/Landau/Implosion/Bridge/A2/Representation/A2Sobolev.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/KineticTheory/Landau/Implosion/Bridge/A2/Semigroup/A2Ode.lean` — Supply scalar continuity for the completed Hilbert space.
- `PDEResLib/KineticTheory/Landau/Implosion/Bridge/A2/Semigroup/A2OrbitFun.lean` — Supply scalar continuity for the completed Hilbert space.
- `PDEResLib/KineticTheory/Landau/Implosion/Bridge/Density.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Landau/Implosion/Bridge/Fields.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Landau/Implosion/Bridge/FiniteRank.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/Landau/Implosion/Bridge/MomentIdentity/MacroMoments.lean` — Adjust proof elaboration locally and make arguments explicit.
- `PDEResLib/KineticTheory/Landau/Implosion/Bridge/MomentIdentity/MacroSpace.lean` — Give the integral or operator congruence explicit functions.
- `PDEResLib/KineticTheory/Landau/Implosion/Construction/Augmented/AugmentedBounds.lean` — Give the integral or operator congruence explicit functions.
- `PDEResLib/KineticTheory/Landau/Implosion/Construction/Background.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Landau/Implosion/Construction/DerivAux.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/KineticTheory/Landau/Implosion/Construction/RegularFamily/RfFamilyMicro.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Landau/Implosion/Construction/SmoothAway.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Landau/Implosion/Construction/Solution.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Landau/Implosion/LocalExistence/ComparisonCont.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Landau/Implosion/LocalExistence/Lemma104.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/Landau/Implosion/MicroCollision.lean` — Give the integral or operator congruence explicit functions.
- `PDEResLib/KineticTheory/Landau/Implosion/SliceEmbedding.lean` — Update the proof to the current upstream API or supply explicit Lean types.
- `PDEResLib/KineticTheory/Landau/KernelHessian.lean` — Adjust proof elaboration locally and make arguments explicit.
- `PDEResLib/KineticTheory/Landau/MaxwellianEquilibrium.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/KineticTheory/Landau/SchwartzContinuity.lean` — Update the proof to the current upstream API or supply explicit Lean types.
- `PDEResLib/KineticTheory/Landau/Trilinear/SigmaNorm.lean` — Handle proof elaboration timeouts locally.
- `PDEResLib/KineticTheory/WeakSolutions/DampedEnergy.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/WeakSolutions/Regularization.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/KineticTheory/WeakSolutions/Renormalization/Damped.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/WeakSolutions/Renormalization/Energy.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/KineticTheory/WeakSolutions/SliceEmbedding.lean` — Use the current finiteness and a.e. strong measurability API for membership in Lᵖ.
- `PDEResLib/KineticTheory/WeakSolutions/TestConvolution.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/Calculus/Contrib/B46/Ref/Background/CalculusMeasureTheory/L2ProductConvergence.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/Calculus/Cutoffs/SmoothApprox.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/Calculus/DivergenceTheorem/Library/DivergenceTheorem.lean` — Scope the elaboration budget to the proof that exceeded the default limit.
- `PDEResLib/Toolkit/Calculus/DivergenceTheorem/Library/DivergenceTheoremApparatus.lean` — Adjust proof elaboration locally and make arguments explicit.
- `PDEResLib/Toolkit/Calculus/Gluing/ForwardInterpolation.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/Toolkit/Calculus/Gluing/JointBorel.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/Calculus/Gluing/JointGluing.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/Calculus/GraphHausdorffMeasure/Library/HypersurfaceIntegration.lean` — Supply the a.e. measurability argument for the map of a scaled measure.
- `PDEResLib/Toolkit/Calculus/Library/PoissonKernelHalfSpace.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/Calculus/Library/RealAnalyticFunctions.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/BMO/Basic.lean` — Use the current finiteness and a.e. strong measurability API for membership in Lᵖ.
- `PDEResLib/Toolkit/FunctionSpaces/BMO/CalderonZygmund.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/BMO/JohnNirenberg.lean` — Pass the measurability of translation to the measure-map scalar identity.
- `PDEResLib/Toolkit/FunctionSpaces/BMO/Riesz.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Besov/LittlewoodPaley/BesselSymbol.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Besov/LittlewoodPaley/Multiplier.lean` — Use current Lp accessors and the measurable scalar product form of Hölder.
- `PDEResLib/Toolkit/FunctionSpaces/Besov/Paraproduct/Commutator.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/FunctionSpaces/Besov/Paraproduct/Function.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Besov/Paraproduct/Moments.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Besov/Paraproduct/Support.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Besov/Space/Basic.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Besov/Space/Complete.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Besov/Space/Embeddings.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Besov/Space/L2.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Besov/Space/Lifting.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Besov/Space/SchwartzFrequencyNorm.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Holder/Library/HolderSpaces.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Distribution/Basic.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Distribution/TemperedReal.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Dual/Characterization.lean` — Update the proof to the current upstream API or supply explicit Lean types.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Euclidean/Norm.lean` — Adapt the extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Frobenius.lean` — Transport the existing scalar action via the additive equivalence API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean` — Preserve the original integral seminorm on arbitrary functions and bridge to the current norm where measurability is available.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/MemWkp.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/MemWkpDeriv.lean` — Adapt extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Space.lean` — Use the current finiteness and a.e. strong measurability API for membership in Lᵖ.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/WeakDeriv.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/WeakDerivatives/LaplacianHessian.lean` — Preserve the original integral seminorm on arbitrary functions or justify conversion for measurable data.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Zero.lean` — Preserve the original integral seminorm on arbitrary functions and bridge to the current norm where measurability is available.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Embeddings/Basic.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Fourier.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Homogeneous/Basic.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Identification/IntegerOrder.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Identification/IntegrationByParts.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Identification/WeakDeriv.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Multipliers/Basic.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Products/Basic.lean` — Preserve the weighted integral norm identity and use the measurable bridge in convolution estimates.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Products/Commutator.lean` — Use the measurable weighted norm identity and the current sum and membership APIs.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Products/Multiplication.lean` — Use measurability of the positive convolution and its factors in the L² identities.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Real.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Space.lean` — Transport the existing scalar action via the additive equivalence API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/VectorField.lean` — Use measurability of the Fourier representative for the weighted Fatou estimate.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/Conjugation.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/DyadicPartition.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/DyadicProfile.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/Modulation.lean` — Use continuity of the weighted short-time transform to identify the two seminorms.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/OrderEquivalence.lean` — Use the weighted-square identity for a measurable Fourier transform.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/Space.lean` — Transport the existing scalar action via the additive equivalence API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Approximation/Density.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Approximation/Dilation/Continuity.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Approximation/Dilation/Convex.lean` — Use the measurable Sobolev pullback and bridge the dilation and exhaustion estimates to the integral seminorm.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Approximation/Interior.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Approximation/SegmentCondition.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Approximation/StarShaped.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Approximation/Translation/ShiftedMollification.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/ChainRule.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/ChainRuleZero.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/ChangeOfVariables/Diffeo.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/ChangeOfVariables/DiffeoHigher.lean` — Use the finite-product inequality for nonnegative factors.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/ChangeOfVariables/DiffeoSpace.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/ChangeOfVariables/Linear.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/ChangeOfVariables/Lp.lean` — Use the current finiteness and a.e. strong measurability API for membership in Lᵖ.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/DifferenceQuotients/Converse.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/DifferenceQuotients/Segment.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Lattice/Zero.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Leibniz/Leibniz.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Leibniz/ProductRule.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Leibniz/Space.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Mollification/Basic.lean` — Use the current MemLp accessors for weak derivatives and mollification.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Mollification/Friedrichs.lean` — Keep the original seminorm in the pointwise box-kernel estimate for arbitrary functions.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Mollification/KernelBounds.lean` — Use convolution measurability and the current norm-sum API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Mollification/Smoothing.lean` — Isolate Fubini for weighted segments and use local continuity of the derivative.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Product/Sobolev.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/TranslationEstimate.lean` — Use local continuity and measure-preserving translation to establish measurability before expanding the norm.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Truncation.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Compactness/Ball.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Compactness/Cone/Discretization.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Compactness/Cone/Rellich.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Compactness/Constancy.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Compactness/Convex.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Compactness/Criteria.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Compactness/TotallyBounded.lean` — Supply measurability of the Lp representatives and the compactly supported indicator.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Compactness/Vanishing.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Compactness/Weak/Sobolev.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Compactness/Zero.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Contrib/B1/EllipticRegularity.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/DifferenceQuotients/Library/DifferenceQuotients.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Domains/Boundary/AreaFormula.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Domains/Boundary/Sphere.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Domains/GraphCoordinates.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Cone/Averaging.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Cone/AveragingLp.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Cone/RieszPotential.lean` — Prove measurability of the restricted lower integral before invoking the norm identities.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/GradientInterpolation/Basic.lean` — Adapt extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/GradientInterpolation/Lp.lean` — Adapt extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Hardy/Ball.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Hardy/Basic.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/HigherOrder.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Holder/Basic.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Holder/OscillationEstimate.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/HolderSobolevPairing.lean` — Use the current finiteness criterion for MemLp and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Parabolic.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Representatives/LipschitzDomain.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Representatives/LipschitzLocal.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Sharpness/LogLogCounterexample.lean` — Use the current finiteness and a.e. strong measurability API for membership in Lᵖ.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Sharpness/RadialPower.lean` — Adapt extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/SobolevInequality/Basic.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/SobolevInequality/Euclidean.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/SobolevInequality/GagliardoNirenberg.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/SobolevInequality/HolderPairing.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/SobolevInequality/OneDimensional.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/SobolevInequality/Support.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/SobolevInequality/TestFunctionBound.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/Density.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/Multiplier.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/SmoothMultiplier.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Compactness/Rellich.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Cone/Embedding.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Defs.lean` — Preserve the original integral seminorm on arbitrary functions and bridge to the current norm where measurability is available.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Embeddings/Holder.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Embeddings/SobolevInequality.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Extension/Harmonic.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Extension/HarmonicPrelim.lean` — Adapt extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Fourier/Basic.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Fourier/Kernel.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Fourier/SpaceReal.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/Basic.lean` — Use the original seminorm expansion in the arbitrary-function Lyapunov bound.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/Lyapunov.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/NearPart.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/TranslationEstimate.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean` — Preserve the original integral seminorm on arbitrary functions and bridge to the current norm where measurability is available.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/DirichletBoundaryRegularityApparatus.lean` — Update the proof to the current upstream API or supply explicit Lean types.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/FlatChartRegularity.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/FourierSobolevApparatus.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/FractionalSobolev.lean` — Preserve the original integral seminorm on arbitrary functions or justify conversion for measurable data.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/GradientInterpolation.lean` — Update finite sums or products to the current Mathlib lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/HigherOrderSobolev.lean` — Adapt extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/HomogeneousSobolev.lean` — Preserve the original integral seminorm on arbitrary functions or justify conversion for measurable data.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/RellichKondrachovC1.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/SmoothDomains.lean` — Pass the dependent family of coordinate types to the current derivative lemma.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/SobolevBallExtension.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/SobolevC1Extension.lean` — Apply the same known Mathlib API change to a downstream caller.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/SobolevCalculus.lean` — Use the current upstream proof signature or supply explicit types for Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/SobolevEmbeddingApparatus.lean` — Adapt the extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Poincare/Compactness/Abstract.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Poincare/Mean/Basic.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Poincare/Mean/Isoperimetric.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Poincare/Mean/PotentialEstimate.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Poincare/Measure/ScaleInvariant.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Poincare/Slab.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Poincare/Zero.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Torus/Basic.lean` — Transport the existing scalar action via the additive equivalence API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Torus/Lift.lean` — Use the current measurability arguments for measure operations.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Torus/WeakDeriv.lean` — Use the current measurability arguments for measure operations.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Traces/ChartInequality.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Traces/Kernel.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Traces/Operator.lean` — Preserve the original integral seminorm or bridge it to Mathlib on measurable inputs, use the current finiteness criterion for MemLp, and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Weighted/Density.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Weighted/Multiplier.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Weighted/Rellich.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Weighted/Space.lean` — Adapt the extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Weighted/SqrtIso.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Weighted/TestFunction.lean` — Adapt the extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/Toolkit/FunctionSpaces/Sobolev/Weighted/Weight.lean` — Use the current measurability arguments for measure operations.
- `PDEResLib/Toolkit/FunctionSpaces/TimeDependent/Basic.lean` — Adapt the extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/Toolkit/FunctionSpaces/TimeDependent/JointLp.lean` — Use the current finiteness and a.e. strong measurability API for membership in Lᵖ.
- `PDEResLib/Toolkit/FunctionSpaces/TimeDependent/LionsMagenes.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/FunctionSpaces/TimeDependent/Reflection.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/FunctionalAnalysis/FixedPoint/Brouwer/NoRetraction.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionalAnalysis/Hypocoercivity/WholeSpaceDecay.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionalAnalysis/Library/IntegralOperatorsL2.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/Toolkit/FunctionalAnalysis/Library/LpDuality.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionalAnalysis/Operators/StrongConvergence.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionalAnalysis/Semigroup/Approximation/ProductFormula.lean` — Use the current upstream proof signature or supply explicit types for Lean elaboration.
- `PDEResLib/Toolkit/FunctionalAnalysis/Semigroup/Approximation/TrotterKato.lean` — Adjust proof elaboration locally and make arguments explicit.
- `PDEResLib/Toolkit/FunctionalAnalysis/Semigroup/Basic.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionalAnalysis/Semigroup/CauchyProblem/DuhamelMildSolutionTimeDependent.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionalAnalysis/Semigroup/CauchyProblem/Inhomogeneous.lean` — Supply the domain and membership types for continuous maps or set inclusions.
- `PDEResLib/Toolkit/FunctionalAnalysis/Semigroup/Constructions/IsometryGroup.lean` — Use the current upstream proof signature or supply explicit types for Lean elaboration.
- `PDEResLib/Toolkit/FunctionalAnalysis/Semigroup/Constructions/Multiplication.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionalAnalysis/Semigroup/Generator.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionalAnalysis/Semigroup/Perturbation/Bounded.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionalAnalysis/Semigroup/Perturbation/Compact.lean` — Supply the domain and membership types for continuous maps or set inclusions.
- `PDEResLib/Toolkit/FunctionalAnalysis/Semigroup/Resolvent.lean` — Handle proof elaboration timeouts locally.
- `PDEResLib/Toolkit/FunctionalAnalysis/Semigroup/Stability/CompactPerturbation.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionalAnalysis/Semigroup/Stability/Enlargement.lean` — Supply the domain and membership types for continuous maps or set inclusions.
- `PDEResLib/Toolkit/FunctionalAnalysis/WeakConvergence/LpWeakSequentialCompactness.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/FunctionalInequalities/Library/SobolevEmbeddings.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/HarmonicAnalysis/CalderonZygmund/CalderonZygmundLaplacianMollification.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/HarmonicAnalysis/CalderonZygmund/SingularIntegralHolderWholeSpace.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/HarmonicAnalysis/Contrib/B273/Ref/LittlewoodPaleyRef.lean` — Pass null measurability to the indicator norm lemma.
- `PDEResLib/Toolkit/HarmonicAnalysis/Contrib/B46/Ref/Background/HarmonicAnalysis/BernsteinL2.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/HarmonicAnalysis/Contrib/B46/Ref/Background/HarmonicAnalysis/ConvolutionL2Fourier.lean` — Adapt extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/Toolkit/HarmonicAnalysis/Contrib/B46/Ref/Background/HarmonicAnalysis/FourierMultiplierL2.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/HarmonicAnalysis/Fourier/ConvolutionL2Fourier.lean` — Preserve the original integral seminorm on arbitrary functions or justify conversion for measurable data.
- `PDEResLib/Toolkit/HarmonicAnalysis/Fourier/FourierL2CompLp.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/HarmonicAnalysis/Fourier/RadialMultiplierProfile.lean` — Use continuity of the Schwartz functions for the norm congruence.
- `PDEResLib/Toolkit/HarmonicAnalysis/Fourier/ShortTimeFourier.lean` — Bridge the Schwartz Plancherel norms and make Fourier inversion congruence explicit.
- `PDEResLib/Toolkit/HarmonicAnalysis/Interpolation/WeakLpNorm.lean` — Update the proof to the current upstream API or supply explicit Lean types.
- `PDEResLib/Toolkit/HarmonicAnalysis/Library/CalderonZygmundLaplacian.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/Toolkit/HarmonicAnalysis/Library/FourierMultipliers.lean` — Update the proof to the current upstream API or supply explicit Lean types.
- `PDEResLib/Toolkit/HarmonicAnalysis/Library/FourierTransform.lean` — Preserve the original integral seminorm on arbitrary functions or justify conversion for measurable data.
- `PDEResLib/Toolkit/HarmonicAnalysis/Library/LittlewoodPaleyBesov.lean` — Keep the integral formula in both arbitrary-function dyadic seminorm definitions.
- `PDEResLib/Toolkit/HarmonicAnalysis/Library/SchwartzParametricFamilies.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/HarmonicAnalysis/Library/SingularIntegrals.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/Toolkit/HarmonicAnalysis/LittlewoodPaley/BernsteinL2.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/Toolkit/HarmonicAnalysis/LittlewoodPaley/DifferentiatedBernstein.lean` — Supply the measurability of derivatives and update the norm, sum, and endpoint arguments.
- `PDEResLib/Toolkit/HarmonicAnalysis/Multipliers/BoundedMultiplierLpTruncation.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/HarmonicAnalysis/Multipliers/ConvolutionMultiplierCompact.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/HarmonicAnalysis/Multipliers/EllipticSymbol.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/HarmonicAnalysis/Multipliers/FourierCutoffApproxIdentity.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/HarmonicAnalysis/Multipliers/FourierMultiplierL2.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/HarmonicAnalysis/Multipliers/GaussianKernelOperator.lean` — Use the current finiteness criterion for MemLp and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/HarmonicAnalysis/Multipliers/Mikhlin/Basic.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/HarmonicAnalysis/Potential/MaximalFunction.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/HarmonicAnalysis/Schwartz/ScaledSchwartzKernel.lean` — Supply continuity of the dilated Schwartz kernel and use the new MemLp accessor.
- `PDEResLib/Toolkit/MeasureTheory/Convolution/ApproximateIdentity.lean` — Use the new MemLp accessors and norm triangle inequalities.
- `PDEResLib/Toolkit/MeasureTheory/Convolution/Mollifier.lean` — Preserve the private bounded-kernel estimate for arbitrary kernels and bridge the smooth derivative application.
- `PDEResLib/Toolkit/MeasureTheory/Convolution/YoungENNReal.lean` — Use Fubini measurability for lower-integral convolution and preserve the original seminorm of the arbitrary bounded output.
- `PDEResLib/Toolkit/MeasureTheory/Convolution/YoungInequality.lean` — Keep the public scalar wrappers on the temporary v4.33 seminorm until the conversion phase.
- `PDEResLib/Toolkit/MeasureTheory/Convolution/YoungInterpolation.lean` — Prove measurability of translated slices and use the real operator norm bound for Minkowski.
- `PDEResLib/Toolkit/MeasureTheory/Integrals/RadialIntegrals.lean` — Preserve the integral formula on arbitrary functions or convert it on a.e. strongly measurable functions.
- `PDEResLib/Toolkit/MeasureTheory/Kernels/SquareIntegrableKernel.lean` — Preserve the integral seminorm where required and use its equality with Mathlib’s norm for measurable inputs.
- `PDEResLib/Toolkit/MeasureTheory/Library/LpInequalities.lean` — Keep the four Young endpoints on the temporary v4.33 seminorm and adapt the remaining proofs to the current APIs.
- `PDEResLib/Toolkit/MeasureTheory/Lp/LpComplexification.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/MeasureTheory/Lp/LpTensorProduct.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean` — Define the previous integral seminorm and prove its comparison and equality with Mathlib’s norm.
- `PDEResLib/Toolkit/MeasureTheory/Lp/WeightedLpApproximation.lean` — Update MemLp accessors or remove obsolete measurability arguments to the norm triangle inequalities.
- `PDEResLib/Toolkit/ODE/CaratheodoryLpExistence.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/ODE/Existence/AffineCaratheodoryGlobal.lean` — Update finite sums or products to the current Mathlib lemmas.
- `PDEResLib/Toolkit/ODE/Inequalities/GronwallAbsolutelyContinuous.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/OptimalTransport/Brenier.lean` — Use the current measurability arguments for measure operations.
- `PDEResLib/Toolkit/OptimalTransport/CyclicalMonotone.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/OptimalTransport/Existence.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/BoundaryValueProblems/Dirichlet/DirichletPrinciple.lean` — Update the proof to the current upstream API or supply explicit Lean types.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/BoundaryValueProblems/Dirichlet/PLaplacianEigenvalueBound.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/BoundaryValueProblems/Dirichlet/PoissonWeakSolution.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/BoundaryValueProblems/Neumann/MixedDirichletNeumannLaxMilgram.lean` — Use the current finiteness criterion for MemLp and supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/BoundaryValueProblems/Neumann/NeumannWeakForm.lean` — Handle proof elaboration timeouts locally.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/BoundaryValueProblems/Robin/RobinWeakSolution.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/DivergenceForm/CaccioppoliInequality.lean` — Turn set containment into an a.e. comparison explicitly.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/DivergenceForm/DivergenceFormWeakSolution.lean` — Update finite sums or products to the current Mathlib lemmas.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/DivergenceForm/LaplacePotentialLaxMilgram.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/Laplace/Green/Ball.lean` — Update the proof to the current upstream API or supply explicit Lean types.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/Laplace/HalfSpace/PoissonIntegral.lean` — Use typed measurable kernels and the current norm estimates for translated data.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/Laplace/HalfSpace/PoissonKernel.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/Laplace/HalfSpace/Reflection.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/Laplace/Harmonic/Estimates.lean` — Turn set containment into an a.e. comparison explicitly.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/Laplace/Identities/EigenfunctionLift.lean` — Update finite sums or products to the current Mathlib lemmas.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/Laplace/MaximumPrinciple/Weak.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/Laplace/MeanValue/Smoothness.lean` — Turn set containment into an a.e. comparison explicitly.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/Laplace/Weyl.lean` — Turn set containment into an a.e. comparison explicitly.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Elliptic/Library/SobolevSpaces.lean` — Update the proof for the current upstream signature or Lean elaboration.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Hyperbolic/Library/ConservationLaws.lean` — Use the current upstream proof signature or supply explicit types for Lean elaboration.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Parabolic/DirichletDriftUniqueness.lean` — Scope the elaboration budget to the proof that exceeded the default limit.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Parabolic/DynamicBoundaryEnergy.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Parabolic/Heat/HeatBallWeightConstant.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Parabolic/Heat/HeatMaximumPrinciple.lean` — Use typed linear map precomposition and restrict the space-time maximum via MapsTo.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Parabolic/Heat/HeatMaximumPrincipleSlice.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Parabolic/Heat/HeatSolution.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Parabolic/Heat/Library/HeatKernelEstimatesND.lean` — Specify the functions and scalar types used by the derivative rules.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Parabolic/Regularity/Contrib/B1/ParabolicRegularity.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/PDE/ClassicalPDE/Parabolic/RobinHeatUniqueness.lean` — Scope the elaboration budget to the proof that exceeded the default limit.
- `PDEResLib/Toolkit/PDE/Continuation/DampedQuadraticExample.lean` — Diagnose elaboration and supply explicit arguments where needed.
- `PDEResLib/Toolkit/PDE/Hypocoercivity/EntropyDecay.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/PDE/LinearEvolution/Duality/BackwardEstimate.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/Toolkit/PDE/LinearEvolution/Duality/DualityExistence.lean` — Adapt the proof to the current Mathlib signature or Lean elaboration.
- `PDEResLib/Toolkit/PDE/LinearEvolution/Duality/EnergyEstimate.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/PDE/LinearEvolution/Duality/EnergyLimit.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/PDE/LinearEvolution/Duality/Limit.lean` — Use the current convergence-in-measure theorem.
- `PDEResLib/Toolkit/PDE/LinearEvolution/Duality/Truncation.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/PDE/LinearEvolution/Duality/ViscousExistence.lean` — Update the measurability, membership, or extended norm arguments for Mathlib v4.36.
- `PDEResLib/Toolkit/PDE/LinearEvolution/MildEnergy.lean` — Scope the elaboration budget to the proof that exceeded the default limit.
- `PDEResLib/Toolkit/PDE/LinearEvolution/Positivity/ChainRule.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/PDE/LinearEvolution/Positivity/Stampacchia.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/PDE/LinearEvolution/Setting.lean` — Adapt extended seminorm and Lᵖ membership proofs to the current API.
- `PDEResLib/Toolkit/PDE/LinearEvolution/Uniqueness.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/PDE/WeakSolutions/RegularizedEnergy.lean` — Supply a.e. strong measurability to the current norm lemmas.
- `PDEResLib/Toolkit/PDE/WeakSolutions/SpatialPrinciple.lean` — Update the proof for the current Mathlib signature or Lean elaboration.
