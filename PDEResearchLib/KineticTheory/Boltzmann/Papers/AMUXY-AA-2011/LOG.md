# AMUXY AA 2011 formalization log

## 2026-12-05 23:50 Vancouver time · Phase 0

- Started after the JFA Phase 8 checkpoint. Read this ROADMAP, including the
  22:10 §R note, and the weak-solutions, continuation and hypocoercivity framework
  READMEs. The collision kernel uses the Stage B library bundle.
- The user approved integer Sobolev order for both AA Theorem 1.1 and ARMA
  Theorem 1.3. The theorem uses `k : ℕ` and `6 ≤ k`. This is a restriction
  of the real orders allowed by the printed statement.
- The JFA finite form-domain coercivity includes hard potentials.
  The audit distinguishes it from the hard phase-space graph density
  still required in Phase 1. The He upper bound and the weak truncation
  theorem do not give AA's cited bracket-kernel Sobolev operator estimate.
- For the auxiliary test space, the transport weight increment of one
  power needs to be increased when `s + γ/2 > 1` to accommodate the
  collision form. The solution energy weight remains the paper's fixed
  exponent. This will be reflected in the Phase 1 statement proposal.

## 2026-12-05 23:50 Vancouver time · Phase 0 checkpoint

- Re-read §R. The kernel module and its two range lemmas build at default
  heartbeats and pass the standard linters. The setup, dependency audit,
  and approved order are recorded in README.md and STATEMENTS.tsv.
- Next is the fixed-weight space and its hard-potential graph density.

## 2026-12-05 23:59 Vancouver time · Phase 1 checkpoint

- Re-read §R and the README. The fixed-weight spaces, dense collision graph,
  test inclusion, transport map and quasi-skew form have built.
  Proposition 2.2 controls the weighted cutoff remainder in both cutoff
  convergence and compact mollification. The parts generalized from JFA's
  regularized test and density arguments are candidates for promotion.
- Phase 1 added 727 Lean lines, bringing the AA folder to 750 Lean lines.
  All six Lean modules passed the standard linters. The test embedding,
  its dense range, and the quasi-skew form use only propext, Classical.choice,
  and Quot.sound.
- The proposed Theorem 1.1 statement in README.md elaborates. Requested
  the user's approval before Phase 3. Independent §2 work can proceed.

## 2026-12-06 00:15 Vancouver time · Theorem 1.1 statement approved

- The user approved the Phase 1 statement in README.md. Start the local solver
  after the remaining velocity estimates. The test weight increment for the
  collision graph is an auxiliary regularity choice.

## 2026-12-06 00:27 Vancouver time · §R re-read

- Re-read §R and the README. The 00:23 note sets the next stop at the Phase 5
  close-out. Wrapped the overlong lines flagged by the 00:25 note.
- Grouped modules as directed in the 00:30 note. `Spaces/` now contains
  FixedSpaces, CoreDensity, DensityApproximation, DensityMultipliers, and
  TestEmbedding. `Section2/` now contains CutoffPairing, GaussianCollision,
  GaussianDifference, GaussianCancellation, ClippedMoment, MomentIntegrals,
  RadialMoment, and VelocityEstimates. Paths changed without renaming any
  declarations. Kernel stays at the top level.

## 2026-12-06 00:35 Vancouver time · Phase 2 checkpoint

- Re-read §R and the README. The move to subfolders is complete and the rebuilt
  paths pass the standard Lean linters.
- Propositions 2.1 and 2.3 hold on the finite form domain. Proposition 2.2 reuses
  the shared full hard-range comparisons. Propositions 2.4 and 2.5 now build
  on the velocity Schwartz core.
- He's exact-power estimate replaces the cited ARMA 2010 (2.1) for the
  Gaussian-input term of Proposition 2.4. Hard-potential radial bounds
  extend both Gaussian corrections across small relative velocities.
  The resulting bound uses order `2s` and only the first product of
  Proposition 2.4. The paper's stated bound is a corollary.
- Phase 2 adds 1,396 Lean lines in ten files. The four principal declarations
  use propext, Classical.choice, and Quot.sound. The fixed-weight phase-space
  forms in §3 are next, under the approved Theorem 1.1 statement.

## 2026-12-06 01:05 Vancouver time · §R re-read

- Re-read the AA ROADMAP §R and theorem statement in the README. The
  checkpoint remains the full Phase 5 close-out.
- The differentiated Gaussian version of Proposition 2.4 now builds. The
  cutoff splitting reuses Part I's incoming-pair identity, and the
  differentiated Maxwellian correction is controlled by the same clipped
  angular moment and Gaussian test energy.
- The fixed-weight second linearized form (Prop. 3.3), leading first
  linearized diagonal, lower-velocity-order particle forms, and hierarchy
  absorption build. The equivalent Hilbert spaces keep all physical
  representatives and put the hierarchy coefficients in the pivot and
  collision energies. Quasi-skew transport holds for the resulting pivot.
- The unscaled frozen framework instance builds given the two form estimates
  it uses. The scaled first and second linearized forms are being wired into
  one autonomous evolution record. The phase-space nonlinear estimate,
  physical weak identification, and global continuation remain open.

## 2026-12-06 01:35 Vancouver time · §R re-read

- Re-read AA ROADMAP §R and the approved README theorem statement. The
  stopping checkpoint remains the full Phase 5 close-out.
- The autonomous scaled linearized evolution record builds with both
  linearized terms and the quasi-skew transport form. It uses
  `LinearEvolutionData` on the fixed-weight graph.
- For Proposition 3.2, the low-first-input term now reuses Part I's
  differentiated global-range velocity estimate and the hard-range weighted
  velocity (H^1) bound. This covers the near relative-velocity contribution
  through the existing theorem. A separate draft proof of that contribution
  was dropped. The high-first-input term builds using Proposition 2.4 and
  the sharp weight commutator, with a weighted (H^2_v) profile of the
  second input. The spatial slice estimate with two extra x derivatives
  and the weighted product rule build.
- The nonlinear form assembly and Picard limit are in progress. The physical
  weak identification needs the Riesz test argument from Part I adapted to
  positive scalar coefficients and the larger auxiliary test weight.

## 2026-12-06 02:06 Vancouver time · §R re-read

- Read the 01:40 reviewer note. The four lines have been wrapped and the
  Phase 3 modules grouped under `Collision/`, `Evolution/`, and `PhysicalTests/`.
  The Phase 3 stop-and-report threshold is 4,500 Lean lines.
- Proposition 3.2 now builds as a continuous nonlinear form on the scaled
  fixed-weight spaces. The local Picard argument has a verified framework
  solution on each finite interval, for data small enough for that interval.
- The cutoff test identity on smooth inputs and the global energy comparison
  and continuation framework build. The physical weak identification and
  the closed energy inequality of Proposition 4.1 remain in progress.

## 2026-12-06 02:27 Vancouver time · §R re-read and Phase 3 budget

- Read the 02:25 reviewer note. By its count, Phase 3 is around 4,450 of
  the 4,500 Lean lines allowed before the stop-and-report checkpoint.
- The compact test lift, its time derivative and free transport, the
  hard-range cutoff identity on smooth inputs, and continuity of the
  physical pairing with a compact test are verified. The remaining Phase 3
  work is the linearized pairing identity for the Maxwellian slots and
  the final weak equation that combines all the identities. Both proofs
  are drafted. Estimate 20–60 additional lines if the assembly checks
  without changing the interfaces.
- Reuse from Part I includes compact time slices and their Schwartz
  difference quotients, the unscaled transport identity, the variational
  regularity estimate, and the cutoff pivot. The Riesz identity itself
  needs new proof for the positive component coefficients and the larger
  auxiliary weight. The physical collision extension also needs a hard
  range proof because Part I's corresponding continuity bound uses soft
  potentials.

## 2026-12-06 02:35 Vancouver time · §R re-read

- Re-read ROADMAP §R. The 02:25 note sets the standing Phase 3 budget
  checkpoint at 4,500 Lean lines.
- Both linearized collision pairings and the nonlinear pairing now build
  against the lifted compact tests, at the default heartbeat limit. The
  full physical weak equation is at its final assembly check. No extra
  kernel assumption or stronger solution space was introduced.
- The hard-range spatial collision-energy embedding, macro–macro moment
  estimate, integrated energy combination, and autonomous continuation
  from a uniform local energy bound build. The component estimates and
  energy inequalities needed to establish Proposition 4.1 still need to
  be assembled and verified.

## 2026-12-06 02:37 Vancouver time · Phase 3 budget stop

- `Section3/` has 4,131 Lean lines. With the reviewer's estimate of about
  370 lines of growth in `Spaces/`, this crosses 4,500. Counting the two
  new supporting space modules directly gives 425 lines and 4,556
  combined lines. The 02:25 reviewer instruction calls for a stop here.
- The last build reaches the final application of
  `physicalWeakIdentity_of_pairing_agreement`. Its initial term has
  already been converted to the physical test. Its left side still
  needs the `adjointDual` integrand, and two simplifications need to
  evaluate the zero function at time `t` before simplifying the
  resulting addition and subtraction. No analytic lemma is missing
  from the final application. The draft remains in
  `Section3/PhysicalTests/WeakEquation.lean`.
- Checked the axioms of nine verified declarations covering local
  existence, time differentiation of the lift, transport, both kinds
  of collision form, the spatial embedding, the macroscopic collision
  moment, the energy combination, and continuation. Only propext,
  Classical.choice, and Quot.sound were reported. Theorem 1.1 and
  Proposition 4.1 remain open.

## 2026-12-06 03:55 Vancouver time · §R re-read and Phase 3 checkpoint

- Read the 03:40 reviewer decision and the full roadmap again. The user
  approved the Phase 3 overrun. The next scheduled checkpoint is the end
  of Phase 5, with the Phase 4 stop line at 6,000 Lean lines.
- The compact physical weak equation now builds. The final assembly
  identifies each compact Schwartz time slice with the original physical
  test, evaluates the zero source term and combines the weak integrands.
- Phase 3 ends with 4,139 Lean lines under `Section3/` and 425 in the two
  supporting space modules. The isolated check of the physical equation
  completed successfully in 4,021 jobs.

## 2026-12-06 04:25 Vancouver time · §R re-read and Phase 4 progress

- Re-read §R. The 03:40 approval still sets the checkpoint at the end of Phase 5.
  The Phase 4 Lean source is approximately 2.05k lines, within the 6,000-line limit.
- The order-zero graph is dense in compact smooth fields in the hard range. The fixed-weight
  component equation and energy identity are verified. These use the Part I transport
  mollification and the Toolkit energy identity. The proof regularizes in space by convolution
  and truncates velocity in the tests.
- The hard-range Gaussian collision moment estimate follows from Part I's zero-weight
  Schwartz bound and the hard form's convergence along energy approximants. This gives
  ordinary velocity L² on both inputs and suffices for the spatial moment norms in (4.4).
  The hard graph also controls its ordinary energy norm by dissipation.
- The explicit reduction `globalExistence_hard_of_integratedEnergy` builds using the local
  weak solution, autonomous continuation and one common measurable physical representative.
  The open analytic premise is `HasHardIntegratedEnergyEstimate`, the small-data consequence
  of Proposition 4.1. The unconditional theorem is the final checkpoint.
- `Section4/{ComponentEnergy,DerivativeCollision,DerivativeAgreement}.lean` are now under
  `Section4/Tests/`. The plain pairing and Gaussian energy bound from Phase 3 are shared
  by the new tests. The declaration signatures of those helpers are unchanged.
- The default heartbeat limit was exhausted elaborating the component equation and the
  four-way quadratic moment estimate. Their local limits are 500,000. The verified
  component equation builds with that limit.

- The reviewer added a 04:25 note while the progress entry was being written. Re-read it and
  removed both local heartbeat raises. The quadratic moment proof builds at the default limit.
  The component equation's scalar tensor-test substitution has been factored out for a second
  default-limit check. The listed source lines were wrapped. The five-declaration axioms check
  for the physical weak equation, differentiated equation, component energy, spatial moment
  bound and conditional continuation reports only `propext`, `Classical.choice` and `Quot.sound`.

## 2026-12-06 06:28 Vancouver time · §R re-read

- §R still ends the run at the Phase 5 checkpoint, subject to the Phase 4 line limit.
  Both declarations flagged at 04:25 now build at the default heartbeat limit. The shorter
  tensor-test substitution proof brought the component equation under the limit.
- The hard-range quadratic moment source, its time L² bound, and its weak spatial derivative
  rule build. The hard linearized diagonal for unweighted spatial derivatives also builds.
  The hard weighted particle form uses the Part I principal estimate and its triangular
  velocity derivative structure. Plain graph multiplication by the lower velocity weight
  has been generalized to use the collision norm, which covers positive γ.
- Reuse candidates include the tensor-test substitution for scaled weak equations, the
  spatial moment construction with a finite continuous quadratic form, and the continuous
  lower velocity multiplier from the plain collision graph to L².

## 2026-12-06 09:50 Vancouver time · §R re-read

- Re-read §R at 09:43. The Phase 3 overrun approval and the Phase 4 limit still apply.
  The Phase 4 scope is now close to 6,000 lines.
- The projected and mixed inputs of the differentiated nonlinear form build at both
  velocity weights. The purely Gaussian inputs use the spatial product estimate of Part I.
- Gaussian tensor tests pass from compact velocity approximants in the graph and in the
  physical pairing. `fixedSolution_momentPrimitives` now builds on the Phase 3 local
  solution, and `exists_hardIntegratedMacroscopicEstimate` consumes those primitives.
  The tests use the Toolkit's dense separated formulation.
- The integrated microscopic estimates of (4.7)–(4.10) and their combination with the
  macroscopic estimate remain open. `HasHardIntegratedEnergyEstimate` tracks the
  resulting obligation in the continuation argument.

## 2026-12-06 09:53 Vancouver time · Phase 4 line limit

- The fixed-weight linearized collision forms cancel in sum on the Gaussian projection.
  The weighted component estimates and collision tests built at ordinary heartbeats.
- Phase 4 hit 6,000 Lean lines. Line wrapping and removal of a duplicate namespace opening leave
  5,999 lines in `Section4/` and 13,136 Lean lines in the paper folder. The 6,000-line
  stop applies to Phase 4 under §R 03:40.
- The remaining obligations are the integrated microscopic estimates and Proposition 4.1.
  The full Theorem 1.1 checkpoint remains open. `Main.lean` explicitly takes the
  small-data consequence of Proposition 4.1 as a premise.
- The line estimate for the remaining sum, absorption and continuation wiring is
  approximately 500–900 lines bottom-up and 800–1,700 with the project's calibration.
- The isolated build of all AA modules finished successfully in 4,182 jobs. The two modules
  touched by the final formatting pass rebuilt successfully. The ten declarations in
  `AAPhase4Axioms.lean` depend only on `propext`, `Classical.choice` and `Quot.sound`.
  There are no proof placeholders or local heartbeat raises in the AA sources.

### Main declarations

- `fixedSolution_componentTest` at `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Tests/ComponentEquation.lean:46`
- `fixedComponentEnergyBalance` at `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Tests/ComponentBalance.lean:44`
- `fixedSolution_momentPrimitives` at `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Moments/SolutionMoments.lean:22`
- `exists_hardIntegratedMacroscopicEstimate` at `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Interaction/MacroscopicEstimate.lean:104`
- `exists_fixedLinearizedComponent_coercive` at `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/WeightedLinearized.lean:24`
- `exists_fixedNonlinearComponent_le` at `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Nonlinear/ComponentBound.lean:25`
- `fixedLinearizedDerivative_macro_eq_zero` at `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/MacroLinearized.lean:18`
- `globalExistence_hard_of_integratedEnergy` at `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Main.lean:35`

### Phase 4 source files

- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Continuation.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/HardCollisionNorm.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/MacroCoefficientTime.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/MacroComponentPrimitive.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/MacroComponentTest.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/MacroLinearized.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/MicroscopicComponentEnergy.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/SpatialLinearized.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/VelocityRemainder.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/WeightedLinearized.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/WeightedMixed.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/WeightedParticle.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/EnergyCombination.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/EnergyComparison.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Interaction/InteractionRowEstimates.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Interaction/MacroscopicEstimate.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Interaction/MomentumInteraction.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Interaction/ScalarInteraction.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/MacroCollisionMoment.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Moments/CollisionTensorTests.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Moments/DifferentiatedSource.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Moments/InteractionForcing.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Moments/QuadraticSource.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Moments/SeparatedPrimitives.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Moments/SolutionMoments.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Moments/SpatialMomentBound.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Moments/SpatialSource.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Moments/TensorTests.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Moments/TimePrimitives.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Moments/VelocityMomentBound.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Nonlinear/ComponentBound.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Nonlinear/MacroApproximation.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Nonlinear/MacroTrilinear.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Nonlinear/TensorDerivative.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Nonlinear/TensorPairing.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/SpatialEmbedding.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Tests/ComponentBalance.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Tests/ComponentEnergy.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Tests/ComponentEquation.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Tests/ComponentTransport.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Tests/DerivativeAgreement.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Tests/DerivativeCollision.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Tests/DerivativeLinearized.lean`

### Supporting files and checks

- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Main.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/README.md`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/LOG.md`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/STATEMENTS.tsv`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section3/ParticleForm.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section3/MixedLinearized.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section3/PhysicalTests/CollisionAgreement.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section3/PhysicalTests/WeakEquation.lean`
- `.lake/jfa-retrofit/AAPhase4Axioms.lean`
- `.lake/jfa-retrofit/aa-phase4-full.log`
- `.lake/jfa-retrofit/aa-phase4-format-check.log`
- `.lake/jfa-retrofit/aa-phase4-axioms-final.log`

## 2026-12-06 10:13 Vancouver time · §R re-read

- Read the 10:12 approval. Continue through Proposition 4.1 and the unconditional
  Theorem 1.1, with the new Phase 4 stop at 7,700 Lean lines.
- Derive the component equations directly from the physical weak formulation so
  that the integrated energy estimate applies to the domain of its stated premise.
  The physical tensor tests and moment primitives remain candidates for reuse in ARMA.

## 2026-12-06 10:43 Vancouver time · §R re-read

- Re-read the 10:12 note. The 7,700-line approval boundary and Phase 5 checkpoint
  remain in force.
- The compact physical equation gives the differentiated tensor tests on every
  strictly smaller horizon. The restriction avoids imposing any condition on the
  weak solution at the terminal time. This is a reuse candidate for ARMA alongside
  the Schwartz velocity tensor lifting and conserved moment arguments.
- The selected weighted energy gives full weight to the top pure spatial derivative.
  The final functional uses a small coefficient on the weighted energy to absorb
  its spatial errors, in addition to the velocity-order weights from the Toolkit.

## 2026-12-06 11:13 Vancouver time · §R re-read

- Re-read the 10:12 approval and the 10:40 line-length reminder.
- Lean checked the selected weighted work and the spatial work inequalities at default
  heartbeats. The weighted proof isolates the scalar Young inequalities from elaboration of
  the collision spaces, and the spatial proof uses the collision invariant test at order zero.
- The signed work is integrable using the source and component in `L²` in time. This uses
  the same continuous forms as the physical equation and supports reuse of the time
  integration argument with the ARMA energy.

## 2026-12-06 11:23 Vancouver time · Phase 4 complete

The physical weak equation on shorter horizons supplies every differentiated component
identity needed for (4.7)–(4.10). The time work is integrable by duality on the graph.
Spatial collision invariance removes the macroscopic contribution to the order-zero
quadratic test. At top pure spatial order the weighted equation tests the full field.
Elsewhere it tests the microscopic part. The Toolkit's triangular absorption handles the
lower-velocity-order terms.

`exists_hardIntegratedEnergyBound` combines the summed inequalities with the macroscopic
interaction estimate. It uses the essential bound on the fixed-weight Sobolev norm on the
time interval and a dissipation that controls the paper's two dissipative terms.
`exists_hardIntegratedEnergy` absorbs the right-hand side at small energy.
`hasHardIntegratedEnergyEstimate` discharges the continuation premise on the same
physical weak-solution domain. Section 4 finishes at 6,979 Lean lines, below the approved
7,700-line boundary.

### Files

- `Section4/Tests/PhysicalComponent.lean` derives the differentiated tensor tests from the
  compact physical equation.
- `Section4/Moments/TensorTests.lean` exposes coordinates of lifted collision-graph tensors.
- `Section4/Nonlinear/ComponentBound.lean` builds the two bounds on one continuous form.
- `Section4/Nonlinear/ConservationTest.lean` proves vanishing against the order-zero macroscopic
  test.
- `Section4/IntegratedEnergy/ComponentForms.lean` collects the linear and nonlinear forms
  and establishes the time source bound.
- `Section4/IntegratedEnergy/PhysicalBalances.lean` derives the moment and energy identities.
- `Section4/IntegratedEnergy/WeightedWork.lean` proves the selected weighted component
  inequality and bounds the full weighted microscopic norm.
- `Section4/IntegratedEnergy/SpatialWork.lean` proves the spatial inequality.
- `Section4/IntegratedEnergy/IntegratedWeights.lean` sums the weighted estimates and the
  component identities.
- `Section4/IntegratedEnergy/IntegratedEstimate.lean` proves Proposition 4.1 in integrated
  form and the small-data consequence used in the main theorem. The existing definition
  `HasHardIntegratedEnergyEstimate` moved here from `Main.lean`.

The six energy assembly modules moved from `Section4/Energy/` to
`Section4/IntegratedEnergy/` at the final build boundary. Their declaration names are
preserved. For ARMA, reuse candidates include the lifted graph tensor coordinates,
differentiated physical tests, Gaussian moment primitives and weighted sum of integrated
component identities.

## 2026-12-06 11:23 Vancouver time · Phase 5 checkpoint

- `Main.lean` proves `globalExistence_hard` with the approved integer order and weight
  threshold, using the local and global weak-solution framework.
- All 97 AA modules completed the isolated build, including dependencies (4,205 jobs).
  The paper folder contains 13,608 Lean lines. Lean checked the new proofs at default
  heartbeats. Every non-import source line is at most 100 characters.
- `#print axioms` checked 21 declarations, including `globalExistence_hard` and the
  integrated estimate. Each uses only `propext`, `Classical.choice` and `Quot.sound`.
- `README.md` records the theorem map, integrated formulation and line counts.
  `STATEMENTS.tsv` records the new declarations and updated paths.
- Build and axiom transcripts are in `.lake/jfa-retrofit/aa-phase5-full.log` and
  `.lake/jfa-retrofit/aa-phase5-axioms.log`.

## 2026-12-06 11:00 PST · §R re-read and AA documentation checkpoint

- Acted on §R's AA acceptance and the ordered follow-up work. The README places the paper's
  Theorem 1.1 alongside the approved Lean statement and records the four readings and Remark 1.2.
- Added missing declaration docstrings and updated the main and integrated-energy module docs.
  The Lean edits were comments only. The isolated build passed for all 97 AA modules
  (4,205 jobs). Verification log in `.lake/jfa-retrofit/aa-tidy-build.log`.
- The JFA continuation retrofit is next. Its verification and deltas go in JFA's log.

### Files

- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Main.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/README.md`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/LOG.md`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section3/Collision/CollisionCoreBound.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section3/Collision/HighWeightCommutator.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section3/Collision/PhaseProfiles.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section3/PhysicalTests/CutoffTestBounds.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Energy/WeightedParticle.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/EnergyComparison.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/IntegratedEnergy/ComponentForms.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/IntegratedEnergy/IntegratedEstimate.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/IntegratedEnergy/PhysicalBalances.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/IntegratedEnergy/WeightedWork.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/Section4/Moments/TimePrimitives.lean`
