# AMSY local well-posedness

The target is Theorem 1.1 of Alonso–Morimoto–Sun–Yang, *Non-cutoff Boltzmann
equation with polynomial decay perturbations*. The proof follows the local
route in the two design notes. The local construction in §7 uses the first energy estimate in §6.
[Manuscript](https://arxiv.org/pdf/1812.05299)

## Proof status

`Existence/LocalTheorem.lean` proves `localWellPosedness`. The statement in
`Existence/LocalStatement.lean` includes nonnegativity of the initial
and evolved full densities, the bounds (1.8)–(1.9), and uniqueness in
the same local solution class.

The Lean build succeeds. The axiom audit for `localWellPosedness` lists
`propext`, `Classical.choice`, and `Quot.sound`.

`Existence/GlobalFramework.lean` proves Theorem 1.2,
`globalStabilityDecay`, under the same hypotheses. Its axiom audit lists
the same three axioms. See "Theorem 1.2 by splitting" below.

The theorem uses `0 < s < 1`, `0 < γ ≤ 1`, and
`m₀ > max(4s, 1)`. The kernel has kinetic factor `r^γ`, forward angular
support, the angular tail bound, and the two-sided grazing bound used
in Propositions 3.1–3.4. One sufficient bracket weight threshold is
`k₀ = 64 + 5m₀`.

| Step | Lean formalization | Status |
| --- | --- | --- |
| 1. Spaces and weak formulation | `Spaces/YSpace.lean` gives the complete weighted jet space, convergence of spatial Fourier sums in the derivative-dependent weights, and density of finite mode sums with Schwartz velocity coefficients. `VelocityRepresentative` identifies order-zero distributions with their weighted velocity representatives. `WeakForm` gives the initial-value formulation on tensor tests and proves that their moments determine the jet. `WeakDerivatives` identifies the first and second spatial weak derivatives after velocity testing and gives the physical-space formula for the Fourier moments. | Complete, including the initial trace bridge in `Existence/ProjectedTimeTrace.lean`. |
| 2. Velocity estimates | `CollisionUpper` specializes He’s continuous extension to the orders used in Proposition 2.2. `SingularChange` proves both changes of variables from Proposition 2.3. `AppendixB` proves the perturbative forms of (B.7)–(B.8) and Proposition 2.4 on real Schwartz tests. `CommutatorCutoff` and `CommutatorExtension` prove (3.1) on the Schwartz core and its weighted-space forms in both angular regimes. `AngularDissipation` proves positivity in (3.17). `Coercivity/WeightedMoment` proves the signed cutoff bound (3.15), factors the square difference (3.16), and passes its angular factor to the limit. `Coercivity/KineticMoment` proves the Maxwellian and perturbative convolution lower bounds used in (3.18). `WeightedSpatial` proves (3.14) in the weighted Lebesgue and Sobolev domain. `UpperBounds/MaxwellianExtension` proves Proposition 3.3 on the weighted Lebesgue domain, including the spatial integral. | Complete. |
| 3. Spatial estimates | `UpperBounds/SpatialCollisionJetExtension.lean` proves (3.26) on completed weighted jets in the local-existence weight range. The three second-order Leibniz terms give an absolutely convergent Fourier sum that agrees with the weak collision pairing on the finite Fourier–Schwartz core. | Complete for Theorem 1.1. |
| 4. Short-time energy | `Energy/ContinuousCoercivity.lean` passes the diagonal estimate (3.14) to the continuous pairing on the weighted velocity spaces, for backgrounds in the closure of the admissible Schwartz class. The Maxwellian and spatial commutator estimates already extend by continuity. `Energy/JetEnergy.lean`, `Energy/CollisionProfiles.lean`, `Energy/Transport.lean`, `Energy/Viscosity.lean`, and `Energy/Regularization.lean` provide the energy, spatial, transport, viscosity, and approximation bounds. | Complete. `Existence/ProjectedCollisionEnergy.lean` gives the uniform projected forward energy inequality. |
| 5. Frozen linear existence | `Existence/AdjointEnergy.lean` proves the backward time estimates (7.6)–(7.9) from the adjoint differential inequality. `Energy/Viscosity.lean` proves (7.5) for Schwartz slices, and `Existence/AdjointCommutator.lean` gives the mixed Leibniz bound. `Existence/ViscousDuality.lean` gives Hahn–Banach transposition from (7.9) and the source estimate. `Existence/NonNegativity.lean` gives the negative-part comparison and preservation of nonnegativity under weak limits. | Complete. `Existence/FrozenGalerkinLimit.lean` removes the spatial projection and viscosity. `Existence/FrozenDensityPositivity.lean` preserves nonnegativity. |
| 6. Nonlinear existence and uniqueness | `IterationTopCollision` bounds the mixed term at the lower weight. `IterationContraction` proves convergence from the squared-difference estimate. `IterationLimit` passes the separated tests to the strong lower-weight limit. | Complete. `Existence/IterationEstimate.lean` gives the contraction and `Existence/LocalTheorem.lean` assembles existence and uniqueness. |

Proposition 3.3 retains the explicit partner angular coefficient. Its proof uses
the mass-one normalization of the Maxwellian for the leading term and puts the
remaining terms in the lower-weight norm of the first input. The continuous
pairing agrees with the cancellation-form weak operator for a weighted
Lebesgue first input tested against a Schwartz function. The spatial estimate
applies to the continuous pairing on the two weighted square-integrable fields.

For \(s\ge \tfrac12\), use the corrected first-input factor in (3.13),
\(\|f\|_{L^1_{3+\gamma+2s}}+\|\langle v\rangle f\|_{L^2}\).
The trilinear bound in this step is applied with first input
\(\langle v\rangle |f|\). For \(W=\langle v\rangle^{m_0}\), every spatial
component of \(Y_{l'}\) controls the velocity \(L^2_1\) norm when
\(m_0(l'-2)\ge 1\), by `commonWeight_le` and the weighted inclusion.
This holds for the paper's contraction weights \(9+\gamma\le l'\le l-2s\)
and \(m_0>1\).
[Manuscript, (3.10)–(3.13)](https://arxiv.org/pdf/1812.05299#page=12)

For Proposition 3.1, the strong-singularity proof takes
\(t=(3s-1)/2\), which corresponds to \(\varepsilon=1-s\). Its second-input
Sobolev weight is \(\gamma/2+t-1\). This exponent can be negative. In the
weighted-space extension, the regular terms are integrated directly and the
odd term extends continuously in the three norms of (3.13). The combined
form agrees with the cancellation-form commutator on Schwartz tests.

For the use of Proposition 3.1 in Proposition 4.6, the regular and odd terms
have separate bounds in `UpperBounds/CommutatorCutoff.lean` and
`UpperBounds/CommutatorEnergy.lean`. The regular error is linear in
`commutatorAngularMoment K 2` and the pure partner term keeps its exact
coefficient. The odd term uses the collision-difference energy of the
weighted input. In `Spectral/GrazingCommutator.lean`, Young’s inequality
assigns any positive coefficient to that energy. All the other coefficients
are linear in the explicit second-moment bound for the grazing kernel
with the library cutoff convention θ ≤ ε.
[Manuscript, (4.24)–(4.25)](https://arxiv.org/pdf/1812.05299#page=27)

For Proposition 3.2, `Coercivity/WeightedSpatial.lean` proves the spatial
estimate (3.14) with the weighted \(L^2\) and \(H^s\) dissipation terms and
the exact partner angular coefficient. The velocity pairing is the angular-cutoff
limit in the extended reals. Finite collision-difference energy gives a real
value, and infinite energy gives \(-\infty\). Compact velocity truncation and
mollification transfer the Appendix B estimate to the weighted Sobolev domain.
The odd commutator is absorbed using the small \(L^1_{3+\gamma+2s}\) moment
of \(g\).
[Manuscript, Proposition 3.2](https://arxiv.org/pdf/1812.05299#page=13)

For Proposition 3.4, the spatial Fourier product estimate uses Sobolev
orders whose sum exceeds \(3/2\). Interpolation in the completed velocity
spaces trades weight for those orders using \(m_0>4s\).
With \(w=m_0(l-2)\), the proof uses
\(w>3/2+\max(4+\gamma,3+\gamma+2s)\). The energy condition for (6.10)
and the lower bound \(l'\ge 9+\gamma\) for the contraction each imply
this threshold. In the standalone range near \(w=6\), the first-input
moment in (3.13) can exceed what \(L^2_w\) controls. The standalone
estimate in that range remains to be proved.
[Proposition 3.4](https://arxiv.org/pdf/1812.05299#page=17)
[Energy estimate](https://arxiv.org/pdf/1812.05299#page=58)
[Contraction](https://arxiv.org/pdf/1812.05299#page=67)

The proof of (6.3) tests the zeroth and second spatial derivatives.
The weighted interpolation at the midpoint controls the first derivatives,
so this energy is equivalent to the full jet norm, also at the shifted
velocity Sobolev order of the dissipation. The half-angle comparison gives
a factor of `1/256` between the two angular coefficients in (6.5) and (6.8).
The relative-speed lower bound keeps the mass-one normalization of the
Maxwellian and puts the bounded error in the unshifted energy. After
absorption of the Maxwellian term, the integrated diagonal collision
form retains `angularCosineLoss K 2 / 32` of the weighted velocity
square and a positive coefficient of its fractional Sobolev norm.
[Manuscript, (6.2)–(6.10)](https://arxiv.org/pdf/1812.05299#page=57)

The transport cancellation is available on the Fourier core, and the
velocity integration-by-parts estimate uses compactly supported tests.
Finite Fourier projection is contractive at each velocity order and
weight. The inclusion of the viscous jet into the space in (7.10)
preserves the component distributions. `Energy/WeakTimeEnergy.lean`
proves the time-energy identity once the projected weak equation
supplies the dual time derivative on the dense test space.
The energy argument in §§6–7 uses the continuous collision forms. The
extra viscous weight in (7.10) supplies the (\gamma/2+2s\) shift in
the second input of Proposition 2.2 with \(\sigma=0\).
`Energy/ContinuousCoercivity.lean` passes (3.14) to that continuous form
using real Schwartz density for the test. The admissible background
closure follows by weighted Sobolev approximation of the full density
with nonnegative Schwartz functions. The remaining spatial step is to apply the
continuous forms to the viscous jets through the dense finite Fourier
sums with Schwartz coefficients. The duality estimate (7.6)–(7.9) is
tested on smooth functions.
[Manuscript, (7.10)–(7.14)](https://arxiv.org/pdf/1812.05299#page=64)

For the separated smooth tests in §7, `ViscousWeakForm` records (7.4) with the
viscosity transposed onto the test. `FrozenCollisionTest` realizes the cancellation-form
collision term as a continuous bilinear Fourier moment on the top phase components and
gives a continuous linear Fourier moment for the Maxwellian source. `AdjointResidual`
proves square-integrability of the resulting dual-valued residual. `AdjointRiesz` represents
that residual in the viscous space (7.10). `AdjointTestModes` combines the weighted component
pairings into one physical velocity test per Fourier mode. Every Schwartz velocity
test is in the range of this map. The reciprocal multiplier factors into a power
of the Japanese bracket and the inverse of a positive multiplier with bounded
range. This gives temperate growth for the reciprocal and preserves Schwartz
regularity. The mode calculation also gives transport cancellation in the real
energy pairing. Its viscous contribution controls the
Bessel-order-one jet energy for each smooth mode. `AdjointCollisionForm` identifies the
diagonal continuous form with the weak collision pairing for smooth velocity tests and
admissible backgrounds. It links the finite Fourier pairing to the physical collision
integral and keeps the low velocity moments from (3.14). Those moments let the energy
proof pair a spatially square-integrable background at the top weight with a
spatially bounded low moment of the test. `AdjointRoughCommutator` bounds the integrated
second-derivative commutator with a rough frozen jet by summing over the finite test
frequencies. `AdjointSource` applies Proposition 3.3 to the Maxwellian part of the data
functional in the weighted order-zero norm.

The finite smooth adjoint tests use the sum of the modulated velocity
moments. The weak pairing is complex-linear in its Schwartz test on the
cube-weighted velocity domain. This gives the exact identification with
the continuously extended collision form, including the conjugated test
and its squared spatial derivative symbol. A spatially constant
Maxwellian contributes to the diagonal part and has zero spatial
commutator. Parseval adds the viscous mode estimates to the full viscous
jet energy. `AdjointCollisionEnergy` sums the diagonal coercivity at orders zero
and two and absorbs the spatial commutator using smallness of the frozen energy
norm. The remaining loss coefficient is integrable in time under the frozen
energy and dissipation bounds. `AdjointTimeEnergy` applies the differential
inequality to finite separated Schwartz tests and derives (7.9) in the viscous
Hilbert norm for a represented residual.

The two velocity diagonal estimates use the continuous form of Proposition 3.2
obtained from the Schwartz core by density. The angular constant in the frozen
source bound comes from the on-core inequality. The proof of that bound uses the
continuous pairing for general velocity inputs.

The real continuous diagonal form in `Energy/ContinuousCoercivity.lean`
extends (3.14) with the frozen velocity input in order-zero weighted
(L^2). The first input in the partner-weight term of the commutator uses
weighted (L^2) at every step of the velocity bound. The remaining terms
use Proposition 3.1 and Proposition 2.2 after moving the weight onto the
second input and test. Positive velocity truncation and mollification of
the full density give the Schwartz approximants at order zero. The
closure lemma accepts strict moment bounds, so the smallness requirement
can use half the threshold from the Schwartz estimate. These continuous
estimates do not use an identification with the extended-real
angular-cutoff limit.

For the inviscid limit, the dissipative Bochner (L^2) space gives a weakly
convergent subsequence. Closed convex almost-everywhere norm bounds retain
the (L^infty) estimate in the pivot space. Under the same weak
convergence, the complex residual of each separated test passes to the
limit and its viscosity term vanishes. For (7.29), the fixed Schwartz test
already gives a bounded collision form on cube-weighted Lebesgue inputs.
Its time-integrated phase pairing is continuous in the strong (L^2)
convergence supplied by (7.27).

For Step 5, keep the full velocity derivative in the viscous approximants.
The bounds in (7.2)–(7.3) give the uniform (Y_l) control and fractional velocity
dissipation used by the iteration. The proof of Lemma 7.1 uses the viscosity
to obtain the extra derivative, so retaining it in the limit would need a
separate uniform estimate. The frozen solution required here has the weak
equation, uniform energy bounds, and preservation of nonnegativity.
[Manuscript, Lemma 7.1](https://arxiv.org/pdf/1812.05299#page=61)

The finite Galerkin equation tests the collision form with two viscous
arguments. In Proposition 2.2 take the weight parameter
`m = w - 3m₀ + γ/2` and `σ = 0` at derivative weight `w`. The condition
`3m₀ > 3/2 + γ + 2s` leaves only the weighted order-zero norm on the
frozen argument. The weight threshold can ensure `w ≥ 3m₀` since the
theorem permits choosing it. The resulting form is constructed by
density from the core, with the extra velocity weights paid for by
the viscous space. Its constants may depend on the finite spatial
range for the dual time derivative. The energy estimate uses the
physical collision bound from Step A to obtain uniform constants.
The Hilbert pivot takes the undifferentiated and second derivative
components, so its squared norm is exactly the energy in (6.3).

The transposition proof uses a single \(L^2\) norm in time with values
in the viscous space. The backward estimate (7.9) bounds the initial
and Maxwellian data functional in the norm of the represented residual.
Duality produces a solution of (7.4) in the class (7.10). The same
construction on the finite spatial Fourier range uses a symmetric set
of modes and the orthogonal projection of the adjoint residual. The
viscosity is \(2\kappa W^6(\lambda_0-\Delta_v)\) throughout. The energy
bound and initial trace are recovered from the projected forward
equation and its dual time derivative.

For the forward Maxwellian source, the complex mode estimate has four
real and imaginary pairings. The factor of four in its angular
coefficient is absorbed by enlarging the initial weight threshold.
The source can then use half of the zeroth-order diagonal loss and
keep a small coefficient on the frozen weighted dissipation.

The difference estimate in (7.21)–(7.25) is taken in the zeroth spatial
component at bracket weight `w = k - 4m₀`. The higher-weight invariant
ball still controls every spatial derivative. Since
`w + γ/2 + 2s ≤ k + γ/2 - 2m₀`, the regularity of the background on the
invariant ball supplies the extra `2s` in the mixed collision term.
The time integral of the fractional dissipation gives strong convergence
of the lower-weight zeroth component. The separated weak formulation and
the distributional spatial derivative identities then identify the lift
in the original solution class. This replaces the paper's contraction
of all derivative components at `l' = l - 2`.

The radius and time for the frozen problems also obey the smallness
bounds from the difference estimate. The resulting `ζ` bounds the
essential supremum in time, and the iterates have integrated squared
dissipation norm at most `ζ² / 2`. The strict bound in (1.9) follows
after the weak lift. For uniqueness, the difference estimate is applied
to two fixed points in the `ζ` solution class.

## Conventions

The normalized Haar torus is the outer (L^2) variable. The velocity
space uses the existing weighted Bessel potential spaces. The parameter
`k` denotes the zeroth-order bracket exponent (m_0 l). The spatial
derivative of order (j) uses weight (k-m_0j). The Fourier multiplier
for the actual spatial derivative contains (2pi i).

The weighted jet declarations increase the local synthesis budget to
resolve the dependent finite (L^2) product. The Fourier derivative
identity has a separate elaboration budget for moving the component
equality through weighted velocity spaces and the distribution map. The jet supremum bound uses a local elaboration budget for the finite dependent sum of inclusion norms and the weighted Hilbert-valued Fourier coefficients. The local theorem
statement uses a local synthesis budget for the finite dependent product
under the weight quantifier.

The statement log for this batch is `LOCAL-STATEMENTS.tsv`.

## Theorem 1.2 by splitting

The target is `GlobalStabilityDecay` in `Existence/GlobalStatement.lean`.
The framework continuation theorem `globalStabilityDecay_of_framework_profiles`
takes `FrameworkSplittingProfiles` for all sufficiently large weights.
The mass, momentum and energy constraints are imposed on the perturbation,
correcting the misprint in (1.7). The polynomial norm is the `Y_l` norm of
`F - μ`, and uniqueness is stated in the solution class of Theorem 1.1.

The time and local bounds are uniform over the initial ball. The local
theory with a margin allows an upper bound on the solution radius and
gives uniqueness on shorter intervals. Almost-everywhere conservation
follows from the fourth velocity moment supplied by the polynomial
norm. The weak endpoint trace inherits its norm bound, nonnegativity, and
zero hydrodynamic moments. The pasting and restart lemmas use the
primitive formulas for the separated tests. The global assembly uses
these results together with the finite-horizon splitting estimate.

The Gaussian construction uses the closed Fourier graph of the spatial
derivatives, the existing DMS mode decay and a Volterra equation. The
bounded localization into Gaussian coordinates and the embedding into
polynomial weights use the same velocity cutoff in physical variables.
The source in the Volterra equation may be integrable in time, which
matches the time equivalence class already used in the local theorem.
The projected Duhamel bound and the macroscopic cancellation estimate
give the weighted supremum estimate when conservation is available.
The time-weighted microscopic Duhamel bound uses Young's inequality.
The damped mode bound follows from the velocity spectral gap and the
cutoff estimate on the finite-dimensional macroscopic space. It lifts
to the Gaussian spatial space. The Volterra solution agrees there with
the mild solution of the damped semigroup driven by the full
polynomial solution.

The existing B3 Sobolev theorem for Schwartz functions requires an
angular asymptotic limit. Theorem 1.1 assumes two-sided bounds near
grazing, which do not imply that limit. For the Gaussian regularity,
`GlobalGaussianFormNorm` uses the order-zero error form of Theorem 4.1
and graph approximation. Multiplying the Gaussian profile by the
Maxwellian square root supplies polynomial weights for the physical
summand. The time-integrated collision form is constructed for each
forced mild mode by smooth approximation in time and closedness of the
velocity collision form. The mode identity also yields a time-weighted
bound with constants independent of frequency and horizon. Parseval
sums this bound for a spatial component with time-square-integrable
weighted profiles. The time-weighted estimate (E2) bounds the
Gaussian Sobolev trajectory by the weighted time L² norm of the
polynomial summand. The trajectory agrees with the Gaussian velocity
distributions almost everywhere in space and time. The continuous
velocity collision test on the Gaussian graph agrees with the
physical weak collision terms. The primitive and the separated weak
time test of (S2) both use this identity.

The Volterra construction preserves realness by conjugation of the
opposite Fourier modes and uniqueness with bounded feedback. Its
physical primitive supplies the two linearized collision terms of (S2).

### Finite-horizon estimate

The polynomial equation uses the linear-evolution framework. The real graph
space controls transport, and finite Fourier sums with Schwartz velocity
coefficients are dense. The transport diagonal vanishes.
`exists_forwardPolynomialCollision` identifies the bounded collision form with
the physical weak moments. It uses Proposition 2.2, one spatial integration by
parts for the second-order tests, and density in both collision inputs. The
identification includes both Maxwellian placements.
`exists_framework_forwardGarding` combines the physical form, the proved
collision-energy diagonal, and cutoff absorption. The local solution supplies
the background and the time-dependent diagonal through
`ForwardCollisionDiagonalBound.in_time_of_localSolution`. The framework
existence theorem supplies the time-weighted estimate (E1) once the forward
evolution data and the source are assembled.

`IsWeakSolution.exists_gaussian_polynomial_splitting` constructs the Gaussian
Volterra summand and supplies (S1) for the physical difference `f - f₂` with the
original datum. The Gaussian dissipation and supremum comparison supply (E2)
and the bounds for the same summand. The second term of the mixed-source
estimate uses the exponentially weighted Gaussian supremum and the unweighted,
small dissipation integral of the full local solution.

### Global theorem

`Existence/GlobalFramework.lean` proves `globalStabilityDecay`, AMSY
Theorem 1.2, under the hypotheses of `localWellPosedness`. Lean's axiom
report lists `propext`, `Classical.choice` and `Quot.sound`. There are no
open hypotheses.

`globalStabilityDecay_of_framework_hypotheses` derives the theorem from
three named hypotheses at common constants for all large weights:
`FrameworkMixedSource`, `FrameworkForwardRecord` and
`FrameworkProfileIdentification` (`LinearInstance/ProfileHypotheses.lean`).
`frameworkSplittingProfiles_of_hypotheses` builds the finite-horizon
profiles from them using framework existence, energy and uniqueness.

The three hypotheses are proved as follows.

- `FrameworkForwardRecord`: `exists_frameworkForwardRecord_constants`
  (`ProfileRecord`). It fixes the cutoff and bounds
  `pivot · growth / coercivity` independently of the radius.
- `FrameworkMixedSource`: `exists_frameworkMixedSource_constants`
  (`ProfileMixedSource`). For one local solution,
  `exists_gaussian_mixed_data` gives the real Gaussian Volterra summand,
  its (E2) energy, its real lift at the mixed weight and the supremum
  comparisons. `exists_mixed_force_clause` gives the physical mixed force
  and the absorption estimate.
- `FrameworkProfileIdentification`:
  `exists_frameworkProfileIdentification_radius` (`ProfileLowerTests`).
  It uses the lower triple of `exists_amsy_lower_triple_of_local`, the
  exponential time weight `forwardWeightedLowerTriple` and the separated
  tests `phaseEnergyTest`.

`exists_framework_hypotheses` (`ProfileConstants`) chooses the constants.
The cutoff comes from the record, then the rate `min 1 (κ/2)` below the
microscopic decay rate, then the Gaussian constants, and last a radius
below the record and lower uniqueness radii that absorbs the mixed force.
