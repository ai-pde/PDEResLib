# Formalization decisions

## 2026-12-04

- Use the asymptotic in (1.2) with a positive grazing coefficient.
  `JFAKernel` explicitly records measurable angular data and finite angular
  mass away from grazing, as required by the existing integral constructions.
  Angular tail bounds are derived. The kinetic power law only uses positive
  relative speeds. The finite-energy Theorem 1.2 is instantiated through the
  library theorem that removes the value at zero relative speed.
- Keep the two parameter ranges separate. The local weighted theorem allows
  `γ > -3` throughout the soft range. The global branch additionally uses
  `γ + 2s > -3/2`. The regularized trilinear estimates for the local branch
  must be checked against this larger range.
- State the first coercivity results with extended nonnegative squared
  energies. The upper bound uses the energy of the original input, as in
  Theorem 1.1. Record the full-range Schwartz result and the soft form-domain
  result separately.
- Use six real phase coordinates and the Toolkit weak line derivative.
  Bound both total order and velocity order so the same derivative graph
  serves `H_x^N L_v^2`, ordinary mixed weights and modified mixed weights.

- Store each weighted derivative as a coordinate in the real Hilbert product
  with the sum-of-squares norm. Divide the compact test by the weight when
  forming the residual. This treats positive, zero and negative exponents
  uniformly and makes closedness an intersection of closed kernels.
- Read the underlying field from the zeroth derivative. The graph is
  equivalent to the physical weak-derivative class, and a.e. equality of
  the underlying fields implies equality of graph elements.

- Promote the weak derivative graph, its closedness and its Hilbert realization
  to the shared Boltzmann `PhaseSobolev/` directory. Keep the paper's derivative
  families and weights in JFA. The shared graph uses finite downward-closed
  families so the order-zero field determines its higher weak derivatives.
- Equip the dissipation graph with the Hilbert product norm of the ordinary
  energy and the two non-isotropic increments per derivative. Normalize the
  kinetic factor at relative speed zero by equality of collision measures.
- Prove smooth-core density by a common expanding cutoff, followed by a
  common phase mollifier. Compact velocity support permits the existing
  fractional translation comparison. The soft range gives the unweighted
  square-integrability remainder in the cutoff multiplier estimate.
- Use the Toolkit bracket weight, weak line product and convolution rules,
  the finite multi-index Leibniz sum, dominated convergence in ordinary
  square integrability, and ordinary mollification. The weighted collision
  convergence requires the soft collision multiplier estimate and the
  compact-support comparison to fractional velocity differences.


- Use the spatial Sobolev embedding on the two collision increments for Lemma 4.2.
  Pass from compact smooth fields through `W`, then remove the ordinary
  square-integrability requirement by velocity cutoffs. The weighted coercive
  bound (4.3) controls the cutoff remainder on the pure `X²` domain. The
  ordinary velocity `L²` embedding uses the same spatial estimate with
  one velocity evaluation.
- Use the paper's derivative-order split for Lemma 6.1 and the Toolkit's
  test-function density to extend it to weak `H^N` derivatives.
- Reuse `ContinuousWeight.tendsto_eLpNorm_normed_convolution_sub_of_isCompact`
  for the energy part of weighted mollification. Keep the common cutoffs and
  convolution to preserve the weak derivative relations.
- Define the transport space by increasing total derivative order by one
  while holding the velocity order cap fixed, and by adding one to each
  bracket exponent. The transport pairing has only the mixed-derivative
  commutator contribution on the diagonal. The future framework inclusion
  into `W` uses the solver's velocity regularization.
- Remove the two import-only weighted phase modules. Group the transport
  files under `Spaces/Transport/` and the spatial estimates under
  `Spaces/Embeddings/`.
- Phase 1 uses 4,717 lines under `Spaces/` and 519
  in the shared graph, for 5,236 Lean lines in total.
  The C1.5 proposal is in the README for approval before Phase 5.

### Phase 1 cleanup and reuse

- Group the remaining space files under `Spaces/Energy/`,
  `Spaces/Dissipation/`, and `Spaces/Density/`. All Lean source lines under
  `Spaces/` fit the 100-character limit.
- Use the Toolkit's `eLpNorm_sqrt_smul` for the weighted norm conversion
  used by the compact-support mollifier theorem. The ordinary and weighted
  density proofs share the same phase bump and radius convergence.
- `Spaces/Embeddings/` has 1,673 Lean lines, counting comments and blank
  lines. The spatial Sobolev and ordinary slice estimates account for
  505 lines independent of collision estimates:

  | Lines | Content |
  | ---: | --- |
  | 131 | Scalar spatial Sobolev embedding and weak-derivative norm identification |
  | 174 | Spatial embedding under a parameter integral, with finite velocity sampling and phase derivative adapters |
  | 200 | Ordinary velocity `L²`-valued embedding and its extension to the weak phase graph |

  The Toolkit is the natural home for the scalar identification and an
  abstract Sobolev embedding with Hilbert-valued coefficients, building on
  its existing Bessel embedding. The reusable phase sampling and weak
  derivative adapters fit the shared Boltzmann folder. The current
  vector-valued theorem covers ordinary velocity `L²`. A Toolkit version
  would need to express the domain directly in terms of Hilbert-valued
  spatial weak derivatives.

  Another 685 lines prove the scalar Sobolev and product estimates used in
  Lemma 6.1. The remaining 483 lines handle the collision increments and
  the pure dissipation domain in Lemma 4.2.

### Phase 2, non-isotropic velocity estimates (2026-12-04)

- Match Propositions 2.3 and 2.10 to the existing energy comparisons.
  Extend Proposition 2.4 by Schwartz form-core density and lower
  semicontinuity. Normalize the value of the kinetic factor at zero
  through equality of collision measures.
- Extend the lower bound of Proposition 2.2 to measurable inputs of finite
  non-isotropic energy. For the upper bound, use He's Maxwell-molecule
  estimate in the argument of Lemma 2.13, transfer the kinetic power by
  Proposition 2.4, and pass from real Schwartz fields to the weighted
  Sobolev domain.
- Use the collision-label symmetry for Lemma 2.14. In Proposition 2.16,
  use the signed Maxwellian cancellation at positive cutoff to obtain the
  \(L^2_{\gamma/2}\) remainder and then remove the cutoff.
- For Lemma 2.15, retain Gaussian decay on both velocities in the even
  remainder, bound the scalar cancellation term with Gaussian decay,
  and polarize. Extend the signed mixed pairing to the full Gaussian
  weighted \(L^2\) space, with its value fixed on the real Schwartz core.
- Prove Corollary 2.18 on the measurable form domain by lower
  semicontinuity. Use simultaneous velocity dilation for Lemma 2.17 to
  transfer the estimate to an arbitrary positive Gaussian width.
- Theorem 1.1 now has a full-kernel-range statement on the square-integrable
  non-isotropic form domain. In the hard range this input includes finite
  non-isotropic energy, which supplies the weight needed by the library's
  microscopic coercivity theorem. The soft-range statement also applies
  to square-integrable inputs without a finite-energy premise.
- Phase 2 adds 2,414 lines in `Velocity/` and 43 in `VelocityEstimates.lean`,
  counting comments and blank lines.
- Review C1.5 against (1.3) and the printed statements of Theorems 1.3–1.5.
  The local collision pairing needs the whole soft range. Revisit this
  pairing and the frozen solver's velocity regularization before the
  Phase 5 approval gate.
- Built all 54 paper Lean modules. The 33 public Phase 2 declarations
  depend only on `propext`, `Classical.choice`, and `Quot.sound` under
  `#print axioms`.

### Phase 3 budget review (2026-12-04)

- Use `collisionForm` for the named perturbative pairing. Theorem 1.2
  identifies it by the common limit along energy approximations for
  `γ > max (-3) (-3 / 2 - 2 * s)`. The same file proves agreement with
  the symmetric weak pairing on Schwartz functions for `γ > -3`.
  The real-norm Theorem 1.2 uses the Phase 1 weighted velocity `L²` space.
- Prove Proposition 3.1 for a bounded Lipschitz representative as first
  input. The other two inputs can be measurable with finite collision
  energy. Separate the term containing the first-input difference and
  control its angular integral by the grazing tail bound.
- For Proposition 3.3, keep the full local range and the paper's two
  Gaussian-localized terms on the Schwartz core. Equal Gaussian powers
  on the two input velocities are invariant under the collision map.
  This puts the derivative on the localized second input. Bound that
  derivative by a fractional Hardy estimate at the endpoint Sobolev
  order and a change of variables along the collision segment.
- Theorem 1.2 gives Proposition 3.4(i). For the two-weight bounds in
  Proposition 3.4(ii) and Corollary 3.5, integrate the angular gain using
  the scaled Gaussian difference bound when `γ ≥ -3 * s`. The test-side
  estimate uses a power comparison for the regularized profile and a
  local square-integrability bound for the redistributed profile.
- Define the commutator with `collisionForm` for real bracket exponents.
  Prove the gain-only cutoff formula, its angular limit on Schwartz
  functions, the gain decomposition, and the weight Taylor remainder.
  Consulted the AMSY-Hk cutoff decomposition for comparison. These
  files import no AMSY-Hk declarations.
- Ten new Lean files contain 2,824 lines including comments and blank
  lines. The entire `Trilinear/` directory contains 6,392 lines across
  18 files, including the earlier Theorem 1.2 development. The review's
  6,000-line reporting threshold is reached. The endpoint Hardy and
  collision-segment estimates account for 688 new lines and supply the
  main new local argument. The remaining §3.4 norm estimates require
  bounds on the gain terms after redistribution and cancellation, with
  the separate local `L∞ × Hˢ` and `L² × H¹` estimates for Corollary 3.15.
- The C1.5 review identifies two remaining uses of the Phase 3 work.
  The collision form needs continuity and trilinearity on the global
  evolution domain. The local branch also needs density in the
  Gaussian-localized norms of Proposition 3.3, using the input
  regularity in Theorem 1.3. The sharper Schwartz bounds need their
  real-norm statements on the Phase 1 domains for Phase 4.
- Wrapped the long proof lines and two long imports. The direct import
  of `LowKineticAssembly` has a module name longer than 100 characters.
- Built all 64 paper Lean modules and registered 74 declarations in
  `STATEMENTS.tsv`. The 40 audited public Phase 3 declarations use only
  `propext`, `Classical.choice`, and `Quot.sound` under `#print axioms`.

### Phase 3 continuation (2026-12-05)

- Reread the README review and ROADMAP §R through the 00:40 note. The
  6,000-line stop-and-report count includes only new Phase 3 code. The
  00:20 and 00:40 proof splits, directory grouping and promotion apply
  at close-out. The C1.5 approval gate before Phase 5 is still open.
- Removed the first four heartbeat overrides flagged in §R. The two
  `LocalInputEnergy` proofs used 2,807 and 2,922 heartbeats.
  `RegularKineticEstimate` used 2,403 and `LocalSegmentMoment` used
  1,132. The later four checks also passed at the default.
  `regularized_input_sq_bound` used 1,109,
  `exists_lintegral_regularized_postVelStar_difference_le` used 2,134,
  `exists_lintegral_regularized_min_maxwellian_sum_le` used 915, and
  `exists_tendsto_symmetricPerturbationPairing_and_enorm_le` used 980.
  Removed all four later overrides as well.
- Reread §R through 00:55. The 00:35 note rebases Phase 3 to 5–7k
  new lines. The 00:55 note replaces the 1.5× stop with an estimate
  update and sets the stop at 2.5×. I am using the current Phase 3
  checkpoint from the conversation and continuing the proofs without
  assumed results. The roadmap records C1.5 approval at 00:45.
- For the evolution use the ordinary velocity (L^2) graph of the
  two Phase 1 collision increments. Theorem 1.2 gives continuity
  there through the ordinary (L^2) and collision norms in its first
  slot and collision norms in its remaining slots. The norm inequality
  with the paper's minimum term retains its larger velocity domain.
- For the far part of §3.4, use the actual outgoing partner Gaussian.
  The weighted second moment gives the two alternatives when
  (\gamma+2s<0). The signed first angular moment reduces to the
  longitudinal second angular moment and the two-derivative Taylor
  bound. The remaining relative power is controlled by the velocity
  bracket after absorbing a partner polynomial into a Gaussian.

### Phase 3 continuation, commutator assembly (2026-12-05)

- Reread §R through 01:00. The roadmap records the overnight budget,
  no-assumption rule, close-out moves, and subsequent phases. Work is
  still on the Phase 3 checkpoint from the conversation.
- Built `JFAKernel.globalCollisionForm` on the velocity collision graph
  and checked agreement with the smooth collision pairing on Schwartz
  representatives. The graph retains the ordinary (L^2) pivot used
  by the solver. The local form can use the physical integral already
  present in the fallback branch of `collisionForm`. The new
  approximation-agreement lemma leaves that definition intact.
- Built the far estimate and the local (L^2 \times H^1) branch of the
  full commutator. The local proof uses detailed balance to place
  (\mu^{1/40}) on each input. The residual Gaussian at the outgoing
  pair absorbs the bracket weight. Its difference from the Gaussian
  frozen at the incoming partner gives a second displacement. The signed
  frozen term uses the existing (K_1) cancellation; the remainder uses
  the segment estimate and Cauchy–Schwarz.
- The open sharp local test-difference estimate is the diagonal bound
  of AMUXY ARMA 2011, Lemma 2.7. Its proof takes the diagonal of the
  low-velocity weak estimate and adds the cancellation term. The
  available soft trilinear estimates can also be used after comparison
  on the local support with the less regular kinetic exponent
  (\min(\gamma,-3/2-s)), for which the unweighted soft estimate and
  the pure-power cancellation formula apply. The equation uses the
  original kinetic exponent.

### 2026-12-05 00:16 PST — overnight scope confirmed

- Reread the current instruction and §R after the user's confirmation.
  Continue through the Phase 3 close-out, then Phases 4, 5 and 6.
  The end of Phase 6 is the final checkpoint. The C1.5 approval
  recorded at 00:45 in the roadmap covers the Phase 5 statements.
- The Trilinear directory has 10,665 Lean lines, of which 3,568
  preceded Phase 3. The new velocity graph adds 107 lines.
- The sharp near estimate now uses a separate HLS bound for the
  radial test pairing. Next are the angular cancellation coefficient
  and the diagonal calculation using the existing soft trilinear
  estimate. The kernel exponent comparison is confined to this proof.

### 2026-12-05 00:37 PST — Phase 3 local test estimate

- Reread §R through 01:00 and the README review. The 00:20 proof
  splits, 00:40 promotions and 00:55 budget rules apply at close-out.
- Checked the HLS radial bound, the uniform cutoff cancellation
  coefficient, the cutoff gain and loss identity, and the diagonal
  soft-potential energy estimate. The nonnegative Schwartz
  approximation `f² / sqrt(f² + ε²)` gives the absolute
  background by Fatou. The local power comparison then transfers
  the estimate to the original JFA kernel.
- For the signed term, split the relative power (r^{a+1}) between
  (r^{a+2}) and (r^a) in Cauchy–Schwarz. The former is locally
  square integrable in three dimensions. The HLS estimate supplies
  the latter. Verified the first-argument difference bound for the
  residual Gaussian by retaining half of the partner Gaussian with
  each reciprocal factor.
- The Trilinear directory has 11,839 Lean lines, including 3,568
  from before Phase 3. With the 107-line velocity graph, that is
  about 8,378 new lines. Next are the signed and absolute local
  commutator estimates and their Phase 1 norm versions.

### 2026-12-05 01:06 PST — Phase 3 commutator estimates

- Reread §R and the README review. Lean builds Proposition 3.13 in
  the full paper range. Its near term uses the signed angular
  estimate and the local test-difference bound checked earlier.
- For the bounded-background alternative in Corollary 3.15, change
  from the partner velocity to the relative velocity. Plancherel and
  the angular minimum moment bound the resulting translation
  difference by the ordinary (H^s) norm. Lean checks the
  absolute remainder. The signed term uses a local radial
  convolution bound with the (L^infty) input.
- The Trilinear directory has 13,347 Lean lines. Subtracting 3,568
  pre-Phase-3 lines and adding the 107-line graph gives about 9,886
  new lines. The remaining work is the combined Corollary 3.15
  statement, the local-form domain extension, and close-out.

### 2026-12-05 01:19 PST — Phase 3 norm bounds and density

- Reread ROADMAP §R and the README review. The 00:40 promotion
  list and 00:55 budget protocol govern close-out. The 00:45
  approval applies to the Phase 5 statements.
- Lean checks the combined Corollary 3.15 with both alternatives
  and the real versions of Proposition 3.13 and Corollary 3.15 on
  the Phase 1 weighted (L^2) and velocity dissipation types. The
  integer Sobolev factor uses the equivalent (L^2)-plus-gradient
  norm. The local commutator now reuses the partner-first coordinate
  change from the cancellation proof.
- The local input square is checked on the smooth core in the
  topology used in case (3) of Proposition 4.6. Two velocity
  derivatives on the second input control the Gaussian-localized
  terms. Proposition 4.6 supplies these derivatives with two
  more available for the spatial embedding. Cases (1) and (2)
  use Proposition 3.1. The next step is the density and pairing
  agreement for case (3).
- The Trilinear directory has 13,864 Lean lines, including 3,568
  that preceded Phase 3. The velocity graph adds 107, giving
  10,403 new lines. The next density lemmas will cross the
  10,500-line reporting threshold. The full local commutator
  required separate signed-cancellation, test-energy and bounded
  background proofs. Revised close-out estimate is 11.5–12.5k
  new lines, including the remaining local pairing proof and the
  named helper lemmas needed for the proof splits. Continue under
  the 17.5k limit.

### 2026-12-05 01:34 PST — Phase 3 local pairing on the evolution domain

- Reread ROADMAP §R and the README. The local collision pairing
  now agrees with `collisionForm` throughout the soft range on the
  velocity graph and two-derivative Sobolev domain used in
  Proposition 4.6. The proof uses Fatou on the input square,
  absolute integrability of the symmetric collision integrand,
  and one velocity approximation converging in the same three
  inputs. No cutoff-limit identification is needed on the new domain.
- Lean checks the real weak (W^{2,2}_v) bound. The complexification
  is inside the Fourier estimate. The actual norm and representative
  in the bound are those of the real weak Sobolev space.
- Started the close-out splits in `LocalHardy`,
  `RegularizedInputEstimate`, `QuarticGaussianEstimate` and
  `PerturbativeTrilinear`. The Hardy proof separates the ball
  average, scaling, and exchanged integral. The regularized
  input proof now shares its three-term Gaussian decomposition.
- The Trilinear count is 14,469 Lean lines, or about 11,008
  new Phase 3 lines after adding the 107-line velocity graph
  and subtracting the 3,568-line baseline. The remaining
  items are the proof splits, regrouping and promotions,
  and the closing build and linter checks.

### 2026-12-05 02:02 PST — Phase 3 layout and verification

- Reread ROADMAP §R and the README. Applied the 00:20 proof splits,
  the 00:40 promotion and the 00:55 overnight verification rules.
  The Phase 3 proofs use the default heartbeat limit.
- Regrouped Trilinear into Forms, LocalForms, Commutators,
  LocalCommutators and LocalEstimates. Moved PerturbativeTrilinear,
  RegularKineticEstimate, RegularizedInputEstimate, QuarticGaussianEstimate,
  QuarticGaussianPairing, GaussianInputEnergy, GaussianRedistribution,
  ScaledGaussianMoment, LocalHardy and LocalizedKineticEstimate to
  NonCutoff/TrilinearEstimates/GaussianLocalization. Updated imports
  and the shared trilinear README. The declaration index records
  the new locations.
- The quartic Gaussian proof reuses the shared collision-label reversal
  identity, and the two local proofs share the partner-first change of
  variables. The weighted Maxwellian difference estimate reuses the
  ordinary estimate for nonnegative powers. Its negative-power bound
  retains the partner localization that gives the stronger product.
- Group sizes before lint cleanup were 2,202 form lines, 787 local form
  lines, 2,511 weight commutator lines, 2,478 local commutator lines,
  2,378 local estimate lines and 4,583 shared Gaussian lines. With
  107 velocity graph lines and the 3,568-line baseline subtracted,
  that is 11,478 new Phase 3 lines.
- The full build succeeded after the moves, including the aggregate
  KineticTheory import. The eight Phase 3 entry points use only
  propext, Classical.choice and Quot.sound. The Batteries scan found
  no diagnostics in the Phase 3 modules. The standard-linter cleanup
  is being rebuilt and checked.
- Reviewed Lemma 4.1 against PDF p. 60. The printed (4.1) has inconsistent
  degrees of homogeneity. The README records the correction for review
  under the 00:55 protocol. The spatial integral of the microscopic
  bound and the two upper inequalities of (4.2) check in Lean. The
  remaining lower bound uses the finite-dimensional Gaussian
  projection estimate, now in progress.

### 2026-12-05 02:17 PST — Phase 3 checkpoint, continuing Phase 4

- Reread ROADMAP §R and the README. Applied the 01:00 instruction to
  proceed straight through the intermediate checkpoints. The 00:45
  C1.5 approval remains in effect.
- Phase 3 closes at 11,531 new Lean lines. The final directory totals
  are 2,203 form lines, 790 local form lines, 2,532 weight commutator
  lines, 2,486 local commutator lines, 2,385 local estimate lines, and
  4,596 promoted Gaussian localization lines. The subtotal includes
  the 3,568-line pre-Phase-3 baseline. The velocity collision graph
  contributes 107 additional lines. The last splits isolate the
  far-input comparison, outgoing Gaussian test difference and the
  complexification of the Gaussian-localized test.
- The build completed successfully with the aggregate KineticTheory
  import. All 53 touched Phase 3 Lean files passed the Mathlib
  standard lint pass, with the final splits checked again separately.
  Batteries lint reports 66 findings in imported modules outside the
  Phase 3 changes and none in the touched modules. The final axiom
  check on the eight Phase 3 entry points reports only propext,
  Classical.choice and Quot.sound. The old 1M option in the import
  consumer PerturbativeExtension was also removed after verifying
  that its proof checks at the default limit.
- Phase 4 has about 920 lines in progress. Lean checks (4.2) on the
  phase-space form domain, including the macroscopic remainder in
  ordinary L². The spatial velocity slices are constructed with the
  Toolkit L² section theorem, and the soft unweighted collision bound
  uses both estimates in (4.5). Continue with the spatial Leibniz
  terms of Proposition 4.3 and the weighted estimates.

### 2026-12-05 02:46 PST — Phase 4 spatial and velocity estimates

- Reread ROADMAP §R and the README review notes. The 01:00 instruction
  and the 00:55 overnight protocol remain current. The new declarations
  use the default heartbeat limit.
- Section 4 now has 2,382 Lean lines, including the two background
  pairing files under verification. Lean checks (4.2), the spatial
  Leibniz sum bound for Proposition 4.3 with an ordinary L² test of
  finite dissipation, and the spatial norm bound for the continuous
  Gaussian mixed pairing in Proposition 4.4. The pure dissipation
  test domain and identification with the physical spatial derivative
  remain to be checked.
- Lean checks the weighted particle identity and (4.10), which give
  the diagonal bound in (4.9). Its agreement with the perturbative
  collision form and the differentiated weighted estimates are next.
- Lean checks the velocity Leibniz identity (4.4) at positive angular
  cutoff. The zero-cutoff argument uses a Gaussian bound for the
  differentiated Maxwellian and the same input difference integral
  as the Phase 3 Lipschitz estimate. The test difference estimate is
  verified. The absolute background pairing and the cutoff limit
  are in verification. The Phase 3 input difference bound was made
  public for this reuse.

### 2026-12-05 03:14 PST — Phase 4 pure tests and differentiated backgrounds

- Reread ROADMAP §R and the README review notes. The 01:00 instruction
  and 00:55 protocol remain current. Updated the kernel docstring to
  record the two implicit hypotheses from the 00:45 approval. The
  verified proofs use the default heartbeat limit.
- Section 4 has 3,412 Lean lines. This count excludes reuse edits in
  Spaces and Trilinear. The Phase 1 velocity truncations now live in
  Spaces/Density/VelocityTruncation and approximate in pure dissipation.
  Lean checks the (X^0) test-domain extension of the Proposition 4.3
  Leibniz sum and its agreement on the ordinary (L^2) graph. The
  remaining spatial derivative identification is on the smooth core.
- Lean checks the full angular-limit velocity Leibniz expansion (4.4)
  with every square-root Maxwellian derivative. Both low-order
  Lipschitz and high-order two-velocity-derivative bounds for the
  weighted sum's A2 terms build. These are velocity bounds. Their
  spatial Sobolev allocation and the final sum are pending.
- Lean checks the weighted diagonal coercivity (4.9) on the finite
  weighted collision-energy domain, including the local (L^2)
  remainder and agreement with the smooth collision form. It also
  checks the far cutoff weight commutator for a differentiated
  Maxwellian, reusing the Phase 3 angular and Gaussian estimates.
  The local Gaussian bounds and the (H^1) remainder build. The
  local bounded-background remainder is in verification.
- Next are the signed local commutator term, the weighted mixed
  linear pairing of Proposition 4.5 and the spatial derivative
  estimates in Propositions 4.6–4.8.

### 2026-12-05 03:43 PST — Phase 4 weighted commutator and mixed cancellation

- Reread ROADMAP §R and the README review notes. The 01:00 instruction
  and 00:55 overnight protocol remain current. All verified declarations
  in this pass use the default heartbeat limit.
- Section 4 has 4,843 Lean lines, including the continuous mixed
  extension under verification. The declaration index has 967 entries
  across the paper folder. The Section 4 count excludes the reuse edits
  in Spaces, Velocity and Trilinear.
- Lean checks both velocity weight-commutator bounds for each
  differentiated Maxwellian. They use the exact angular-cutoff
  gain identity and its limit. The far and local estimates reuse
  the Phase 3 bounds with the Gaussian envelope of the derivative.
- Lean checks (4.6) on the Schwartz core. At positive cutoff the
  reflected odd increment integrates to zero. The even increment
  gains a second angular moment and the remaining term uses the
  scalar cancellation lemma. Both are controlled by the two
  Gaussian-weighted (L^2) norms, uniformly in the cutoff. The
  angular-limit theorem therefore gives the bound for the common form.
- Next are the continuous extension of (4.6), its weighted derivative
  bound and the spatial derivative allocation in Propositions 4.6–4.8.

### 2026-12-05 04:08 PST — Phase 4 full phase derivatives and linear coercivity

- Reread ROADMAP §R and the README review notes. The 01:00 instruction,
  00:55 protocol and 00:45 approval remain current. The checked
  declarations in this pass use the default heartbeat limit.
- Section 4 has 6,375 Lean lines, including the Gaussian derivative
  transfer under verification. The declaration index has 1,030 entries
  across the paper folder. The Section 4 count excludes Phase 3 helper
  edits and the velocity mixed-form extension.
- Lean checks the continuous form (4.6) on Gaussian-weighted L²,
  including its agreement with the Schwartz pairing. For Proposition
  4.5, the remaining derivative transfer conjugates each derivative by
  the Gaussian and absorbs the resulting polynomial with the exponent
  difference between 1/103 and 1/104.
- Lean checks the full spatial and velocity Leibniz test identity (4.4)
  on smooth compact phase inputs. The spatial argument uses absolute
  phase integrability and Fubini at zero angular cutoff. The velocity
  rule differentiates the Maxwellian as in the paper.
- Lean checks the differentiated diagonal of Proposition 4.8 on
  Schwartz inputs, with a weighted dissipation norm for every
  strictly lower-order term. The low-order linearized commutator
  uses a Gaussian-localized fractional Sobolev norm controlled by
  the weighted dissipation. There is no extra H¹ hypothesis.
- Lean checks the mixed graph's spatial slice bounds at reduced
  velocity weights. The high-first-order velocity estimate of
  Proposition 4.6 now needs two ordinary derivatives only after
  Gaussian localization of the weighted second input. This keeps
  the velocity loss in that proposition's energy weights.
- Next are the spatial allocation and density for Proposition 4.6,
  the modified-weight global-range bound in Proposition 4.7 and the
  remaining weighted mixed pairing norm in Proposition 4.5.

### 2026-12-05 04:36 PST — Phase 4 spatial Hölder and derivative allocation

- Reread ROADMAP §R and the README review notes. The 01:00 instruction,
  00:55 protocol and 00:45 approval remain current.
- Section 4 has 7,767 Lean lines. The declaration index has 1,106
  entries, including declarations under verification. No heartbeat
  limit was raised.
- Lean checks that compact smooth derivatives give the components of
  the mixed Hilbert graph and that the ordinary and collision velocity
  slice norms respect a.e. equality. It also checks the spatial Hölder
  estimates and the one-, two- and three-derivative budgets used in
  the four cases of Proposition 4.6.
- The high-first-order input bound is being tightened to preserve the
  two mixed energy products of Proposition 4.6. For the singular
  localized term, the squared L² norm of the Gaussian-localized first
  input is controlled by its collision energy. This avoids an
  ordinary L² times ordinary L² term in the integrated estimate.
- The current argument uses the soft-potential inequalities required
  by Theorem 1.3. The extension to the unrestricted range in the
  statement of Proposition 4.6 remains open. Next are the sharp
  component bound, its density extension and the remaining modified
  weight and mixed estimates.

### 2026-12-05 05:03 PST — Phase 4 weighted derivative on the energy graph

- Reread ROADMAP §R and the README review notes. The 01:00 instruction,
  00:55 protocol and 00:45 approval remain current.
- Section 4 has 9,279 Lean lines. The declaration index has 1,183
  entries across the paper folder. The current builds use the default
  heartbeat limit.
- Lean checks the four derivative allocations of Proposition 4.6 in
  the soft range, with the two mixed energy products preserved.
  It checks the full finite sum, its trilinear extension to the
  energy-dissipation graphs, and its agreement on the smooth core
  with the tested distributional derivative. The same test bound
  extends to pure collision energy through the velocity truncations.
- Lean checks the integrated weighted mixed estimate for each
  differentiated term in Proposition 4.5, in the full range
  (0<s<1, gamma>-3). The loss from Gaussian exponent (1/103)
  to (1/104) controls every phase derivative by the integer
  Sobolev norm of the localized source.
- Next are the sum and physical agreement in Proposition 4.5, the
  phase graph coercivity for the first linearized operator, and the
  remaining sharp modified-weight estimate. The hard-potential
  extension of Proposition 4.6 remains open.

### 2026-12-05 05:31 PST — Phase 4 linearized energy forms

- Reread ROADMAP §R and the README review notes. The 01:00 instruction,
  00:55 protocol and 00:45 approval remain current.
- Section 4 has 10,913 Lean lines and the index has 1,255 entries across
  the paper folder. The builds use the default heartbeat limit.
- Lean checks the smooth-core Proposition 4.5 estimate at the paper's
  Gaussian exponent and the integrated Proposition 4.8 estimate with
  every lower phase derivative accounted for. Density transfers
  the first-linearized coercivity to the continuous mixed graph form.
  The second-linearized form is being checked against the same graph.
- Documented two missing proof steps in the README under the 00:55
  protocol: the extra hard-potential weight in Proposition 4.6 and
  the differentiated Gaussian extension of the sharp estimates in
  Proposition 4.7. The local soft-range proof uses the results already
  established for its parameter range.
- Next, finish the second linearized energy form and check the
  Section 4 deliverables. The frozen solver also needs density of
  the ordinary energy core and the bounded inclusion of its
  velocity-regularized test space.

### 2026-12-05 05:57 PST — Section 4 verification and frozen equation

- Reread ROADMAP §R and the README review notes. The 01:00 instruction,
  00:55 protocol and 00:45 approval remain current. Work continues on
  §5 under the protocol while the printed (4.1), the hard part of
  Proposition 4.6, and the differentiated estimate for Proposition 4.7
  remain open as documented in the README.
- Section 4 has 11,034 Lean lines in 80 files, including the aggregate
  Section4.Estimates. The files are grouped by background estimates,
  Leibniz identities, mixed velocity and phase bounds, coercivity,
  particle forms, spatial bounds, and weighted estimates and forms.
  The aggregate builds. Seven axiom checks on the principal estimates
  return propext, Classical.choice, and Quot.sound only.
- Section 5 has 1,178 Lean lines, with 478 supporting lines in the
  ordinary energy density and restriction modules under Spaces.
  Lean checks that the velocity-regularized test space embeds densely
  in the energy space and boundedly in the energy-dissipation space.
  The transport form uses the negative energy adjoint so that the
  weighted transport commutator has the correct sign in the weak
  equation. Lean checks the frozen Gårding data and the spatial
  first- and second-linearized forms. The Hahn–Banach weighted
  existence specialization is being checked.
- Next, extend the spatial trilinear form through its energy estimate
  and complete the physical-test identification and the nonlinear
  iteration. The latter are needed for the approved statement of
  Theorem 1.3 and the spatial continuation used in Theorem 1.4.

### 2026-12-05 06:24 PST — Frozen solutions and spatial tests

- Reread ROADMAP §R and the README review notes. The 01:00 instruction,
  the 00:55 protocol and the 00:45 C1.5 approval remain current. The
  frozen construction uses the shared linear evolution framework,
  velocity regularization and the full spatial domain.
- Lean checks frozen existence for the weighted and spatial-only energy
  spaces, including the framework energy bound. The spatial test lift
  now inverts the positive Sobolev symbol and recovers the physical
  pairing from the spatial energy inner product on Schwartz tests.
  Section 5 has 2,028 Lean lines and the supporting density and
  restriction files have 478 lines.
- The shared Section 6 macro basis, its dual tests, the transport
  coefficient expansion and the phase projection have 485 Lean lines.
  Section 6 has 177 lines in progress on the microscopic coercivity
  pairing and the algebra of the combined energy. Recorded the printed
  derivative ranges and interaction-term sign in the README.
- Next, identify the lifted spatial transport and collision terms.
  The physical weak equation and nonlinear iteration remain open.
  The next Section 6 estimates use the microscopic dissipation and the
  dual tests for the macroscopic equations.

### 2026-12-05 06:50 PST — Spatial test identity and microscopic coercivity

- Reread ROADMAP §R and the README review notes. The 01:00 instruction,
  00:55 protocol and 00:45 C1.5 approval remain current.
- Section 5 has 2,844 Lean lines, including the frozen energy ball,
  the common physical weak equation and the spatial test lift. Lean
  checks the physical time, transport and initial terms for separated
  tests. The compact collision adjoint and the agreement of the spatial
  graph pairing with its velocity-slice formula also build.
- The frozen difference source is square integrable in the dual of
  the graph. The next iteration proof uses a zero-data correction
  with the next frozen coefficient. The correction inequality will
  control the differences of these constructed iterates.
- Section 6 has 731 Lean lines and the shared MacroMicro files have
  517 lines. The summed microscopic coercivity of (6.10) now builds
  on the spatial graph with the same linearized form as in §5.2.
  Lean also checks annihilation of the hydrodynamic tests by the
  symmetric self-collision and the bounded phase projection's physical
  slice formula. The linear moment estimates are being checked.
- Next, assemble the frozen correction and finish its convergence
  estimates. Extend the collision test adjoint to the graph and apply
  the physical weak equation. The nonlinear macroscopic moment bounds,
  interaction estimate and global continuation still remain.

### 2026-12-05 07:18 PST — Iteration convergence and angular polynomial bound

- Reread ROADMAP §R and the README review notes. The 01:00 instruction,
  the 00:55 protocol and the 00:45 C1.5 approval remain current.
- Section 5 has 4,089 Lean lines, including the nonlinear iteration
  assembly under verification, and the density and restriction files
  have 478 lines. Lean checks the implicit frozen recurrence, the
  geometric Cauchy estimate in the time-energy space and passage
  to the limit in the dual collision source. The final assembly
  still needs a successful build.
- Section 6 has 1,032 Lean lines and the shared MacroMicro files have
  517 lines. Lean checks the linear collision moment estimates, the
  quadratic polynomial remainder and the uniform angular bound for
  the full polynomial increment in (6.7). The first-order term uses
  transverse angular cancellation. The remaining velocity integral
  needs a Gaussian bound and passage to the cutoff limit.
- Next, instantiate the nonlinear iteration on both Section 5 spaces
  and identify the spatial collision test on the graph. The physical
  local theorem, moment laws, interaction estimate and global
  continuation remain open. All source declarations retain the
  default heartbeat budget.

### 2026-12-05 07:45 PST — Local energy solutions and the velocity part of (6.7)

- Reread ROADMAP §R and the README review notes. The 01:00 instruction,
  the 00:55 protocol and the 00:45 C1.5 approval remain current.
- Section 5 has 4,792 Lean lines and its supporting density and
  restriction files have 478. The nonlinear iteration now builds on
  both the weighted and pure spatial graphs. It converges in the full
  time-energy norm and satisfies the framework weak equation. Lean
  also checks the compact spatial collision adjoint, the approximation
  of Schwartz tests by compact tests and continuity and physical
  agreement of the undifferentiated spatial graph pairing.
- Section 6 has 1,576 Lean lines and the shared MacroMicro files have
  560. The full Schwartz bound (6.7) builds for arbitrary real velocity
  weights. This includes the cutoff pre/post representation and the
  Gaussian-weighted relative-power integral. The shared divergence
  identity for the momentum stress builds and supplies the elliptic
  expression used in Lemma 6.3.
- Next, check the lifted nonlinear identity, the graph extension of
  (6.7) and the exact viscous energy balance. The linearized test lift,
  the macroscopic weak equations, interaction inequality and
  continuation still need proofs. All source declarations retain the
  default heartbeat budget.

### 2026-12-05 08:15 PST — Physical spatial tests and form-domain moments

- Reread ROADMAP §R and the README reviewer notes. The 01:00 instruction,
  00:55 protocol and 00:45 C1.5 approval remain current.
- Section 5 has 5,924 Lean lines and the density and restriction support
  has 478. Lean checks the physical spatial weak identity on all compact
  smooth spacetime tests and on any jointly measurable representative
  with the required almost-everywhere slice agreement. The test lifts
  recover both linearized terms, the nonlinear pairing and the initial
  value. Next, check the assembly with the Toolkit's lpUncurry and the
  local iteration to obtain the physical Theorem 5.5. The weighted
  adjoint lift for Theorem 1.3 remains open.
- Section 6 has 1,561 Lean lines and shared MacroMicro has 560. Lean
  checks the form-domain extension of the velocity estimate (6.7) for
  both nonpositive exponents and the exact viscous energy identity.
  Next, establish the spatial moment bounds and the weak macroscopic
  equations, then the interaction estimate and continuation.
- Section 4 totals 11,109 Lean lines including later density and
  representative agreements used in Sections 5 and 6. The documented
  printed estimates remain pending review. All current proof
  declarations use the default heartbeat budget.

### 2026-12-05 08:43 PST — Theorem 5.5 and the forward linearized estimate

- Reread ROADMAP §R and README review notes. Applied the 09:45 global-first
  ordering and re-baselined budgets. The local very-soft-only Prop. 3.3
  and Cor. 3.15 inputs and any lift work specific to that range are
  deferred until after the global theorems. The weighted lift needed
  for the weighted global branch remains open. Theorem 1.4 uses the
  spatial test lift, which now builds.
- Section 5 has 6,000 Lean lines plus 478 lines of density and
  restriction support. Theorem 5.5 builds with the canonical physical
  weak formulation and a jointly measurable representative from the
  Toolkit's L² isometry. The weighted local theorem still needs its
  adjoint lift. Section 4 has 11,109 lines. The README records the four
  printed estimate issues for review.
- Section 6 has 2,825 Lean lines and shared MacroMicro has 736. Lean
  checks the weak velocity moment equation, the exact transport
  decomposition for (6.3), collision conservation on the global graph
  and the macroscopic null space in the linearized term. Lean also
  checks the forward inequality for the full linearized operator with
  prescribed forcing after the viscosity limit.
- Next, complete the weaker triple to identify the forward solution
  with the nonlinear iterate, and continue the moment estimates and
  interaction bound. All source declarations use the default heartbeat
  budget. The new bundling of the lower collision form is still in
  progress.

### 2026-12-05 09:11 PST — Identification and spatial moment bounds

- Reread ROADMAP §R and the README review notes. The updated 09:50
  instruction sets the final checkpoint at the end of Phase 7.
  Theorem 1.4 remains the next proof milestone. The very-soft-only
  items for Theorem 1.3 remain deferred as recorded above.
- Lean checks the identification of the full linearized forward
  energy solution with the actual local nonlinear iterate. The
  lower triple uses the same physical forms and the framework's
  uniqueness theorem. The viscosity-limit energy inequality now
  applies to the local solution.
- The polynomials defining the spatial projection commute with
  every stored weak spatial derivative. The microscopic graph
  dissipation equals the sum in (6.10). Lean checks both allocations
  of the ordinary and collision velocity norms in each differentiated
  quadratic moment, and the reduction of the linearized moment to
  the microscopic part on the full velocity graph.
- Current Lean lines total 11,109 in Section 4, 5,997 in Section 5
  plus 478 in its support modules, 4,097 in Section 6, and 867 in
  shared MacroMicro. Section 7 has no new lines yet. The declarations
  use the default heartbeat budget.
- Next, assemble the differentiated moment equations and the
  macroscopic interaction bound, then combine them with the
  microscopic nonlinear estimate and glue the local solutions.

### 2026-12-05 09:39 PST — Weak moment system and interaction identities

- Reread ROADMAP §R and the README review notes. The 09:50 instruction
  remains in force. Phase 6 is the next proof milestone and Phase 7
  is the final checkpoint. The very-soft-only work and the pending
  paper corrections remain recorded in the README and the 08:43 entry.
- Lean checks all thirteen weak moment equations with the microscopic
  linearized moment and the full nonlinear term. The five conserved
  moments have the divergence of the corresponding flux in the
  spatial L² graph. The macroscopic projection is continuous into
  the collision graph from the spatial energy norm.
- The spatial energy form now evaluates to its exact Leibniz sum on
  the solution graph. Its self-collision vanishes in the macroscopic
  test slot by the symmetry of the Leibniz coefficients and collision
  conservation. The four-term nonlinear energy decomposition is
  being checked.
- The shared stress pairing controls the spatial momentum gradient
  using weak first derivatives. The time product rule for an
  interaction pairing with one spatial derivative builds on the
  same first-derivative domain. It uses the Toolkit's difference
  quotient bounds and product rule for primitives. The remaining
  work is to apply these identities to the differentiated moments
  and close the bounds needed for the modified energy and continuation.
- Lean line counts are 11,109 in Section 4, 6,001 in Section 5 plus
  478 support lines, 5,127 in Section 6, and 1,374 in shared MacroMicro.
  Section 7 has no new lines. The default heartbeat budget is in use.

### 2026-12-05 10:06 PST — Nonlinear energy bound and conserved time moments

- Reread ROADMAP §R and the README review notes. Applied the 09:50
  checkpoint and 09:45 global-first ordering. The final checkpoint
  remains Theorem 1.5, and work on the deferred very-soft-only branch
  remains scheduled after the global theorems.
- Lean checks (6.11) on the spatial collision graph. In each mixed
  term, the minimum in Theorem 1.2 places the collision norm on the
  microscopic input. The macroscopic product estimate passes from
  compact smooth coefficients to the weak derivative domain. The
  Gaussian synthesis and that estimate give the two-macroscopic-input
  term. The microscopic pair uses the existing Proposition 4.3.
- The conserved coefficients have time primitives with source given
  by their negative spatial flux divergences. A shared theorem
  commutes weak spatial derivatives with these time primitives.
  Next, use the differentiated collision moment bounds to obtain
  time derivatives of the thirteen moments, assemble (6.8) and the
  modified energy, and prove the continuation identity.
- Lean line counts are 11,109 in Section 4, 6,001 in Section 5 plus
  478 support lines, 6,166 in Section 6, and 1,475 in shared MacroMicro.
  Section 7 has no new lines yet. The default heartbeat budget is in use.

### 2026-12-05 10:33 PST — Integrated microscopic energy and weak collision derivatives

- Reread ROADMAP §R and the README review notes. The 09:50 final
  checkpoint and 09:45 global-first order still apply. The current
  work is in Lemmas 6.2–6.3, on the global parameter range.
- Lean checks the integrated (6.9), with the actual local solution's
  forward energy, coercivity, and the nonlinear bound (6.11).
  The differentiated collision moments obey the weak Leibniz rule
  on the solution graph and their zeroth order agrees with the
  collision term of the physical weak equation.
- In (6.6) the estimates for a differentiated Gaussian polynomial
  test allow either of the two inputs to carry the collision norm
  after taking the spatial L² norm. This places it on the
  microscopic input in either mixed term. Next, sum the component
  bounds, derive the moment time primitives, and assemble (6.8).
- Lean line counts are 11,109 in Section 4, 6,001 in Section 5 plus
  the 478 support lines, 6,904 in Section 6, and
  1,646 in shared MacroMicro. There are no Section 7 lines yet.
  The default heartbeat budget is in use.

### 2026-12-05 12:00 MST — Quadratic moment estimate and time sources

- Reread ROADMAP §R and the README review notes. The 11:55 note
  schedules grouping of the Section 6 moment and energy modules
  and the Section 5 frozen and weak-test modules for the Phase 6
  close. The 09:50 final checkpoint remains Theorem 1.5.
- Lean checks (6.6) for the thirteen dual tests. The spatial
  L² result uses the ordinary energy, the gradient of the
  macroscopic coefficients, and microscopic collision dissipation.
  The linearized moment bound in (6.5) uses microscopic collision
  dissipation at the same spatial order.
- The actual local solution now has time primitives for the
  thirteen undifferentiated moments, with square-integrable spatial
  L² sources. The integrated interaction row estimate is checked
  in shared MacroMicro. Next, finish differentiating the primitives,
  combine the density, momentum and energy rows, and use (6.8)
  and (6.9) for the continuation argument.
- Lean line counts are 11,109 in Section 4, 6,001 in Section 5 plus
  the 478 support lines, 8,343 in Section 6 and
  1,737 in shared MacroMicro. Section 7 has no new lines.
  The default heartbeat limit is in use.

#### To fix at Phase 6 close

- `JFAKernel.hasWeakLineDeriv_spatialMomentSource` reached the default
  heartbeat limit after separating the component derivative proofs,
  the L² representative rule for the sum, and the index rewrites.
  A scratch check with `#count_heartbeats` and a 1M limit passed.
  Lean printed 938 for the command counter, while the profiler
  recorded 91.8 seconds in the final elaboration tactic and the
  default build failed. Use a temporary local 1M limit and revisit
  the definitional equality at close-out.

The local heartbeat increase was removed after making the three
component forms opaque to elaboration in the assembly proof.
The assembled derivative builds at the default limit.

### 2026-12-05 12:28 MST — Differentiated interactions and continuation traces

- Reread ROADMAP §R and the README review notes. The 12:20 user
  decision adds the reusable, energy-space-parametrized interface
  before Phase 7. The 11:55 module grouping remains scheduled for
  the Phase 6 close. The final checkpoint is Theorem 1.5.
- Lean checks the moment primitives through spatial order N − 1
  and the integrated density, temperature, and momentum rows.
  The momentum stress cancels the common temperature time
  derivative. The finite sum of the three coefficient gradients
  controls the macroscopic seminorm in the microscopic inequality.
- The weak evolution has a common dual-valued time primitive.
  Lean checks its endpoint test identity and the joining lemma
  for two finite primitives. Next, use the row norms and the
  interaction combination to finish (6.8), and use the endpoint
  identity to continue the local solution.
- Shared reusable pieces now include
  `ae_eq_spatialDerivative_of_moment_primitive` (spatial Hilbert
  values and a direction), `ae_integral_momentInteraction_row_energy`
  (moment and gradient fields), and `momentInteractionBilin`
  (any energy space with bounded moment and gradient maps).
  The remaining interface assembly will be recorded at Phase 6 close.
- Lean line counts are 11,109 in Section 4, 6,001 in Section 5 plus
  the 478 support lines, 9,734 in Section 6 and
  2,051 in shared MacroMicro. There is no Phase 7 code yet.
  The default heartbeat budget is in use.

### 2026-12-05 13:08 MST — Resumed interaction estimate assembly

- Reread ROADMAP §R and the README review notes. The 13:08 note
  requests a status entry and continuation through Phase 7.
  The 12:20 interface requirement remains scheduled at Phase 6 close.
- The bounded bilinear interaction and its energy bound build.
  The algebra combining the three rows also builds. A local
  elaboration error in the differentiated moment norm is the
  next fix. The full (6.8) and the global theorems remain open.
- Lean line counts are 11,109 in Section 4, 6,001 in Section 5 plus
  478 support lines, 9,975 in Section 6 and
  2,051 in shared MacroMicro. Phase 7 has no code yet.


### 2026-12-05 13:36 MST — Theorem 1.4 verified and reuse interface in progress

- Reread ROADMAP §R and the README review notes. Acted on the 11:55
  grouping request and the 12:20 weighted interface request. The
  09:50 final checkpoint is still Theorem 1.5.
- Theorem 1.4 built as `JFAKernel.globalExistence_L2`. It uses one
  jointly measurable physical field on all finite horizons and proves
  `MemLp` at exponent infinity on the entire positive time axis.
  The integrated form of (6.8) combines with (6.9) to give the small-data
  modified energy estimate. The local lifespan is uniform on the
  modified energy ball. The continuation joins true dual-valued
  time traces at interior restart times.
- Grouped Section6/Moments into Conservation, Projection, Collision,
  Linearized, Transport and Time. Grouped Section6/Energy into
  Interaction, Bounds, Pairings and Forward. Grouped Section5/Frozen
  into Iteration, Bounds and Forms, and Section5/WeakTests into Adjoint
  and Physical. Updated imports and README links.
- The interface uses the weighted derivative subset and exponent
  inequalities for `dissipationRestriction`.
  `spatialMomentPrimitives_of_velocityMomentTests` recovers the full
  moment primitives from the physical tests after that restriction.
  The shared `momentInteractionPullback` transfers a bounded interaction
  to any stronger energy space via a continuous linear map.
  The scalar energy combination now lives in shared MacroMicro.
  The Gaussian projection lift into the weighted collision graph and
  the post-move verification are in progress.
- Lean line counts are 11,109 in Section 4, 6,038 in Section 5 plus
  the preexisting 478 support lines, 11,660 in Section 6, 2,161 in
  shared MacroMicro and zero in Section 7. Current declarations use
  the default heartbeat budget. Phase 7 follows the verified interface.


### 2026-12-05 13:43 MST — Phase 6 checkpoint and start of the weighted proof

- Reread ROADMAP §R and the README review. The verified Theorem 1.4
  checkpoint and the 12:20 reuse interface are complete. Proceeding to
  the 09:50 final checkpoint, Theorem 1.5.
- `#print axioms` for `JFAKernel.globalExistence_L2`, the integrated
  estimates, the continuation theorem and the weighted interface
  reports only `propext`, `Classical.choice` and `Quot.sound`.
- `dissipationRestriction` takes a subset of derivative indices and
  smaller bracket exponents for the retained indices. The specialization
  `spatialDissipationRestriction` preserves the physical representative.
  `WeightedMomentPrimitives` uses the corresponding energy and graph
  restrictions. `spatialMomentPrimitives_of_velocityMomentTests`
  recovers the moment equations and their weak derivatives from the
  physical scalar test identities. `weightedMacroPart` and
  `weightedMicroPart` act on the original mixed graph and commute with
  the spatial restriction. `exists_integrated_weightedMacroscopicEstimate`
  instantiates (6.8) in that graph via `momentInteractionPullback`.
  Shared MacroMicro also contains the velocity tensor weak derivative
  and the small-energy combination. None of the existing statements
  changed during the refactor.
- The standard linters and the Batteries audit were started. The latter
  also reports preexisting warnings in imported modules. The post-format
  rebuild is in progress after wrapping the long lines.
- Lean line counts are 11,109 in Section 4, 6,038 in Section 5 plus the
  preexisting 478 support lines, approximately 12.1k in Section 6 and
  2.2k in shared MacroMicro. The next analytic work is the regularity of
  the weighted Riesz test lift and the mixed microscopic forward energy
  in (6.12)–(6.16).

### 2026-12-05 14:09 MST — Weighted test regularity

- Reread ROADMAP §R and the README review. The 12:20 weighted interface
  remains the basis for the macroscopic part of Theorem 1.5. The 09:50
  final checkpoint remains in force.
- Lean built the difference quotient test lemma and the enlargement
  of the mixed Sobolev graph by one total and one velocity order.
  The enlargement uses weak derivative commutation and the existing
  component graphs. Lean also built the velocity (H^1) bound that
  retains the power (s+gamma/2) from Proposition 2.2.
- The weighted viscous test inclusion uses that power because a
  velocity derivative costs (
ho=|2s+gamma|) in the modified
  graph. On the paper's range (
ho<3/2), the inclusion only needs
  (
ho/2le 1). This keeps the approved one extra bracket power.
  Checking the phase version of the estimate and the scaled
  multiplier bounds used to construct the Riesz lift.
- For Proposition 4.7, the quartic Gaussian decomposition in the
  Theorem 1.2 proof gives a route for the differentiated background.
  In the signed remainder, expand the polynomial in the partner
  velocity using conservation of momentum. Each resulting polynomial
  factor comes with a positive Gaussian power. In the quartic terms,
  reserve some of the partner Gaussian for the polynomial and apply
  the product difference identity. The term with the increment of
  the polynomial multiplier uses the regularized collision measure.
  These estimates still need to be checked.
- Lean line counts are about 11.2k in Section 4, 6.1k in Section 5
  plus 478 preexisting support lines, 12.1k in Section 6, 2.2k in
  shared MacroMicro and 980 in Section 7. The default heartbeat
  budget is unchanged.

### 2026-12-05 14:37 MST — Weighted Riesz lift and microscopic bounds

- Reread ROADMAP §R and the README review. Read the 14:30 user decision
  and the Toolkit WeakSolutions design and README. The next time
  identities will use `MemW`, its operator transfer lemmas, and the
  integrated energy identities. The Phase 5 and 6 retrofit is deferred
  until Theorem 1.5. The Toolkit framework and semigroup files have
  remained untouched.
- Lean built `exists_weightedRieszLift` and
  `JFAKernel.exists_modifiedRegularizedToDissipation`. A compact smooth
  physical test has an energy Riesz representative with the extra mixed
  derivative order and bracket weight needed in the regularized test
  space. The regularized inclusion retains the full soft-potential range
  needed for Theorem 1.5. The collision and transport pairings on these
  lifted tests still need to be identified.
- Lean built the transport weight estimate for (K_2), the finite
  triangular dissipation combination for (6.16), and the Gaussian
  smoothing estimate for (K_5) retaining the lower velocity
  derivatives. The latter addresses the step after the printed
  Lemma 6.6. Recorded the derivative issue in the README.
- Lean built the polynomial representation of Maxwellian derivatives
  and its pre/post momentum expansion for Proposition 4.7. The
  quartic test increment with a smooth partner multiplier is being
  checked. The signed remainder estimate and weighted phase allocation
  still follow.
- `#print axioms` reports only `propext`, `Classical.choice` and
  `Quot.sound` for the two test-space results, the transport and
  Gaussian bounds, and the triangular combination. The default
  heartbeat budget is unchanged.
- Current Lean counts are about 11.2k in Section 4, 6.1k in Section 5
  plus 478 preexisting support lines, 12.1k in Section 6, 2.2k in shared
  MacroMicro, and 2.6k in Section 7. The declaration index now has 2,306
  entries.

### 2026-12-05 15:05 MST — Differentiated trilinear bound and physical transport test

- Reread ROADMAP §R and the README review. The 14:30 decision on
  the Toolkit WeakSolutions framework remains the latest reviewer note.
  The Phase 5 and 6 retrofit follows the Theorem 1.5 checkpoint.
- Lean built `JFAKernel.exists_enorm_backgroundCollisionPairing_le_global`.
  The proof distributes each Maxwellian derivative polynomial across
  three velocity factors using momentum conservation. It combines the
  signed Gaussian remainder with the absolutely integrable quartic
  terms. It retains the input norms and the full parameter range of
  Theorem 1.2. This supplies the noncommutator part of the differentiated
  velocity estimate used in Proposition 4.7.
- Lean built `weightedRieszLift_transport_eq`. It identifies the
  transport operator on the weighted Riesz lift with the physical
  transport test on the full weighted pivot. For the collision
  agreement, the next proof will represent the positive-cutoff output
  in the energy graph by integrating shifted smooth fields in relative
  velocity, then pass the cutoff limit in the tested forms.
- The local commutator can reuse the existing sharp estimate in
  `Trilinear/LocalCommutators/LocalCommutator.lean`. In the gain term,
  momentum conservation splits the differentiated Gaussian polynomial
  among the two incoming fields and the outgoing test. Gaussian
  localization bounds each polynomial multiplier in the norms used
  by that estimate. The polynomial cutoff identity and multiplier
  proofs are being checked. The unused direct translation argument
  can be dropped once the reuse proof builds.
- Work on the microscopic equation continues with the Gaussian moment
  bound for the projection commutator and the negative-order
  interpolation in (6.14). Next are the weighted spatial trilinear
  allocation and the integrated microscopic energy estimate. The
  default heartbeat budget remains in force.
- Section 4 has 11,189 Lean lines, Section 5 has 6,055 plus 478
  preexisting support lines, Section 6 has 12,081, and shared MacroMicro
  has 2,172. Section 7 has 4,157 lines including work in progress.

### 2026-12-05 15:34 MST — Proposition 4.7 and the top spatial energy component

- Reread ROADMAP §R and the README review. The 14:30 note still
  governs the time identities. The WeakSolutions retrofit follows
  the Phase 7 checkpoint.
- Lean built the full Proposition 4.7 form on the modified collision
  graph and the local energy solution in Remark 5.3. The proof uses
  the sharp local commutator after redistributing the Maxwellian
  polynomial. Removed the unused translation-based draft from this
  phase. The local solution still needs the physical collision pairing
  on the lifted tests.
- Lean built the projected Gaussian moment pairing for `K3`,
  interpolation (6.14), and the lower-weight absorption used for
  `K41` and `K5`. The paper's `K3` proof assumes `|α| ≤ N−1`,
  while (6.12) also has `|α| = N, β = 0`. The README records the
  missing top spatial case and proposes using the full perturbation
  for those components so that transport commutes. The cross
  collision tests then involve spatial derivatives of the Gaussian
  coefficients, which are included in the spatial dissipation.
- Lean built the cutoff output as an element of the weighted pivot,
  relative-speed restriction of the collision measure, and the
  absolute phase bound uniform in both cutoffs. Next, identify the
  cutoff output with its symmetric pairing, use the uniform bound
  on the core, and pass the limits on the Riesz lift.
- Lean counts are 11,285 lines in Section 4, 6,133 in Section 5
  including 478 preexisting support lines, 12,081 in Section 6,
  2,172 in shared MacroMicro, and 5,403 in Section 7 including
  work in progress. Phase 3 remains at 11,531 lines.

### 2026-12-05 16:03 MST — Cutoff collision testing and weighted Riesz estimates

- Reread ROADMAP §R and the README review. The latest reviewer
  instruction is still the 14:30 WeakSolutions decision. The proof
  of the top-order spatial energy component remains open as noted
  in the README.
- Lean built the phase Fubini identity and the pivot representative
  for the collision operator with positive angular cutoff and bounded
  relative speed. Lean also built the cutoff Leibniz formula and
  both limits on absolutely integrable phase tests.
- Lean built the quantitative Riesz lift and its linearity on
  compact smooth tests. The bound is uniform for tests with common
  phase support, in the first two Schwartz seminorms. The
  differentiability of the time-dependent lift is still being checked.
- For the cutoff collision bound, conservation of kinetic energy
  transfers a common Gaussian from the two fixed smooth inputs to
  the test and background. The extra bracket is then a bounded
  Lipschitz velocity multiplier in the collision component norm.
  Lean built this bound. Next, apply it to each Leibniz term and use
  uniform boundedness and dense testing to identify the full
  collision pairing on the lift.
- Lean counts are 11,287 lines in Section 4, 6,134 in Section 5
  including 478 preexisting support lines, 12,081 in Section 6,
  2,172 in shared MacroMicro, and 6,724 in Section 7 including
  work in progress. Phase 3 remains at 11,531 lines.

### 2026-12-05 16:27 MST — Physical weak equation and weighted energy setup

- Reread ROADMAP §R and the README review. Applied the 16:25 note:
  removed the transparency override in `SpatialTranslation` and
  gave the collision coordinate and its translation map explicit
  types. Lean built the file at the default settings. Recorded the
  16:10 close-out and 16:20 kernel-bundle work for their specified
  place in the schedule.
- Lean built the two weighted collision identities on the compact
  test lift and `JFAKernel.modifiedNonlinearWeakSolution_physical_test`.
  This identifies the weak equation of the local weighted construction
  on the paper's tests. The macroscopic projection now acts continuously
  on the weighted energy pivot and agrees with the graph projection.
- Lean built strong continuity of position translations on the
  order-zero collision graph from the two square-integrable
  coordinates. Spatial convolution on this graph can commute with
  free transport after a velocity cutoff. The plan for the integrated
  energy uses the Toolkit weak initial-value and energy identities.
- The mixed terms in (6.13) need the lower velocity weight of (4.7)
  on the microscopic input. The local-existence corollary had
  already enlarged that factor to the ordinary energy. The velocity
  proof now keeps the lower norms and both choices in the minimum
  through the far commutator, with the near bound using its Gaussian
  localization. Lean is checking this refinement before its spatial
  allocation.
- Counts are 11,531 Lean lines in Phase 3, 11,287 in Section 4,
  6,134 in Section 5 including 478 preexisting support lines,
  12,081 in Section 6, 2,172 in shared MacroMicro, and 7,863 in
  Section 7 including work in progress.

### 2026-12-05 16:55 MST — Differentiated pairings and transport regularization

- Reread ROADMAP §R and the README review. The 16:50 note records
  the design-note relocation with no file edits requested. Applied
  the 16:45 and 16:55 line-length guidance to the files in progress.
- Lean built `exists_modifiedLocalPhysicalSolution`, including a
  jointly measurable representative. This is the local solution in
  Remark 5.3 in the physical weak formulation.
- Lean built the velocity form retaining the lower input weight and
  both choices in the minimum. Lean then checked the spatial
  allocation for the two mixed orders in (6.13) using the same
  two-derivative embedding as the local trilinear bound. The assembly
  with the macroscopic profiles remains.
- Lean built the order-zero spatial convolution, velocity cutoff
  convergence, and the passage to the scalar energy identity from
  regularized Toolkit `MemW` balances. The position shift group
  commutes with convolution, and its differentiated orbit acts by
  differentiating the convolution kernel. The application to the
  differentiated equation is still open.
- Lean built both independent-test differentiated linearized forms
  and the trace-testing tools needed to restrict the modified
  solution to its spatial equation. The restriction and reuse of
  the Section 6.1 moment and forward energy estimates are being
  checked. Next are the differentiated physical identities,
  the component energy bounds, and their continuation estimate.
- Lean counts are 11,531 in Phase 3, 11,290 in Section 4,
  6,164 in Section 5 including 478 preexisting
  support lines, 12,083 in Section 6, 2,172 in shared MacroMicro,
  and 9,373 in Section 7 including work in progress.

### 2026-12-05 16:24 PST — Weighted components and their energy balance

- Reread ROADMAP §R and the README review. Applied the 17:10 note
  by wrapping the listed lines in `SpatialTranslation`,
  `TransportDerivative`, and `MollifierPairing`. The close-out
  grouping and library move remain in the order specified in §R.
- Lean built the restriction of the modified local solution to the
  unweighted spatial equation and the transfer of the existing moment
  primitives and spatial energy control. It also checked the weighted
  transport commutator and the independent-test collision identities.
- Lean built the differentiation formula for spatial convolution on
  compact tests and the implication from tested regularizations to the
  scalar energy balance using the Toolkit's `MemW`. The remaining
  transport work is to connect the bounded regularization operators to
  its hypotheses and check the tested differentiated equation. The latter
  hit the default heartbeat limit, and its proof is being split.
- Lean built the global differentiated trilinear form with an
  independent collision test and the phase-space lift of the two
  velocity absorption estimates for (6.15). The next estimates are
  the mixed projection terms in (6.13), the sharp particle diagonal,
  and the macro transport contribution.
- Lean counts are 5,236 at the Phase 1 close and 2,457 added in
  Phase 2. Phase 3 closed at 11,531 new lines. Current counts are
  11,290 in Section 4, 6,171 in Section 5 including 478 preexisting
  support lines, 12,083 in Section 6, 2,172 in shared MacroMicro,
  and 10,990 in Section 7 including work in progress.

### 2026-12-05 16:53 PST — Component identities and weighted collision bounds

- Reread ROADMAP §R and the README review. The 17:10 reviewer note
  is still the latest. Its line wraps are in place. The Phase 7
  folder grouping, proof splits, and linters remain close-out tasks.
- Lean checked the differentiated equation on compact tests and the
  integrated energy identity for the full weighted component. The
  position mollifier and velocity cutoff act on the same collision
  graph and phase pivot. Their transport pairing vanishes on the
  diagonal. The default heartbeat limit was met after extracting
  the scalar source algebra and time scaling.
- Lean checked the weighted macroscopic time primitive using the
  Section 6 moments. It checked the macroscopic transport pairing and
  the integrated energy identity for the microscopic component below
  the top pure spatial order. The source bound for (K_3) uses the
  same unweighted macro gradient and micro dissipation as Section 6.
- Lean checked the mixed terms of (K_1) after subtracting the
  macro–macro term, the weighted transport bound for (K_2), and the
  individual linearized bounds for (K_4) and (K_5). The first
  linearized diagonal retains the lower velocity weight and strictly
  lower velocity derivatives. The second uses the lower velocity
  norm and the lower derivatives in the Gaussian remainder. The
  phase graph interpolation for a positive velocity order has built.
- Next are the weighted macro–macro bound, the zero velocity order
  absorption, the top pure spatial term, and the sum of the component
  estimates with the unweighted energy for continuation. Theorem 1.5
  remains open.
- Lean counts are 5,236 at the Phase 1 close, 2,457 added in Phase 2,
  and 11,531 added by the Phase 3 close. Current counts are 11,290 in
  Section 4, 6,175 in Section 5 including 478 preexisting support
  lines, 12,083 in Section 6, 2,172 in shared MacroMicro, and 12,899
  in Section 7 including work in progress.

## 2026-12-05 17:21 PST · Phase 7

- Read ROADMAP §R and the README review notes. Wrapped the nine lines in
  the 17:55 reviewer entry and checked the new energy files for lines over
  100 characters.
- Lean checked the weighted restart trace and the joint representative,
  the differentiated linearized cancellation on the macroscopic field,
  and the zero-velocity-order absorption with just the corresponding
  unweighted spatial derivative on the right. It also checked the
  equivalence of the selected energy with the weighted pivot norm.
- The Gaussian tensor estimate with a fixed Leibniz term and the compact
  tensor derivative formula have checked. The passage from these estimates
  to the weighted macroscopic projection is in progress. The spatial
  coefficients use the compact approximation from Lemma 6.1 and the
  velocity profiles use approximation in Schwartz topology.
- Next are the remaining macroscopic bound, the summed weighted estimate,
  and the use of the existing continuation theorem at the weighted restart.
  Theorem 1.5 remains open.
- Lean counts are 5,236 at the Phase 1 close, 2,457 added in Phase 2, and
  11,531 added by the Phase 3 close. Current counts are 11,290 in Section 4,
  6,215 in Section 5 including 478 preexisting support lines, 12,094 in
  Section 6, 2,172 in shared MacroMicro, and 14,357 in Section 7 including
  work in progress.

## 2026-12-05 18:48 Vancouver time · Phase 7 verification and close-out

- Lean built `JFAKernel.globalExistence_classical` with the proof of Theorem
  1.5. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.
- Re-read ROADMAP §R through the 18:40 entry and the README review notes.
  Followed the 18:28 placement instruction by declaring
  `CollisionKernel.instSigmaFiniteCollisionMeasure` beside `collisionMeasure`.
  Removed the local instance and duplicate local proofs in the macroscopic
  approximation and spatial translation. Wrapped the listed non-import lines.
- Followed the 16:10 grouping instruction. Moved 36 adjoint files into
  `Riesz`, `Cutoff`, `Weights` and `Regularity`. Moved 44 energy files into
  `Linearized`, `Projection`, `Nonlinear`, `Balance`, `Transport` and
  `Velocity`. Updated imports and links. Rebuilding after those changes.
  Next are helper extraction, linters and the final axiom check.
- Lean counts are 5,236 at the Phase 1 close, 2,457 added in Phase 2,
  and 11,531 added by the Phase 3 close. Current counts are 11,290
  in Section 4, 6,217 in Section 5 including 478 preexisting support
  lines, 12,094 in Section 6, 2,172 in shared MacroMicro, and
  15,717 in Section 7, compared with 15,730 before this close-out.

## 2026-12-05 19:02 Vancouver time · Phase 7 close-out in progress

- Re-read ROADMAP §R through the 18:55 note and the README review notes.
  Wrapped the non-import lines over 100 Unicode characters across Section 7.
  The rebuild exposed a layout issue in an inline proof of sigma-finiteness.
  Its callers now use the approved global instance. The full verification
  run will check the resulting files.
- Extracted checked helper lemmas for the spatial transport cancellation,
  weighted density bounds, quartic Gaussian multiplier, extended weak
  derivatives, and cutoff and background collision estimates. Logged their
  names in STATEMENTS.tsv. The theorem map now links to Theorem 1.5.
- The first standard-linter pass is finishing. It overlapped the dependency
  rebuild, so some files need a second pass with all imports present.
  Continuing the long-proof splits before the final build and axiom check.
- Lean counts are 5,236 at the Phase 1 close, 2,457 added in Phase 2, and
  11,531 added at the Phase 3 close. Current counts are 11,343 in
  Section 4, 6,217 in Section 5 including 478 preexisting support lines,
  12,094 in Section 6, 2,172 in shared MacroMicro, and 15,903 in Section 7.

## 2026-12-05 19:18 Vancouver time · Phase 7 close-out build

- Re-read ROADMAP §R through the 18:55 entry and the README review notes.
  Grouped the 16 transport files into `Energy/Transport/Mollification` and
  `Energy/Transport/Forms`. Updated all imports and source links.
- The long-proof pass extracted named lemmas across the spaces, trilinear,
  velocity, and Sections 4–7. The longest proof body in the current source audit
  is 88 lines. Some declarations have long hypothesis lists. All Section 7
  non-import lines are at most 100 characters.
- The two physical test proofs share the integrability and integral identity
  derived from the continuous collision pairings. The split proofs preserve
  the public statements. The full paper-folder rebuild is running.
- Lean counts are 5,236 at the Phase 1 close, 2,457 added in Phase 2, and
  11,531 added at the Phase 3 close. Current counts are 11,427 in
  Section 4, 6,251 in Section 5 including 478 preexisting support lines,
  12,124 in Section 6, 2,172 in shared MacroMicro, and 16,009
  in Section 7, compared with 15,730 before close-out.

## 2026-12-05 19:42 Vancouver time · Phase 7 checkpoint complete

- The full build of the paper folder passed with 4,112 jobs. Lean checked
  `JFAKernel.globalExistence_classical` for Theorem 1.5. It gives one physical
  weak solution on all finite horizons, with a global essential bound in the
  modified weighted energy space and local square integrability on the
  collision graph. The hypotheses are (1.2), the moderate soft-potential
  range, `N ≥ 4` and `ℓ ≥ N`.
- `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`
  for Theorem 1.5. The audited entry points for Theorems 1.1, 1.2, 5.5 and
  1.4 report the same axioms.
- Re-read ROADMAP §R through 18:55 and the README review notes before closing.
  Applied the 18:28 shared-instance placement and the 18:55 line wraps.
  The import audit found zero references to the moved module paths. All
  non-import lines in Section 7 are at most 100 characters. The longest
  audited proof body is 88 lines and the longest full declaration is 117
  lines. The new helpers are recorded in STATEMENTS.tsv.
- Standard linter elaboration succeeded on all 150 selected files. Two
  unused-section-variable warnings remain in `WeightRatios` and
  `SpatialMollifier`. Batteries reported 93 diagnostics across the import
  closure, with seven in the paper folder. These are the missing docstring
  at `PhaseDissipationSpace.ofGraph` and six unused arguments in
  `EvolutionSegments`, `TraceGluing`, `CutoffFubini`, `WeightRatios` and
  `MacroTensorConvergence`. The existing signatures were preserved.
- The paper folder grew from 64,452 to 65,215 Lean lines during close-out.
  Section 7 grew from 15,730 to 16,009. Counts at the previous checkpoints
  were 5,236 in Phase 1, 2,457 added in Phase 2 and 11,531 added by the Phase 3
  close. Sections 4–6 now have 11,428, 6,252
  and 12,124 Lean lines. The shared MacroMicro folder has
  2,172 lines.
- Stage B and the weak-solutions retrofit await checkpoint review. The
  deferred very-soft range of Theorem 1.3 follows them.

## 2026-12-05 20:22 Vancouver time · Stage B in progress

- Re-read ROADMAP §R through the directory reorganization note and scoped the
  extraction to the two approved shared folders and this paper folder.
- Moved the kernel bundle and its projections into AngularKernel/PowerLaw.
  Replaced the paper-local kernel name and migrated its dot-notation methods.
  The near-grazing bounds follow from (1.2). The whole-hemisphere lower
  bound in IsNonCutoff requires a separate hypothesis.
- The first baseline build under the reorganized module paths encountered
  missing imports in BobylevFormula/Basic and CollisionGeometry/CollisionInvariants.
  The trilinear extraction proceeds while the build dependencies are checked.

## 2026-12-05 20:27 Vancouver time · Stage B restarted on the reorganized tree

- Re-read the 20:35 and 16:20 entries in ROADMAP §R and the README review notes.
  Used the current Equations/Boltzmann paths and checked the changes carried over
  from the interrupted run. The kernel pilot passed in 3,243 jobs.
- The global forms and commutator proofs are in the shared trilinear folder.
  The global near-velocity bound uses some of the same lemmas as the local
  branch. Moved those prerequisites while keeping the local-range estimates
  in the paper. The 45 staged shared files total about 8,600 lines including
  prerequisites. The move preserves the public statements other than the
  approved kernel rename.
- Repointed the five wrapped paper imports and the corresponding extracted
  import missed by the directory reorganization. Started a focused build of
  the trilinear modules before the full checkpoint verification.

## 2026-12-05 20:37 Vancouver time · Stage B integration build

- Acted on the 20:30 reviewer note. The compiler accepted both baseline
  modules after the coordinator's import repairs. The restarted build
  also passed the relocated velocity graph and dimension-general
  almost-everywhere collision-evaluation lemma.
- The shared forms and top-level commutators contain about 4,900 lines.
  Their velocity-space and near-velocity prerequisites contain about
  3,700 lines. The local parameter-range theorems stay in the paper.
  The statement ledger records the kernel methods moved to the new
  namespace, the two dimension generalizations and source relocations.
- The collision-support audit found one missing direct Maxwellian Sobolev
  import and the follow-up audit found no missing named library dependencies.
  The compiler is still elaborating the paper and NonCutoff modules.
  Axiom checks and the environment linter are queued after that build.

## 2026-12-05 20:55 Vancouver time · Stage B declaration and line-length review

- Acted on the 20:45 reviewer note. The affected declarations use the common
  Boltzmann namespace within their files so the kernel methods have shorter
  relative names. Public declaration names and statements are unchanged by the
  formatting pass. Wrapped the remaining long expressions in touched files.
- Re-scanned the paper and NonCutoff. All Lean lines in the touched files meet
  the 100-character limit, apart from import paths. The scan found 13 older
  long lines in untouched paper files and two in untouched NonCutoff files.
- Before the formatting pass, Lean checked the entry points for Theorems 1.1
  and 1.2 with propext, Classical.choice and Quot.sound. The continuous collision
  form also built. The isolated artifact build is running on the final source.

## 2026-12-05 21:24 Vancouver time · Stage B final checks in progress

- Re-read ROADMAP §R through 20:45 and the README review notes.
- The standard Mathlib linter accepted all 46 new shared modules. The core
  axiom check passed for Theorems 1.1 and 1.2, the continuous form, and the
  new global-range commutator corollary.
- Theorem 1.4 has rebuilt. The final isolated build is checking the
  remaining Theorem 1.5 modules. The full axiom and Batteries commands
  run immediately after that build.

## 2026-12-05 21:27 Vancouver time · Stage B checkpoint complete

- The paper and NonCutoff builds passed in 4,132 jobs in an isolated Lake build
  directory. Both late namespace fixes passed in that full rebuild.
- The six axiom checks report only propext, Classical.choice and Quot.sound.
  These are Theorems 1.1, 1.2, 1.4 and 1.5, the continuous collision form, and
  the global-range commutator corollary.
- Re-read ROADMAP §R through 20:45 and the README review notes. The 46 new
  shared modules passed the standard Mathlib linter. Batteries reported 93
  diagnostics across the import closure, matching the Phase 7 count. The
  paper diagnostics have the same locations as at Phase 7. No diagnostics
  were reported in the new shared modules.
- The rename and source moves are recorded in STATEMENTS.tsv. The paper
  now has 58,065 Lean lines. The shared additions have 8,668 lines, including
  4,849 in the global forms and top-level commutators and about 3,700 in their
  common velocity-domain and near-velocity prerequisites.
- The bundle supplies forward support, angular tails, and two-sided
  near-grazing bounds. The whole-hemisphere lower bound in IsNonCutoff needs
  a separate hypothesis. The local-range estimates are in the paper.

## 2026-12-05 22:30 Vancouver time · Weak-solutions retrofit started

- Re-read ROADMAP §R through the 22:10 instruction and the 14:30 retrofit scope.
- The first batch connects the dense-test and Schwartz-test time primitives,
  weak spatial derivatives, and the conserved moment to the Toolkit lemmas.
- The remaining work covers the time-dependent weak trace and energy identities.

## 2026-12-05 22:39 Vancouver time · Weak-solutions retrofit checkpoint

- Acted on the 22:10 and 14:30 notes. The Toolkit initial-value identity and
  test separation now give the moment and trace primitives. The closed weak
  derivative gives the differentiated moment primitive. The two endpoint
  equations share the Toolkit bilinear primitive rule.
- The weighted viscous energy already uses the Toolkit Lions–Magenes identity.
  The moment interaction applies the Toolkit bilinear identity to bounded
  spatial difference quotients. Its slope limit still uses the collision
  argument's weak spatial derivative estimates. The general energy identity
  for bounded compatible maps does not cover this unbounded pivot operator.
  The local endpoint lemma is a candidate for promotion.
- Removed the unused TimeTest module. The old derivative corollary retains
  its argument list. The dense-test primitive and its sign variant drop
  the separability premise as requested. Replacements are in STATEMENTS.tsv.
- The full rebuild passed in 4,132 jobs. Lean line changes are
  Section 5 +0, Section 6 -143,
  Section 7 +0, paper total -143,
  and shared MacroMicro -110.

## 2026-12-05 23:01 Vancouver time · Phase 8 verification

- Re-read §R and the README review notes. The 22:10 instruction still
  governs the close-out and the AA handoff.
- Lean checked the generalized collision and transport identification of
  the ordinary weighted solution. The cutoff proof is shared by the
  unweighted spatial embedding and the weighted energy space. The full
  rebuild of the final sources and the theorem axiom audit are in progress.

## 2026-12-05 23:50 Vancouver time · Phase 8 checkpoint

- Re-read §R and the README review notes. The 22:10 instruction governs
  this checkpoint and the handoff to AA 2011.
- Main.lean exposes Theorems 1.1–1.5 and proves the physical weak equation
  in the ordinary polynomial weight for the moderate soft range of
  Theorems 1.3 and 5.2. The tested forms also recover the existing modified
  weight as a specialization. The very-soft physical identification stays
  deferred as requested.
- The full isolated build passed in 4,133 jobs. The five main entry points
  depend only on propext, Classical.choice and Quot.sound. The standard
  Mathlib linters passed on all 17 edited Lean files.
- Batteries reported 94 package findings. The finding in a touched file
  is the now-unused HasTemperateGrowth argument of the spatial derivative
  primitive. Keeping this argument preserves the pre-retrofit signature.
- The ordinary energy convergence uses the Toolkit weighted approximate
  identity. The slice estimate reuses the unweighted specialization of
  the common phase cutoff, and the Leibniz step already uses the Toolkit
  pointwise smooth-multiplier rule for weak directional derivatives.
  The velocity and collision slice estimates use the Toolkit scalar
  embedding with Fubini. A direct real Hilbert-valued weak Sobolev
  embedding would further shorten the adapters if promoted separately.
- Net Lean lines since the retrofit are Spaces -60, Section 5 +2,
  Section 6 +0, Section 7 +91 and Main +98, for +131 overall. The paper
  directory has 58,053 Lean lines and no separate appendix material.
  Shared MacroMicro has 2,062 lines. The edited private helpers have
  docstrings. The directory has 2,867 documentation lines, about 4.9%,
  below the 20% roadmap target.

## 2026-12-06 11:03 PST · §R re-read and continuation retrofit

- The AA roadmap's ordered follow-up authorizes the continuation and hypocoercivity retrofits.
  Its first item, the AA documentation pass, built successfully.
- The JFA continuation now uses `IsSegmentFamily.exists_forall_of_uniformStep`. The segment
  instance preserves the trace and energy bound under a.e. congruence and joins successive
  autonomous intervals. The framework's interval split is used for trace and energy gluing.
- The scalar weighted dissipation hierarchy is a constant-array instance of both Toolkit
  triangular estimates. The public paper statements are preserved.
- The affected continuation and hierarchy modules total 1,153 lines, down from 1,200
  (−47 lines). The trace, endpoint and translation lemmas remain the evolution-specific data
  for this instance. The targeted build passed. The full build and theorem axiom check run
  in `.lake/jfa-retrofit/jfa-continuation-full.log` and `.lake/jfa-retrofit/jfa-continuation-axioms.log`.

### Files

- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Continuation/EvolutionSegments.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Continuation/GlobalContinuation.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Continuation/TraceGluing.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section7/Energy/Balance/DissipationHierarchy.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/STATEMENTS.tsv`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/LOG.md`
- `.lake/jfa-retrofit/JFAContinuationAxioms.lean`

### Guo interaction compensator plan

- Work per Fourier frequency in the real Hilbert space of the two velocity `L²` components
  of a complex mode. For frequency `ξ`, the transport is multiplication by `v · ξ` followed
  by the rotation representing multiplication by `i`, on its square-integrable domain.
  The macroscopic space carries the five Maxwellian modes in each component.
- Represent the normalized mode of `spatialMacroInteractionBilin` by the bounded operator
  `C` given by its Gaussian moments. Take `A = PC(1 − P)` and `K = PCP`. The second input
  of the bilinear form reads only the macroscopic coefficients.
- Fields 1 and 2 follow from the range of `P` and integrability of polynomial Gaussian modes
  under transport. Field 3 follows from the bounded moment pairings. Field 4 uses the
  Gaussian test bounds on the transported compensator and the weighted microscopic norm.
  Fields 5 and 6 follow from `K = PCP`. Field 7 uses the thirteen transport coefficients
  and the momentum stress identity. The macro density component of transport applied to a
  macro input vanishes in the polynomial convention, so the density row has no extra
  macro derivative term. The coercivity constant scales as `|ξ|² / (1 + |ξ|²)`.
- Apply the abstract dissipation theorem to the homogeneous linear mode. The collision
  inputs are the microscopic coercivity and Gaussian collision moment estimates from JFA.
  Keep the nonlinear source terms of `exists_integrated_spatialMacroscopicEstimate`, whose
  estimates still use the nonlinear moment equations. The instance is a promotion candidate
  after its JFA proof is verified.

## 2026-12-06 11:26 PST · §R re-read

- The ordered AA follow-up still ends with the Guo instance. The complete continuation build
  passed in 4,134 jobs. Both JFA global theorems use only the three standard axioms.
- Lean checked mode transport, its skew pairing, the mode projection, the interaction rows and
  the density cancellation. The macroscopic coercivity and weighted transport estimates are
  being assembled from those identities. The Toolkit remains read-only.

## 2026-12-06 11:45 PST · Guo retrofit checkpoint and §R re-read

The AA roadmap's third follow-up is complete. In the real and imaginary velocity components of
one frequency, the Gaussian interaction rows are written as the sum of the microscopic-input
and macroscopic-input operators. The transport and the normalization are explicit.
The microscopic operator takes values in the macroscopic transport domain. Its transport
pairing is bounded by the soft-potential weighted microscopic seminorm and the ordinary
macroscopic norm. The Dirichlet-form action supplies the collision cancellation, the microscopic
coercivity and the collision part of the off-diagonal bound. The density cancellation in the
polynomial convention and the stress identity give the macroscopic coercivity.

`guoMode_isHypocoerciveCompensator` verifies all seven fields.
`exists_guoMode_modifiedEntropy_dissipation` applies the abstract estimate to the linearized
Boltzmann mode at every nonzero frequency. The modified energy is equivalent to the velocity
Hilbert norm squared. Its dissipation controls the weighted microscopic part and the
macroscopic projection. This is a mode estimate for the homogeneous linearized equation on the
form realization of the collision operator. The nonlinear spatial estimate continues to use
the separate source estimates in the JFA moment equations.

The Guo retrofit adds 1,569 Lean lines across 13 modules. These are candidates for promotion
to a shared Boltzmann folder. The continuation retrofit reduced its affected source by 47
lines. The complete AA and JFA isolated build passed in 4,250 jobs. The axiom checks for the
compensator, the mode dissipation theorem, both JFA global existence theorems and the AA global
existence theorem report only `propext`, `Classical.choice` and `Quot.sound`. All new source
body lines fit the 100-character limit and the proofs use default heartbeats.

### Files

- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/GuoMacroDensity.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/GuoMacroRows.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/GuoModeCoercivity.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/GuoModeCollisionBounds.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/GuoModeCoupling.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/GuoModeDissipation.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/GuoModeInstance.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/GuoModeInteraction.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/GuoModeTransportBound.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/ModeCollisionAction.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/ModeMacroscopic.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/ModeMicroscopicWeight.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/ModeTransport.lean`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/README.md`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/STATEMENTS.tsv`
- `PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/LOG.md`
- `.lake/jfa-retrofit/JFAGuoAxioms.lean`
- `.lake/jfa-retrofit/jfa-guo-full.log`
- `.lake/jfa-retrofit/jfa-guo-axioms.log`

The checkpoint ends here, as directed by the AA roadmap.
