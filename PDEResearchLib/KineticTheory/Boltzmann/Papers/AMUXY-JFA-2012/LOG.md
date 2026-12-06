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
