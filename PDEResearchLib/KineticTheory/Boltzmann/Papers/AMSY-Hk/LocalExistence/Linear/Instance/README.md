# Forward framework instance for AMSY Theorem 1.2

The trial space is the real viscous space in (7.10) with one extra spatial
derivative on the second-order components. The graph norm controls the
transport form on the trial space and the phase energy pivot. Finite Fourier
fields with Schwartz velocity coefficients are dense in this norm.

The forward transport diagonal is zero. The collision diagonal combines
the existing frozen collision estimate with the restored Maxwellian
estimate. `exists_forwardPolynomialCollision` proves identification with the
physical weak moments using finite Fourier–Schwartz tests and density.
Velocity cutoff absorption gives a single forward Gårding bound
with a coefficient proportional to the background dissipation. Exponential
conjugation adds a bounded multiple of the energy pivot to the form.

The framework existence theorem gives the two weighted bounds of (E1).
Its lower-weight uniqueness theorem transfers them to any solution of the
same conjugated weak equation once the lower-weight tests are represented.
The closure uses the Gaussian bound of (E2). In the second mixed-source term,
the exponential factor belongs on the Gaussian supremum. The full solution
then contributes through its unweighted dissipation integral, which is
small in the local solution class. The resulting supremum term can be
absorbed together with the Gaussian dissipation term.

The theorem `frameworkSplittingProfiles_of_hypotheses` constructs the
finite-horizon profiles from `FrameworkMixedSource`, `FrameworkForwardRecord`,
and `FrameworkProfileIdentification`. The three hypotheses share the velocity
cutoff and its strength across all horizons. `globalStabilityDecay` in
`Existence/GlobalFramework.lean` states Theorem 1.2 conditional on those
hypotheses. Its axiom report lists `propext`, `Classical.choice`, and
`Quot.sound`.

## Verified instances and remaining work

- `exists_frameworkForwardRecord_constants` constructs the forward record
  with its physical forms, pivot datum, and horizon-independent budgets.
- `exists_forward_mixedCoreBound` proves the sharp mixed estimate on the
  full trial core. `exists_forwardMixedForce_of_trial_bound` extends it to the
  dissipation dual. `exists_timed_physical_mixed_force` identifies the resulting
  square-integrable force on trajectories supplied with their real lifts.
  `exists_local_physical_mixed_force` supplies the background lift from the
  local solution and provides the force in the forward record.
  `GaussianProfile` supplies the real Gaussian lift and its Volterra
  bounds. `forward_profile_mixed_budget` gives the scalar absorption
  estimate. Assemble these for the same local solution and cutoff to
  discharge `FrameworkMixedSource`.
- `exists_amsy_lower_triple_of_local` builds the lower triple at a fixed weight.
  `exists_forward_test_lift_agreements` proves the pivot, transport and
  shifted Gårding identities on one common lift.
  `forwardGarding_eq_on_lift_of_physical_fields` transfers the Gårding
  identity to the time-dependent forward and lower fields.
  `forwardWeightedEquation_of_physical_record` identifies the conjugated
  weak equation. `frameworkProfileIdentification_of_lower_tests` reduces
  the remaining identification to supplying the framework test representation
  for the actual lower triple.

These proofs use the continuous collision forms on the weighted norms.
Finite Fourier sums enter through density and the test identities.
