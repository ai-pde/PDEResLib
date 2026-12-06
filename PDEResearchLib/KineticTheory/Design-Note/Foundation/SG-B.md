# SG-B | Spectral gaps for the linearized Boltzmann operator

The target is the velocity-space spectral gap on the microscopic subspace.
The active SG-B scope is B2 and B3 for non-cutoff Boltzmann. The programme
retains B0, B1, and B4 as literature targets outside this batch.

The pilot uses the standard Maxwellian in unweighted velocity L² and the
existing macroscopic projection. The Dirichlet form is a lower integral
against the collision measure. The first checkpoint proves that removing
the macroscopic projection leaves the form unchanged, using detailed
balance and the conservation of momentum and energy.

B2 is the zero-loss weighted coercivity estimate from Mouhot–Strain,
Proposition 4.1. Its weighted L² lower bound implies the velocity gap
in the hard-potential range of [11]. The proof needs the non-cutoff
operator–form identity and the converse characterization of the null
space. B3 combines AMUXY Theorem 1.1 with its Proposition 2.2. In the
proof of AMUXY's lower bound, B2 supplies the weaker weighted L² bound
that absorbs the lower-order defect. Reuse the existing AMUXY
non-isotropic energy and norm estimates. The four-step implementation
is recorded in [the B3 note](Foundation/B3.md).

The application to [11] also needs the Gaussian-space spectral analysis
with transport in §4.1 and verification of the polynomial-weight
enlargement hypotheses in §4.2. These include the estimates for the
split operator and relative compactness. The abstract enlargement and
relative compactness tools are recorded in Foundation/G4-ENLARGEMENT.md.

The pilot passed the DirichletForm target build (3,070 jobs). Both public
theorems use only Lean's standard axioms. The declarations are logged in
`Foundation/statements/SG-B.tsv`. The pairing identity with the linearized
operator, converse null-space result, and positive gap estimates remain open.

## B2 | Bounded-displacement model

The local lower bound on the collision kernel dominates the model of
Mouhot–Strain §4 with relative-speed exponent q = γ + α + d − 1,
angular order α = 2s, and displacement at most one. This comparison
uses the joint lower bound near grazing angles. The model preserves
pre/post exchange and has a symmetric incoming-pair formula and a
Carleman representation inherited from the library.

The model's loss frequency satisfies ν̂(v) ≥ C⟨v⟩^{γ+α}. The proof uses
a subcap of aperture proportional to (1 + |v − v⋆|)⁻¹ and the
Gaussian convolution lower bound previously formalized for AMUXY.
The weighted compactness of the gain and cross-loss terms, the
converse null-space characterization, and the final coercivity
inequality are still open.

Both B2 modules passed the target build (3,182 jobs). The 15 public
declarations passed the standard-axiom audit.

## B2 | Model decomposition, compact cross-loss, and the null space

The model form now splits into the loss frequency, the cross-loss term, and
two gain terms. After conjugation by the velocity weight, the loss term is
bounded above and below by positive multiples of the unweighted L² norm
squared. The cross-loss kernel is square-integrable, including at the
relative-velocity diagonal. The general compact-error lemma gives the final
Hilbert-space implication once the kernel and compact-error bounds have been
verified.

For measurable weighted L² input, zero model dissipation implies the
almost-everywhere collision identity. Simultaneous velocity translations
preserve both the region and the underlying product measure. Fubini then
passes the identity to mollifications of the unweighted perturbation.
Local angular identities for each smooth mollification propagate by
connectedness of the scattering sphere. Centered pair sums give orthogonal
rectangular differences and force an affine gradient. The space of
polynomial collision invariants is finite-dimensional, so it is closed
for pointwise convergence on the full-measure set where the mollifications
converge. This identifies the weighted L² null space without assuming
differentiability or imposing additional moments.

### Gain estimate in the printed proof

Mouhot–Strain §4 proposes removing the strip where the angle between the
incoming velocity and the displacement is nearly perpendicular. The
large-velocity bound after weight conjugation permits a profile of the form
`|v| exp(-c |v|² cos² φ)` in this strip. Its angular mass need not tend to
zero uniformly in v as the strip narrows. Thus the displayed majorant
does not justify the claimed uniform Schur remainder. This concerns the
compactness argument and leaves the coercivity statement as the target.

The replacement argument uses the annular model
`R ≤ |v′ − v| ≤ 4R`. Lean proves comparison of the window measure with
the original kernel, its pre/post symmetry, and the two angular-mass
bounds. With an incoming partner in the unit ball, the incoming loss
frequency has a lower bound of order `R^(d−1) ⟨v⟩^(γ+2s)` at large
incoming velocities. Pre/post exchange puts the corresponding outgoing
square under an incoming frequency with partner radius at least `R−1`.
The latter frequency has the same power of `R` times
`exp(−(R−1)²/4)`, by the power–Gaussian convolution bound.

The tail estimate in `SmallDisplacementAnnularCoercivity.lean` first
applies the annular model to the high-velocity part of the perturbation. Take the velocity threshold above both the
annular-frequency threshold and `4R+1`. On collisions with incoming
partner in the unit ball, both partner evaluations of this high-velocity
part vanish. The remaining difference involves the incoming test and its
same-particle outgoing test. The Gaussian factor absorbs the outgoing
square after taking R large. To transfer this estimate to the full input,
subtract the low-velocity part and use the upper bound on the full annular
form to control that subtraction.

The bounded model in `BoundedCollisionModel.lean` restricts the total
energy and keeps relative speeds in [1,2] and scattering angles in a
compact subinterval of the available angular cap. Lean proves the
comparison with the physical collision measure, both collision
symmetries, the exact loss–gain split, and a uniform positive loss
frequency on the chosen velocity ball. The gain pushforwards have
bounded densities on a product of bounded velocity balls. The change of
variables holds the incoming first velocity and scattering direction
fixed and varies the partner velocity. The lower and upper angular
cutoffs keep the Jacobians for both outgoing velocities bounded away
from zero. The resulting Radon–Nikodym kernels are square-integrable.
This gives compact pairings for both gains and the cross-loss term,
including bounded nonnegative multipliers on the collision support.

### Coercivity on the weighted domain

`CompactError.lean` combines the annular exterior bound with the bounded
model's interior bound and transfers both energies to the original
collision measure. `CollisionDifferenceMap.lean` identifies the small
model's collision difference as a bounded linear map on conjugated
velocity L². A weak limit of a sequence with vanishing physical energy
therefore has zero small-model dissipation. The microscopic test functions
pair the resulting collision invariant against itself with Maxwellian
weight, which forces that limit to be zero. Compactness then supplies
the strictly positive coercivity constant.

`exists_weighted_coercivity_of_joint_kernel_lower_bound` states the
result on conjugated microscopic L². The projected formulation
`exists_weighted_coercivity_sub_macroProj` uses the original
macroscopic projection and controls the integral with weight
`⟨v⟩^(γ+α)`. The factor `1 + |v|` in Proposition 4.1 and the
bracket `⟨v⟩ = √(1 + |v|²)` are comparable by
`⟨v⟩ ≤ 1 + |v| ≤ 2 ⟨v⟩`, so this normalization changes only the
constant. The argument introduces no angular upper bound or additional
regularity of the kernel.

The projected theorem currently assumes weighted L² membership of the
microscopic part. In the range `γ + α ≤ 0`,
`exists_weighted_coercivity_sub_macroProj_of_nonpos` obtains that
membership from ordinary L², so the extra premise disappears. For
`γ + α > 0`, the remaining work for the full form-domain statement is
to deduce weighted L² membership from finite physical dissipation and
ordinary L². The annular proof suggests working first on the high-velocity
part with bounded weight truncations. The two test velocities differ
by at most `4R`, so their truncated weights stay comparable there.
The Gaussian estimate for the outgoing square can then absorb that
comparison uniformly in the weight truncation. Monotone convergence
would pass the resulting weighted bound to the full input.

The final target build completed successfully (3,249 jobs). All 92
new public declarations use only the standard Lean axioms. The batch
adds 153 statement-log entries.
