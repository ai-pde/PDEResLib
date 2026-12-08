# AMUXY ARMA 2011

*Qualitative properties of solutions to the Boltzmann equation with non-cutoff*, ARMA 202
(2011), 599–661. The local reference is [the paper](../../../../../../references/Boltzmann/AMUXY-2011-ARMA.pdf).
[ROADMAP.md](ROADMAP.md) gives the phase order. [LOG.md](LOG.md) and
[STATEMENTS.tsv](STATEMENTS.tsv) record the work and Lean declarations.

## Approved Part A statements

Work on `(t,x,v) ∈ [0,∞) × ℝ³ × ℝ³`. Write `F = μ + √μ g` and
`F₀ = μ + √μ g₀`. Use the shared `IsPowerLawNonCutoff K s γ` for (1.2).
It bundles `0 < s < 1`, `γ > −3`, forward angular support, finite angular mass
away from grazing, and a finite positive grazing limit. This is the interpretation
of the kernel already used for JFA and AA. The Sobolev derivative counts `k,N`
are natural numbers, as approved.

Write `H^k_ℓ` for the fixed-weight space with squared norm
`Σ_{|α|+|β|≤k} ‖⟨v⟩^ℓ ∂ₓ^α ∂ᵥ^β g‖²₂`. Write `H̃^k_ℓ` for the modified space
with squared norm `Σ_{|α|+|β|≤k} ‖⟨v⟩^{|s+γ/2|(ℓ−|β|)} ∂ₓ^α ∂ᵥ^β g‖²₂`.
Use the AA fixed space and the JFA modified space. In the following statements a global
physical weak solution obeys (1.1) on each finite positive interval with the same initial
value. Uniqueness of measurable representatives is equality almost everywhere. When the
solution has a distributionally continuous representative, its distributional value at
each time is fixed by that representative.

### Theorem 1.2 (p. 601)

Assume `max(−3, −3/2−2s) < γ < 2−2s` and `0 < T < ∞`. Let
`F₀ ∈ Ẽ⁰₀` be nonnegative. If `F₁ ∈ Ẽ^{2s}([0,T])` is a nonnegative weak
solution and `F₂ ∈ Ẽ^{2s}([0,T])` is a weak solution with the same initial value,
then `F₁(t) = F₂(t)` as distributions for every `t ∈ [0,T]`. Nonnegativity of the
initial datum is almost everywhere in phase. Nonnegativity of `F₁` is almost
everywhere in spacetime. The statement requires no coercivity hypothesis.

### Theorem 1.3 (p. 602)

Assume `max(−3, −3/2−2s) < γ` and `k ≥ 6`. Use `X_k(ℓ) = H^k_ℓ` when
`γ+2s > 0` and `X_k(ℓ) = H̃^k_ℓ` when `γ+2s ≤ 0`.
There exist `ε₀ > 0` and `ℓ₀` such that every datum `g₀ ∈ X_k(ℓ₀)` with
`‖g₀‖_{X_k(ℓ₀)} ≤ ε₀` has a global physical weak solution `F = μ + √μ g`
with `g ∈ L∞((0,∞); X_k(ℓ₀))`. Any other global physical weak solution with the
same datum in this weighted Sobolev class coincides with it almost everywhere.
If `F₀ ≥ 0` almost everywhere then `F ≥ 0` almost everywhere.

The hard existence input is AA `globalExistence_hard`. The soft existence input
is JFA `globalExistence_classical` (Theorem 1.5), whose weight parameter can be
chosen at least `k` when choosing `ℓ₀`. The conclusion's uniqueness applies to the
whole displayed solution class, with the paper's smallness estimate used in the proof.

### Theorem 1.4 (p. 603)

In both branches let `F = μ + √μ g` be a global physical weak solution with
datum `F₀`. The conclusions at all positive times use the representative determined
by the weak equation. Let `P` be the velocity `L²` projection onto the span of
`√μ`, `vᵢ√μ` for `i = 1,2,3`, and `|v|²√μ`. All derivatives in the hard decay
sums are spatial weak derivatives.

1. If `γ+2s > 0`, `N ≥ 6` and `ℓ > 3/2+2s+γ`, there exist `ε₀ > 0` and a finite
   `C > 0`, depending only on `K, s, γ, N, ℓ`, such that for every datum `g₀` and
   solution `g` with `‖g₀‖²_{L¹ₓL²ᵥ} + ‖g₀‖²_{H^N_ℓ} ≤ ε₀` and
   `g ∈ L∞((0,∞); H^N_ℓ)`, the following bounds hold for every `t > 0`.

   `‖g(t)‖²₂ = ‖Pg(t)‖²₂ + ‖(I−P)g(t)‖²₂ ≤ C(1+t)^{−3/2}` and
   `Σ_{1≤|α|≤N} ‖∂ₓ^α Pg(t)‖²₂ + Σ_{|α|≤N} ‖∂ₓ^α(I−P)g(t)‖²₂
   ≤ C(1+t)^{−5/2}`.
2. If `max(−3,−3/2−2s) < γ ≤ −2s`, `N ≥ 6` and `ℓ ≥ N+1`, there exist `ε₀ > 0`
   and a finite `C > 0`, depending only on `K, s, γ, N, ℓ`, such that for every datum
   `g₀` and solution `g` with `‖g₀‖²_{H̃^N_ℓ} ≤ ε₀` and `g ∈ L∞((0,∞); H̃^N_ℓ)`,
   `ess supₓ ‖g(t,x,·)‖²_{H^{N−3}_v} ≤ C(1+t)^{−1}` for every `t > 0`. With the spatially
   continuous Sobolev representative this is the paper's pointwise spatial supremum.

The user approved these statements on 2026-12-06. The references for uniqueness in
the smaller classes are Theorems 4.1, 4.3 and 4.4 (pp. 633–634).
The smoothing theorem (Part B) is outside the Part A checkpoint.

## Function classes and weak testing

- [Kernel.lean](Kernel.lean) defines the lower and upper bounds on `γ` and imports
  the existing hard/soft split. The boundary `γ+2s = 0` belongs to the soft branch.
- [FunctionClasses.lean](FunctionClasses.lean) uses real measurable velocity slices.
  At the orders used in Part A, a slice has a real `L²` representative. It is
  complexified internally to reuse `TemperedDistribution.MemSobolev` and the Toolkit
  Bessel-potential norm. `Etilde0` and `Etilde` use uniform essential bounds in space
  and in spacetime, respectively. `Btilde` uses the uniform `L²_v` bound and an
  `L²_t` majorant of the essential spatial supremum of the `H^m_v` norm, with one
  Gaussian rate for both bounds. The time-dependent spaces include distributional
  continuity on the closed interval through pairing with smooth compact phase tests.
- [WeakSolution.lean](WeakSolution.lean) tests (1.1) against compact `C¹` functions
  that vanish near the terminal time. Its collision term is the limit of the
  integrated angular-cutoff pairings. Taking that limit and extending it to
  `Ẽ^s` and `B̃^s` will use the continuous pairing on the Proposition 2.9 norms.
  The test-level JFA lemma uses the test `√μ φ` and the integrated JFA identity.
  The lift commutes with the free differential, including the spatial transport term.
- [SpatialWeight.lean](SpatialWeight.lean) proves (4.11) as a Fréchet derivative
  operator-norm estimate. Evaluating on unit coordinate directions yields all
  mixed derivatives of the same order. The collision increments (4.12)–(4.13)
  enter with the commutator in Phase 3.

## Section 2.1–2.3 library audit

Paths beginning with `NonCutoff/` below are relative to the shared Boltzmann folder.

| Paper result | Status | Reuse and remaining proof |
| --- | --- | --- |
| Prop. 2.1 and Lemmas 2.3–2.4 | Schwartz-core upper bound | The tested Bobylev and localization infrastructure is in `NonCutoff/TrilinearEstimates/DyadicMethod/`. He covers `γ+2s>−1`, with a weighted first input and nonnegative orders there. `Collision/LocalUpper.lean` proves the localized upper bound with an unweighted `L²` first input. |
| Prop. 2.5 and Lemmas 2.6–2.7 | Lemma 2.6 checked | Reuse the collision geometry, weighted Taylor remainders and near-velocity difference estimate in `NonCutoff/TrilinearEstimates/Commutators/`. `Collision/RelativePower.lean` proves both local relative-power estimates. Proposition 2.5 and Lemma 2.7 still need assembly. |
| Prop. 2.8 | Fails also for some positive weights | The raw cutoff identity and angular limit check. The two counterexamples below constrain any proposed corrected bound. |
| Prop. 2.9, corrected estimate | Schwartz core except `γ+2s=ℓ=0` | `Collision/UpperExtension.lean` proves the corrected estimate throughout the printed interval of `m`. The full soft branch `γ+2s<0` also has a continuous extension. The endpoint has a separate estimate with a positive first-input moment. |
| Prop. 2.10 and (2.11) | Schwartz core and shared form bounds | JFA `Velocity/ParticleCoercivity.lean` gives the particle comparison via `exists_particle_energy_comparisons`. The shared triple norm and microscopic form-domain estimates live under `NonCutoff/NonIsotropicNorm/` and `NonCutoff/Linearized/TripleNormCoercivity/`. For the hard linear spectrum use the shared microscopic weighted `L²` bound on its form domain and `⟨v⟩^{γ/2+s} ≥ 1`. |
| Lemmas 2.11–2.12 and Prop. 2.13 | Partial | `Linearized/TripleNormCoercivity/PowerCancellation.lean` supplies the cancellation kernel. `TrilinearEstimates/Forms/GaussianTestBound.lean` and the Gaussian-localized bounds give the ingredients for the difference term. `Collision/GaussianCancellation.lean` proves the three estimates for the cutoff cancellation-kernel convolution in (2.12). The cutoff collision-measure identity is available on the Schwartz core. The signed diagonal splitting, the large relative-speed part of Lemma 2.12, and the full `γ=0` case check. The local difference-energy bound for `γ≠0` and passage to the paper’s solution classes remain. The proposition needs one smallness norm `‖g‖₂` against the full non-isotropic energy of the test. |
| Cor. 2.15 | Missing as stated | Use the unperturbed particle comparison together with the full `L²`-input perturbative estimate of Prop. 2.13, then absorb by the smallness threshold. The existing AA and JFA coercivity estimates for iteration backgrounds have different input norms. |

## Open paper issue in Proposition 2.8 (deferred to Part B)

Proposition 2.8 (p. 613) claims (2.9) for all real `ℓ`. For
`s=1/4`, `γ=0`, `ℓ=−4` and `0<ε<1/4`, the right-hand side uses
`L²_{−5/2+ε}` on `f`, `L²_{−4}` on `g`, and unweighted `L²`
on `h`.

Choose a forward angular kernel positive on an interval strictly inside
`(0,π/2)`, as well as with the required grazing behavior. Take nonnegative
compact smooth bumps `f,g` near the incoming velocities `u=0,v=e₁`.
Take a nonnegative bump `h` near an outgoing velocity
`v'=(e₁+σ)/2` at an angle in that positive interval. The supports can
be chosen so that `v'_1-v_1` is bounded above by a negative
constant whenever `f(u)g(v)h(v')` is nonzero. In particular, the gain
pairing is positive and samples angles away from grazing. The loss terms
of the commutator cancel.

Translate all three inputs by `R e₁`. In the weak gain pairing the
weight increment becomes
`⟨Re₁+v'⟩^ℓ-⟨Re₁+v⟩^ℓ`. Uniformly on the fixed compact supports it
equals `ℓ R^{ℓ−1}(v'_1-v_1)+O(R^{ℓ−2})`. The leading coefficient
has one sign and a nonzero integral against the gain kernel, so the
commutator is of order `R^{−5}`. The three printed norms yield only
`O(R^{−13/2+ε})`, contradicting the uniform estimate.

The earlier restriction to `ℓ ≥ 0` still fails, as shown below. With
`p = (2s−1)₊ + γ₊` and `a = (2s−1+ε)₊`, the proposed restricted estimate was

`|(W_ℓ Q(f,g) − Q(f,W_ℓ g), h)| ≲ ‖f‖_{L²_{ℓ+3/2+p+ε}} ‖g‖_{H^a_{ℓ+p}} ‖h‖₂`.

The two explicit uses of (2.9) in §3 use nonnegative regularization
weights and belong to Part B.

### The restriction still leaves a positive-weight counterexample

Take `s=1/4`, `γ=0`, `ℓ=1/4`, and `ε=1/8`. Use a forward
angular kernel with `b(cos θ)=θ^{−2−2s}` on the open forward hemisphere.
Let `g,h` be fixed nonnegative smooth bumps near zero and `e₁),
respectively. Choose them positive in smaller neighborhoods.
Take a nonnegative smooth bump `f` supported near `e₂` and define
`f_R(u)=R^{−3}f(u/R)`, so its mass is fixed.

Write `r=|v-u|` and `k=(v-u)/r`. For `v` in the smaller neighborhood
of zero and `u` in the support of `f_R`, one has `r ≍ R` and
`k` close to `−e₂`. Set `σ₀=(k+2e₁/r)/|k+2e₁/r|`. Then
`(r/2)(σ₀−k)=e₁−(k·e₁)k+O(r⁻¹)`. For the supports sufficiently small
and for `σ` on a spherical cap of radius `c/R` around `σ₀`, the
outgoing velocity `v'=v+(r/2)(σ−k)` stays where `h` is bounded below.
The scattering angle there is comparable to `1/R`. The cap has area
comparable to `R⁻²`, so its angular mass is bounded below by
`cR^{2s}`.

The gain contribution has one sign because `⟨v'⟩^ℓ-⟨v⟩^ℓ` is
strictly positive on the relevant supports. The kinetic factor is one.
Consequently the left side of (2.9) is bounded below by `cR^{1/2}`.
The displayed first-input norm is `‖f_R‖_{L²_{15/8}}=O(R^{3/8})`.
The other two norms are fixed, giving a contradiction.

The same scaling requires the first-input L² exponent to be at least
`3/2+γ+2s` whenever the estimate is asserted with positive `ℓ`.
A revised weight or a narrower range needs review. This lower-bound
test alone does not establish a sufficient corrected weight. The 16:22
reviewer decision defers Proposition 2.8 and (2.9) to Part B.

## Approved paper correction to Proposition 2.9

In Proposition 2.9 (pp. 613–614), the printed weight on `g` is
`(ℓ + γ + 2s)₊`. The proof uses weight `ℓ` on `g` in both local terms
and the printed weight in the far term. These weights cannot be combined
as printed when `γ + 2s < 0` and `ℓ > 0`.

For a counterexample, take `s = m = 1/4`, `γ = −1`, `ℓ = 1/4` and
`0 < ε < 1`. The claimed norms of the last two inputs are then
`H^{1/2}` and `L²_{−1/4}`. Choose fixed smooth compactly supported
`f, g, h` with nonzero pairing for a positive forward power-law kernel.
For example, choose nonnegative bumps with `f` near zero, `g` near a
nonzero velocity and `h` near a forward post-collisional velocity at
an angle strictly between zero and π/2. Choose the supports so that
`h` vanishes on the support of `g`. The weak pairing then has a
positive gain and zero loss.

Let `δ = R^{−1/6}` and replace each input `a` by
`a_R(v) = δ^{−3/2} a((v − R e₁)/δ)`. The collision measure and
post-collisional map give a pairing of size `δ^{γ + 3/2} = R^{−1/12}`.
On these supports `⟨v⟩ ≍ R`. The first-input factor stays bounded
because `‖f_R‖₂ = ‖f‖₂` and `‖f_R‖_{L¹_{1/4}} = O(R^{1/4}δ^{3/2}) = O(1)`.
The other two norms are `O(δ^{−1/2})` and `O(R^{−1/4})`, so the
claimed right side is `O(R^{−1/6})`.

The user approved the corrected statement on 2026-12-06. For
`max(−3, −3/2−2s) < γ` and `m ∈ [s−1,s]`, the bound is

`|(Q(f,g),h)| ≲ (‖f‖_{L¹_{ℓ₊+(γ+2s)₊}} + ‖f‖₂)
‖g‖_{H^{max(s+m,(2s−1+ε)₊)}_{max(ℓ,(ℓ+γ+2s)₊)}} ‖h‖_{H^{s−m}_{−ℓ}}`.

Only the velocity weight of `g` changes. The corrected weight covers
the local and far bounds in the paper's proof.

### The unweighted zero-exponent endpoint

`exists_enorm_correctedProp29_le` verifies the statement on Schwartz inputs
when `γ+2s ≠ 0` or `ℓ ≠ 0`. At `γ+2s = ℓ = 0`, the high-input dyadic
assembly sums unit kinetic weights up to index `j`, giving `j+1`. It bounds
this factor by an arbitrarily small positive power weight on the first
input. Translating a fixed nonzero compact bump preserves its `L¹` and
`L²` norms while its positively weighted `L¹` norm grows without bound.
Thus the printed norms cannot supply the uniform moment bound used by this
proof. This is an obstruction to the available summation argument.

The endpoint estimates in Lean use either the positive moment or a
Maxwellian-weighted first input with an unweighted `L²` coefficient.
The exact endpoint for unrestricted inputs remains open.

## Shared phase tests

The shared `Boltzmann/WeakSolutions/` modules provide `PhaseTest`, tensor tests,
`HasPhaseWeakEquation`, scalar moment identities and time primitives.
[SharedWeakEquation.lean](SharedWeakEquation.lean) connects the ARMA physical equation,
the JFA and AA perturbation equation, and the Gaussian equation (4.3) to those tests.
For (4.3), the shared source is the cutoff-limit pairing minus the tested damping term.
The generic Gaussian adapter takes local integrability as a premise.
`IsWeakSolutionF.hasGaussianPhaseWeakEquation_of_Etilde` and
`IsWeakSolutionF.hasGaussianPhaseWeakEquation_of_Btilde` discharge that premise for compact
tests using the uniform velocity L² slice bound. Passing to the noncompact tests needed for
the energy argument still requires the collision estimates on the solution classes.

## Phase 3 status (2026-12-06)

The cutoff comparison (4.5), dissipation minimum (4.8), mixed bound
(4.9), diagonal bound (4.10), weight geometry, and Lemma 4.9 are checked
on the real Schwartz core. The mixed bound extends by density as a
continuous trilinear form. The measurable slice results provide weighted
Sobolev representatives, finite collision difference energy and its
continuity, and a bounded angular limit against compact smooth tests.

The trilinear extension agrees with the physical angular-cutoff limit
against compact smooth tests along strong Schwartz approximations.
The sharp diagonal and commutator estimates now transfer along strong
approximations. The diagonal proof allows signed approximations to a
nonnegative background and sends the negative-part energy to zero.

The Gaussian slice approximation uses one Schwartz sequence for the
slice and its weighted version. Lean checks strong weighted L² and
collision-form convergence. The sharp fixed-slice diagonal bound
now applies to measurable Gaussian slices with background order `2s`
and test order `s`. Its pairing agrees with the physical angular cutoff
limit on compact smooth tests.

## Pre-Phase-4 checkpoint (2026-12-06)

| Work | Actual Lean lines | Budget |
|---|---:|---:|
| Phase 2, `Collision/` | 3,332 | 2,000–4,000 |
| Phase 3, `Modified/` | 6,545 | 2,000–3,500 initially, 6,550 final ceiling |
| Shared weak formulation | 442 shared and 205 adapter lines | 1,500–3,000 |

The shared modules in `Boltzmann/WeakSolutions/` provide `PhaseTest`,
tensor moment tests, `HasPhaseWeakEquation`, `moment_identity`, and
`HasPhaseWeakEquation.ae_eq_moment_primitive`. The primitive applies to
tests supported strictly before the terminal time once the flux and
collision source have an integrable spatial L² representative.
`SharedWeakEquation.lean` supplies the perturbative adapter for JFA and
AA and the Gaussian compact-test adapters for ARMA's `Ẽ` and `B̃`.
JFA can repoint `Section6/Moments/Time/` and AA can repoint the compact
test and moment plumbing in `Section3/PhysicalTests/`, `Section4/Tests/`
and `Section4/Moments/SeparatedPrimitives.lean`.

The final Phase 3 ceiling defers the weighted commutator application on
Gaussian slices (95–130 lines) and the almost-everywhere class estimates,
including the lower-order coercive diagonal branch for `B̃^s`
(55–85 lines).

For Phase 4, use the paper's route in Proposition 4.10, pp. 641–642.
The symbol `S(τ)` defines a spatial Fourier cutoff `S_N(Dₓ)` on the
weighted difference. Justify the time pairing for the regularized weak
equation, cancel the free transport and pass to the limit with the tested
collision form. This uses the available velocity bounds without
requiring a separate transport-domain theorem for the abstract energy
identity. Estimate 700–1,200 lines for that justification and
2,200–3,800 for Phase 4 overall, excluding the deferred Phase 3 work.

At the pre-Phase-4 checkpoint, the full build passed 3,640 jobs and the
29-declaration axiom audit found only standard Lean axioms.
See the [checkpoint log](LOG.md).

## Open proof items

No axioms or named open hypotheses were introduced. Before using the physical equation on the
classes above, prove finiteness and continuity of the collision pairing on their norms and the
cutoff agreement with the perturbative forms. The test-level implication is available, with
the transport/initial equality and collision identification as explicit premises. The full
C¹ result and equivalence with the perturbative formulation depend on those identifications.
The positivity, uniqueness and nonlinear decay theorems are subsequent phases.

### Phase 4 progress

The 23:14 reviewer note approved the compact spatial mollifier from AA's
energy proof for the weighted difference equation. Lean has checked the compact
collision limit, the weighted weak equation, the spacetime collision graph
representation, and the energy identity conditional on a graph-dual source.
The combined build passed 4,095 jobs. The axiom audit of 50 Phase 4 public
theorems found only standard Lean axioms.

Lean checks the nonnegative Gaussian comparison with an order-`2s`
solution when the reference has order `m ≥ s` and `γ + m > −3/2`.
The comparison includes two order-`2s` solutions and gives equality
at every time. The full isolated build before the lower-order
extension passed 4,111 jobs.

The order-`2s` comparison gives Theorem 1.2. Lean also checks
the strong-coercivity branch of Theorem 4.1, the hard and soft
perturbative ranges of Theorem 4.3, Theorem 4.4, and the
comparisons in Proposition 4.10(1), Proposition 4.10(3),
and Proposition 4.11.

Lean also checks Proposition 4.10(2) and the nonnegative
Sobolev-coercivity branch of Theorem 4.1. The Phase 4 close-out
used 9,246 new Lean lines under the approved 9,250-line cap.
The lower-order restriction approved for the first branch of
Theorem 4.1 remains recorded in [LOG.md](LOG.md).

### Phase 5 progress

Lean checks the non-negativity steps in Propositions 5.1 and 5.2
for the perturbative initial data of Section 5. The shared
renormalization inequality tests the negative part in the collision
graph of the frozen weak equation. The cutoff collision sign passes
to the weighted Sobolev extension through compact, disjoint
approximations of the two sign parts. The hard step accepts the
printed non-isotropic smallness condition.

The phase adds 2,979 Lean lines. All Phase 5 proofs build at the
default heartbeat limit. The combined ARMA build passed
4,171 jobs for 115 ARMA modules. The audit of 57 Phase 5 theorems
reports only `propext`, `Classical.choice`, and `Quot.sound`.
The application to the global existence constructions remains part
of Theorem 1.3. [Phase 5 build and Phase 6 dependencies](LOG.md)

### Phase 6 progress

Lean checks the velocity slice bounds used for perturbative
coercivity, the bounded Lipschitz representative at velocity
Sobolev order three, and the Gaussian second angular moment
needed for testing the physical cutoff collision form.

The soft class in ARMA p. 602 uses
`⟨v⟩^{|s+γ/2|(ℓ−|β|)}`. JFA Theorem 1.5 uses
`⟨v⟩^{|2s+γ|(ℓ−|β|)}`. For `γ+2s<0`, changing the free
weight parameter cannot give both the required initial-data
inclusion and the required solution-class inclusion. The
endpoint `γ+2s=0` has weight one in both papers.

Theorem 1.3 is pending. Phase 6 is at 636 Lean lines and the
remaining proof projects past the 2,000-line cap. See the
[weight gap and projection](LOG.md).
