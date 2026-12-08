# Completing Theorem 1.1 of [11]

Instructions for the formalization of AMSY Theorem 1.1 (local existence, uniqueness and
non-negativity) in `Equations/Boltzmann/Papers/AMSY-Hk/`. Continue until `LocalWellPosedness` is proved
with no `sorry`, then stop and report. Paper: `references/Boltzmann/Well-posedness-Submit.pdf`,
§6 (Theorem 6.1, first part) and §7 (Lemma 7.1, Theorem 7.1).

## 1. Rules

- Do not read or write anything outside `/Users/weiran/pde_ai` (no `/tmp` or home-folder files).
- Work only in `Equations/Boltzmann/Papers/AMSY-Hk/`. Do not edit `Spectral/` (the spectral line) or
  anything outside the paper folder. Imports from the library and from `Spectral/` are allowed.
- No `sorry`, `axiom`, `native_decide` or `import Mathlib`. Lines at most 100 characters, files at
  most 1500 lines. Do not use git.
- Hypotheses may be weaker than the paper's, never stronger. Record every new or changed
  declaration in `LOCAL-STATEMENTS.tsv`, and every deviation from the paper in `README.md`.
- Build only the modules you change. Report `#print axioms` for the final theorem.
- Keep statements at the generality the proof needs. Avoid new `maxHeartbeats` raises: split
  long proofs into lemmas instead.

## 2. Status (2026-12-02, 22:30)

Done and verified: Propositions 2.2–2.4, 3.1–3.4 (Steps 1–3), and the pieces of Step 4 listed
below. `Existence/LocalStatement.lean` holds the target `LocalWellPosedness` (with `μ + f₀ ≥ 0`,
revision recorded in the audit).

Reusable Step 4 pieces: `JetEnergy` (6.3), `VelocityDissipation` and
`SpatialVelocityDissipation` (6.4)–(6.8), `AngularAbsorption`, `CollisionProfiles`,
`SpatialCommutator` (6.9), `Transport`, `Viscosity` (7.5), `ShortTime`, `WeakTimeEnergy`
(energy identity for a jet with dual time derivative), `Regularization` (spatial Fourier
projections, the space (7.10)), `Existence/NonNegativity`.

## 3. Change of route: continuous pairings, density, no cutoff limits

Stop the identification of the angular-cutoff extension on the viscous domain
(`Energy/CutoffLimit.lean`, `Energy/CollisionDifferenceBound.lean`). It is not needed.

**Reason.** Every collision pairing in §6–7 is taken either on smooth tests or on the viscous
class (7.10), where `W^{l−|α|+3} ∂^α f ∈ L²ₓ H¹ᵥ`. On that class the pairing
`(Q(μ+g, f), W^{2(l−|α|)} f)` is continuous in `f` by Prop 2.2 with `σ = 0`: continuity needs
`f ∈ H^s` at weight `m₀(l−2) + γ/2 + 2s`, and the class gives weight `m₀(l+1)` in `H¹`, with
`3m₀ > 3 > γ/2 + 2s`. So every inequality there follows from its Schwartz version by density.
Density of finite Fourier sums with Schwartz velocity coefficients is in `Spaces/YSpace.lean`
and `Energy/Regularization.lean`.

**One new theorem (pre-approved; confirmed by the user on 2026-12-03).** Proposition 3.2 for the continuous form of
`exists_weakCollision_weighted_extension` (Prop 2.2): for `f` in weighted `H^s` at weight
`k + γ/2 + 2s` and `g` in the weighted `L¹ ∩ L²` space with `μ + g ≥ 0` and
`‖g‖_{L¹_{3+γ+2s}} ≤ δ`, the real part of the pairing against `⟨v⟩^{2k} f` satisfies the
right-hand side of `exists_weak_weighted_self_coercive_on_schwartz`. Proof by density from
that Schwartz theorem. Approximate `G = μ + g` by smooth, nonnegative, compactly supported `Gₙ`
(truncation and mollification as in `Coercivity/WeightedSobolev.lean`) and put `gₙ = Gₙ − μ`;
use `δ/2` in the hypothesis so smallness survives the limit. Expected size 300–600 lines.

**Two restatements (pre-approved; confirmed by the user on 2026-12-03).** Restate `exists_diagonal_velocity_dissipation` and
`exists_integral_diagonal_velocity_dissipation` with the continuous form in place of
`extendedWeightedSelfCollision`. Log both in `LOCAL-STATEMENTS.tsv`.

Any other statement change: record it and its reason in `README.md` and continue only if the
hypotheses stay no stronger than the paper's.

`extendedWeightedSelfCollision` and its files stay as they are; do not delete them.

## 4. Remaining steps

Paper equation numbers refer to §6–7.

**A. Duality estimate for the viscous linear problem (7.4).** For
`h ∈ C^∞([0,T] × T³; 𝓢(ℝ³))` with `h(T) = 0`, prove the lower bound for `Re (h, 𝒬h)_{Y_l}`
on p. 61 and its consequences (7.6)–(7.9). All pairings are integrals of Schwartz functions;
use the Schwartz versions of (3.14), (3.24), (3.26) and the (6.3)–(6.9) lemmas, with the
frozen background `g` satisfying the hypotheses of Lemma 7.1.

**B. Existence of the viscous solution `f_κ`.** The paper's Hahn–Banach step (p. 62–63) has
gaps; do not formalize it as written.

- *G1 (main gap).* `G` is extended on `L¹(0,T;Y_l) ∩ L²(0,T;Ỹ_l)`. The dual of an intersection
  is the sum `L^∞(0,T;Y_l) + L²(0,T;Ỹ_l^*)`, not the intersection. So the representation gives
  `f_κ = f₁ + f₂`, and neither `f_κ ∈ L^∞(Y_l)` nor the regularity (7.10) follows.
- *G2.* The adjoint operator uses `κW⁴(λ₀ − Δᵥ)` while (7.4) and (7.5) use `2κW⁶(λ₀ − Δᵥ)`.
  Use the (7.4)/(7.5) form throughout.
- *G3.* The `L^∞(Y_l)` bound and the attainment of the initial datum are not consequences of
  the representation. They come from Step C.

**Bypass: one Hilbert norm.** Let `𝒱` be the viscous jet space of (7.10)
(`WeightedJet 1 m₀ (k + 3m₀)`, see `Energy/Regularization.lean`) and `H = L²(0,T;𝒱)`.
For a smooth test `h` with `h(T) = 0`, let `a(h) ∈ H^*` be `f ↦ ∫₀ᵀ (f, 𝒬h)_{Y_l} dt`, the
`Y_l` pairing between `𝒱` and its dual. Take `‖·‖_{Ỹ_l}` to be the dual norm of `𝒱` under the
`Y_l` pairing (equivalent to the paper's weighted `H⁻¹` norm, but no equivalence is needed).
Then the second estimate in (7.9) reads
`‖h‖²_{L^∞(Y_l)} + (κ/2)‖h‖²_{L²(𝒱)} ≤ C_κ ‖a(h)‖²_{H^*}`, which gives
`|G(h)| ≤ |(f₀, h(0))_{Y_l}| + |∫(Q(g, μ), h)| ≤ C ‖a(h)‖_{H^*}` (the second term by Prop 3.3
and the `L²(𝒱)` bound). Apply `exists_apply_eq_of_norm_le` in
`Toolkit/FunctionalAnalysis/Duality/DualityExistence.lean` (weak-form duality existence, `H` Hilbert;
use the underlying real inner product space of the complex jets). It gives `f_κ ∈ L²(0,T;𝒱)`,
that is the class (7.10), with `a(h)(f_κ) = G(h)` for all tests: the weak form of (7.4). No
`L¹` space, no intersection, no Hahn–Banach extension. Only the second estimate (7.9) is
needed; (7.7)–(7.8) are not.

**Time box.** If closing a gap in this step (or a further gap found here) takes more than
30 minutes, state the missing fact as a named hypothesis and move on: a `def … : Prop` with a
docstring citing the paper's page and equation, taken as an explicit argument by the theorems
that use it and by `LocalWellPosedness`'s proof. Never use `sorry` or `axiom` for this. List
every such hypothesis in `README.md` under "Open hypotheses", with the reason it is believed
true and what a proof would need.

**B′. Real-structure bridge: READY (2026-12-03, 11:00).** `Spaces/RealStructure.lean` (750
lines) and `Existence/RealOperators.lean` (85) build with standard axioms; declarations are in
`Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/statements/REAL-STRUCTURE.tsv`. Do not edit these files. Use them in Steps
C–G instead of new operator-by-operator `_neg_conj` lemmas:

1. *Tests indexed by a mode `n`:* state `IsConjSymmetricFamily SchwartzMap.conjCLM
   SchwartzMap.conjCLM T` and build it from `const`, `comp`, `add`, `sum`, `smul` (see
   `isConjSymmetricFamily_transportTest`, `isConjSymmetricFamily_weightedAdjointModeTest`).
2. *Scalar facts on real fields* (`moment_neg_conj`, `collisionMoment_neg_conj` patterns):
   `WeightedJet.phaseFourierCoeff_neg_of_isReal` with `toDistribution_weightedConjugation_apply`.
3. *An operator or the Galerkin projection preserves real fields:* give its Fourier action and
   apply `WeightedJet.IsReal.map`; for `P_N` on a symmetric mode set use
   `WeightedJet.IsReal.sum_spatialMode`; for "mode plus reflected conjugate" use
   `isReal_add_conjugation` with `conjugation_singleSpatialMode`.
4. *Pairings of real fields:* `WeightedJet.inner_eq_ofReal_re` replaces imaginary-part-zero
   arguments.

For new trilinear collision bounds (e.g. (7.22)) reuse `exists_weightedCollisionFourierTest_trilinear`.
Do not retrofit existing files.

**C. Energy bound (7.2): Galerkin truncation in x instead of [8].** The paper justifies (7.11)
by regularizing `f_κ` in x "as in [8]". Do not formalize [8]: a spatial projection `P_N` does not
commute with `Q(μ + g, ·)` when `g` depends on x, so regularizing the solution needs a
Friedrichs-type commutator estimate. Project the equation instead.

- *Approximate problem.* For finite symmetric mode sets `S_N ↑ ℤ³`, let `P_N` be the Fourier
  projection in x (it keeps real functions real). Solve
  `∂ₜf + P_N(v·∇ₓf − Q(μ + g, f)) = P_N Q(g, μ) − 2κ W⁶(λ₀ − Δᵥ) f` on the range of `P_N`,
  with data `P_N f₀`. Transport commutes with `P_N`, so the equation preserves the range.
- *Existence at level N.* Steps A–B restricted to the range of `P_N`: the same adjoint estimate
  (the projection is self-adjoint in `Y_l`, which is diagonal in the x-modes) and the same Riesz
  bypass. On the range, x-derivatives are bounded, and transport is multiplication by `2πi v·n`
  on each mode, which maps the viscous class (7.10) into its `Y_l`-dual. So `∂ₜ f_N ∈ L²(𝒱^*)`
  and `WeakTimeEnergy` applies directly; no commutator is needed.
- *Energy bound.* Since `f_N = P_N f_N` and `P_N` is `Y_l`-self-adjoint,
  `(P_N Q(μ + g, f_N), f_N)_{Y_l} = (Q(μ + g, f_N), f_N)_{Y_l}`. Bound it with the continuous
  Props 3.2–3.4 as in (7.11), and integrate with `ShortTime` to get (7.14), uniform in N and κ.
- *Reuse Step A; do not re-prove §6 a third time.* The collision term of the forward energy
  estimate (7.11) is the same quantity as in the adjoint estimate of Step A:
  `Re (h, Q(μ + g, ·)^* h)_{Y_l} = Re (Q(μ + g, h), h)_{Y_l}`. State Step A's core collision
  inequality once, for fields with finitely many x-modes and Schwartz velocity coefficients,
  extend it by density (continuous forms) to finitely many x-modes with coefficients in the
  viscous class, and use that single lemma both for the adjoint estimate and for `f_N`. Likewise
  share the transport cancellation and the viscous lower bound (7.5) between the two directions.
- *Limits.* Pass N → ∞ (jointly with κ → 0 if convenient) by weak compactness as in Step D. The
  bounds (7.2)–(7.3) pass to the limit by weak lower semicontinuity. The energy bound is needed
  only as an inequality for the limit, so no energy identity for the limit is required.

`Energy/Regularization.lean` (projections converge in the viscous norm) is used for the data
`P_N f₀ → f₀` and for the limit, not for regularizing a solution. If this route still hits a
gap that takes more than 30 minutes, apply the time box of Step B.

**D. Limit `κ → 0`.** Weak-* compactness from the uniform bound (7.2), and passage to the limit
in the weak formulation (7.1): the collision terms are linear in `f_κ` with fixed tests.
Obtain (7.3) from the dissipation term as in the paper (Corollary B.1).

**E. Non-negativity.** Follow p. 64–65: test (7.15) with `F₋ W^{2m}`. The pointwise split of
`Q(G, F) F₋` into `Q(G, F₋) F₋` and the nonpositive gain term `B G′_* (F₊)′ F₋` needs the
integral form of `Q`. This is the one place where angular-cutoff approximation is appropriate:
do the split at positive cutoff, using `Existence/NonNegativity.lean`, and pass to the limit
only in the final inequality. Then apply the continuous Prop 3.2 at weight `m` and Grönwall.

**F. Iteration and contraction (Theorem 7.1).** Iterate (7.18) with Lemma 7.1; the uniform
bounds (7.19)–(7.20) and the nonnegativity of each `μ + fⁿ` hold by induction. Prove (7.21)
and (7.22) for `wⁿ = fⁿ⁺¹ − fⁿ` at the lower weight `l′ = l − 2`, using Props 2.2, 3.1 and the
weight conditions `9 + γ ≤ l′ ≤ l − 2s`. `spatial_collision_weight_of_contraction_range` already
derives the commutator threshold from this range. Conclude (7.25)–(7.28).

**G. Passage to the limit (7.29) and uniqueness.** Prop 2.2 with `(σ, m) = (−s, 0)` and the
convergence (7.27) give (7.29). Uniqueness: the difference of two solutions in the class of
`IsLocalSolution` satisfies (7.25) with `wⁿ⁻¹ = wⁿ`; the energy identity at weight `l′` uses the
extra weight of the class at weight `l`, so again only continuous pairings are needed.

**H. Final theorem.** Prove `LocalWellPosedness K s γ m₀` under the kernel hypotheses already
used in Props 3.1–3.4 (angular tail bound, forward support, the two-sided grazing bound,
`kin = r^γ` with `0 < γ ≤ 1`, measurability) and `m₀ > max(4s, 1)`. Choose the weight
threshold `k₀` to cover the conditions in Remark 7.1 (`δ₄ < 1/8`), (7.20), (7.26) and the
contraction range. Record the final hypotheses in `README.md`.

## 5. Out of scope

Theorem 1.2 (global existence and decay) is a separate task, see `THM-1.2-WITHOUT-SEC5.md`.
Do not start it. Do not move files to shared folders; library promotions are decided after
the paper is finished.

## 6. Review messages

The reviewer checks the new code hourly overnight and writes findings to
`Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/REVIEW-2026-12-03.md`. Read the newest entry before starting a new step.

## 7. After Theorem 1.1: remove "jet" from the naming

The user does not want the word "jet" in names (it is not PDE terminology). Do this refactor
only after `LocalWellPosedness` is proved, as a pure rename (no statement content changes), and
log the old → new names in `LOCAL-STATEMENTS.tsv`. Until then, keep existing names, but do not
coin new declaration or file names containing "jet".

Mapping (main name `PhaseSobolev` confirmed by the user, 2026-12-03):

| Current | New |
|---|---|
| `WeightedJet s m₀ k` | `PhaseSobolev s m₀ k` (phase-space Sobolev space: `H²ₓ H^s_v`, weight `⟨v⟩^{k − m₀|α|}` on `∂ₓ^α`) |
| `.component a` | `.derivative a` |
| `SameTopCoeffs` | `SameFunction` |
| `WeightedJet.energy`, `hasDerivAt_half_jetEnergy` | `PhaseSobolev.energy`, `hasDerivAt_half_energy` |
| `interpolatedJetWeight` | `interpolatedDerivativeWeight` |
| `weightedJetSubmodule`, `weightedJetGelfand`, `RJet`, `PhaseJet` | `phaseSobolevSubmodule`, `phaseSobolevGelfand`, `RealPhaseSobolev`, `PhaseSobolevData` |
| `spatialCollisionJetModes`, `*_jet_*` lemma names | drop `jet`: `spatialCollisionModes`, `exists_spatial_collision_term_le`, … |
| docstrings and comments ("jet", "jets") | "phase Sobolev field", or the paper's `Y_l` / (1.9) space |

The same cleanup pass also covers: bundling the repeated kernel hypotheses into one structure,
lifting `let` definitions out of statements, and removing stale `maxHeartbeats` raises.
