# Linear evolution equations

Layout (2026-12-03):

* `Setting.lean`: the shared setting (spaces `V ↪ W ↪ H`, the skew, Gårding and regularizing forms,
  tests, weak solutions), used by all parts below.
* `Duality/`: existence by duality (Hahn–Banach / Lions): time layer, backward estimate, regularized
  existence, energy bound, truncations in time and by projections, limits, examples.
* `Uniqueness.lean`: uniqueness in a weaker norm (energy method).
* `ExtensionExample.lean`: finite-dimensional instances of the projection and uniqueness theorems.
* `Positivity/` (2026-12-03): weak maximum principle in `L²(ν)` (Stampacchia's method).
  * `ChainRule.lean`: on a Gelfand triple, `Φ(ũ(t)) ≤ Φ(ũ(a)) + 2∫ₐᵗ ⟨u', N u⟩` for `Φ` continuous
    with subgradients `2 ι (N v)` at `ι v`
    (`GelfandTriple.MemW.le_add_two_mul_integral_of_subgradient`, by Steklov averages; no time
    regularization of `u`); `MemW.inner_continuousRep_sub_eq`.
  * `Stampacchia.lean`: abstract estimate `Φ(ũ(t)) ≤ Φ(u₀) e^{2∫β}` for regularized solutions
    (`LinearEvolutionData.le_mul_exp_of_isViscousWeakSolution`); `NegPart ι` (negative part on `V`,
    `ι v₋ = min(ι v, 0)`); positivity `NegPart.nonneg_continuousRep_of_isViscousWeakSolution`,
    `NegPart.ae_nonneg_of_isViscousWeakSolution` under `σ(v₋, v) = σ(v₋, v₋)`, `b(t; v₊, v₋) ≥ 0`,
    `r(v₊, v₋) ≥ 0`, `⟨F, v₋⟩ ≤ 0`, `u₀ ≥ 0`; comparison `NegPart.ae_le_of_isViscousWeakSolution`.
  * `Limit.lean`: `LinearEvolutionData.exists_weak_solution_ae_mem` (Theorem 4 with values in a
    closed convex `K ⊆ H` if the regularized truncated solutions have them) and
    `NegPart.exists_nonneg_weak_solution`. Not covered: the projected version (projections do not
    commute with `v ↦ v₋`).
  * `Example.lean`: `u' + u = F` in `L²(ν)` (`l2RelaxationExample_exists_nonneg_weak_solution`).

## Existence by duality

Existence and uniqueness for linear evolution equations `∂ₜu + A(t)u = F` by Lions' duality
(transposition) method: an energy estimate for the backward adjoint problem on smooth tests,
then a representation of the data functional (`Toolkit/FunctionalAnalysis/Duality/DualityExistence.lean`).

* `Duality/DualityExistence.lean`: the time layer of the duality (transposition) existence method:
  backward energy estimate by Grönwall backward in time (`norm_le_of_backward_energy_le`, constant
  `backwardEnergyConst a b λ = 2 √(b − a) e^{λ⁺(b − a)}`), existence of `g ∈ L²(a, b; H)` with
  `⟪g, P* φ⟫ = ℓ φ` (`exists_inner_eq_of_backward_energy_le`, from
  `Toolkit/FunctionalAnalysis/Duality/DualityExistence.lean`), and the sense of the initial datum
  (`ae_eq_add_integral_of_forall_integral_mul_deriv_eq`, du Bois-Reymond with a boundary term).

Abstract framework (2026-12-03), for real Hilbert spaces `V ↪ W ↪ H` (`V → H` injective with
dense range), a quasi-skew form `σ : V × H → ℝ` (`|σ(v, v)| ≤ C_σ‖v‖²_H`), a Gårding form
`b(t) : W × V → ℝ` in `L²(0, T)` with `c‖w‖²_W − a(t)‖w‖²_H ≤ b(t)(w, w)`, data `u₀ ∈ H`,
`F ∈ L²(0, T; W′)`:

* `Setting.lean`: `LinearEvolutionData`, tests (`backwardTests`), weak and viscous weak solutions.
* `Duality/BackwardEstimate.lean`: `backward_energy_le` (backward estimate for the regularized adjoint).
* `Duality/ViscousExistence.lean`: `exists_viscous_weak_solution` (solution in `L²(0, T; V)` by Riesz).
* `Duality/EnergyEstimate.lean`: `energy_le_of_isViscousWeakSolution`, `memW_of_isViscousWeakSolution`,
  `continuousRep_zero_of_isViscousWeakSolution` (energy bound uniform in the regularization).
* `Duality/Truncation.lean`: truncation of the Gårding form in time (`tendsto_integral_truncate_sub`).
* `Duality/Limit.lean`: `exists_weak_solution` (solution in `L²(0, T; W)` with the energy bound).
* `Duality/Example.lean`: a finite-dimensional sanity instance.

Extensions (2026-12-03):

* `Duality/Projection.lean`: `ProjectedEvolutionData`, an unbounded skew form `σ : V →ₗ.[ℝ] H'` made
  bounded by orthogonal projections `P N` on `H` (preserving `V` and the domain of `σ`,
  commuting with `σ`, `P N → 1` strongly on `H`, quasi-skewness constant uniform in `N`); the
  truncated problems `projected N : LinearEvolutionData V W H` (`σ` replaced by `σ(P N ·, ·)`,
  same constants, so Theorems 1–4 apply), `projected_energyBound` (bound uniform in `N`) and
  `ProjectedEvolutionData.exists_weak_solution` (limit `N → ∞`, tested on the tests with values
  in the domain of `σ`, in particular in a fixed range of `P N`).
* `Uniqueness.lean`: `WeakerTriple` `W ↪ V₋ ↪ H₋` (`σ₋` bounded on `V₋ × W` and quasi-skew in
  `H₋`, `b₋` bounded `W × V₋`, essentially bounded in time, Gårding for `(V₋, H₋)`);
  `WeakerTriple.ae_eq_zero_of_isZeroDataSolution` (Theorem 5, energy identity in `H₋` and
  Grönwall), and two weak solutions in `L²(0, T; W)` with the same data coincide
  (`LinearEvolutionData.ae_eq_of_isWeakSolution`, `ProjectedEvolutionData.ae_eq_of_isWeakSolution`)
  when a dense set of weaker tests is represented by tests of the problem.
* `Duality/EnergyLimit.lean`: weak limits in `L²(0, T; W)` preserve the combined bound
  `‖L u(t)‖² + c ∫₀ᵗ ‖u‖² ≤ E` (`TimeDependent.ae_norm_sq_add_integral_le_of_weakTendsto`).
* `ExtensionExample.lean`: the instance of `Example.lean` with a weaker triple and with a partially
  defined skew form: existence and uniqueness (`complexRotationExample_existsUnique`,
  `complexRotationProjected_existsUnique`).

Not yet: the combined bound `‖u(t)‖² + c∫₀ᵗ‖u‖² ≤ E` as a statement of `exists_weak_solution`
(the limit step is `EnergyLimit.lean`; the regularized solutions satisfy it by Theorem 3, but the
sequence is built inside the private lemmas of `Limit.lean`).

Design: `KineticTheory/Design-Note/Foundation/LINEAR-EVOLUTION-FRAMEWORK.md`; declarations:
`KineticTheory/Design-Note/Foundation/statements/LINEAR-EVOLUTION.tsv`.
