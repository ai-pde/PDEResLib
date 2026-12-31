import PDEResLib.KineticTheory.Boltzmann.Operator.Basic

/-!
# The Boltzmann operator without angular cutoff

A **non-cutoff** kernel of order `s ∈ (0, 1)` has an angular part with the non-integrable
singularity of inverse-power interactions: with `θ` the deviation angle (`cos θ = ⟪ẑ, σ⟫`),

  `c θ^{−1−2s} ≤ sin^{d−2} θ · b(cos θ) ≤ C θ^{−1−2s}`   for `θ ∈ (0, π/2]`,

and `b(cos θ) = 0` for `θ > π/2` (the usual symmetrization). The operator is defined in weak form,
in cancellation form (`Boltzmann.weakCollision`, `Boltzmann/Operator/WeakForm`). There
`φ(v') − φ(v) = Dφ(v)(v' − v) + O(θ²)` with `Dφ(v)(v' − v) = O(θ)`; the `O(θ²)` gain on the
first-order term comes from **azimuthal averaging** around `v − v⋆` (only the component of
`∫ b (v' − v) dσ` along `v − v⋆` survives, and it carries the factor `1 − cos θ = O(θ²)`), not from
the `v ↔ v⋆` symmetrization. The angular integral therefore converges for `φ ∈ W^{2,∞}` whenever
`∫ b(cos θ)(1 − cos θ) dσ < ∞` (finite momentum transfer, ADVW (10)), in particular for
`s ∈ (0, 1)`.

## Main definitions

* `IsNonCutoff K s`: the angular singularity of order `s`.
-/

open MeasureTheory Real Metric

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-- `K` is a non-cutoff kernel of order `s ∈ (0, 1)`. -/
structure IsNonCutoff (K : CollisionKernel d) (s : ℝ) : Prop where
  /-- `s` is positive. -/
  s_pos : 0 < s
  /-- `s` is strictly less than `1`. -/
  s_lt_one : s < 1
  /-- There exists `c C : ℝ` such that `c` is positive and `c` is bounded above by `C` and for
  every `θ ∈ Set.Ioc (0 : ℝ) (π / 2)`, `c * θ ^ (-1 - 2 * s)` is bounded above by `Real.sin θ ^ (d
  - 2) * K.ang (Real.cos θ)` and `Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)` is bounded above by
  `C * θ ^ (-1 - 2 * s)`. -/
  bounds : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ θ ∈ Set.Ioc (0 : ℝ) (π / 2),
    c * θ ^ (-1 - 2 * s) ≤ Real.sin θ ^ (d - 2) * K.ang (Real.cos θ) ∧
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ) ≤ C * θ ^ (-1 - 2 * s)
  /-- For every `θ ∈ Set.Ioc (π / 2) π`, `K.ang (Real.cos θ)` vanishes. -/
  vanish : ∀ θ ∈ Set.Ioc (π / 2) π, K.ang (Real.cos θ) = 0

end KineticTheory.Boltzmann.NonCutoff
