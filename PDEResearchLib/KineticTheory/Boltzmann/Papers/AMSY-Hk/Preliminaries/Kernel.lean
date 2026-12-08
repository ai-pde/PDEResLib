import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.KernelClasses

/-! # The kernel hypotheses of [11]

`AMSYKernel K s γ` bundles the assumptions on the collision kernel under which [11] proves
Theorems 1.1 and 1.2: the angular tail bound of order `2s`, forward support, the kinetic factor
`r ^ γ` (measurable), the ranges `0 < s < 1` and `0 < γ ≤ 1`, and the two-sided grazing bound
`b(cos θ) ≍ θ ^ (-2 - 2s)` near `θ = 0` ((1.2)–(1.3) of [11]). The constants of the tail and
grazing bounds are existential: no statement depends on them.
-/

open Set

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- The collision kernel hypotheses of [11], (1.2)–(1.3), as used in Theorems 1.1 and 1.2. -/
structure AMSYKernel (K : CollisionKernel 3) (s γ : ℝ) : Prop where
  /-- The angular tail bound of order `2s`. -/
  tail : ∃ B : NNReal, HasAngularTailBound K s B
  /-- The angular kernel vanishes for `θ > π / 2`. -/
  forward : IsForwardSupported K
  /-- The kinetic factor is measurable. -/
  measurable_kin : Measurable K.kin
  /-- The kinetic factor is `r ^ γ`. -/
  kin_eq : ∀ r ≥ 0, K.kin r = r ^ γ
  s_pos : 0 < s
  s_lt_one : s < 1
  γ_pos : 0 < γ
  γ_le_one : γ ≤ 1
  /-- The two-sided grazing bound `c θ ^ (-2 - 2s) ≤ b(cos θ) ≤ C θ ^ (-2 - 2s)` on `(0, a]`. -/
  grazing : ∃ a c C : ℝ, a ∈ Ioc 0 (Real.pi / 2) ∧ 0 < c ∧ 0 < C ∧
    ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s)

end KineticTheory.Boltzmann.AMSY
