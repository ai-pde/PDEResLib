import PDE.Basics.Wave.WaveIVP1D
import Mathlib.Algebra.Ring.Periodic

/-!
# The fixed-end wave equation on a bounded interval via odd periodic extension

The Dirichlet problem `u_tt = c² u_xx` on `(0, L)`, `u(0,t) = u(L,t) = 0`, `u(x,0) = g(x)`,
`u_t(x,0) = 0` is solved by extending `g` to an odd `2L`-periodic function `G` on `ℝ` and taking
the D'Alembert solution `u(x,t) = ½[G(x+ct) + G(x−ct)]` of the initial value problem on the whole
line. The reflection identities `G(−x) = −G(x)` and `G(L+x) = −G(L−x)` give the two boundary
conditions.

Regularity of the extension (`G ∈ C²`) is taken as a hypothesis: it holds exactly when `g` is
`C²` on `[0,L]` with `g(0) = g(L) = g''(0) = g''(L) = 0`.
-/

open Set

namespace Wave

/-- `G` is the odd, `2L`-periodic extension of `g : [0, L] → ℝ` to the real line. -/
structure IsOddPeriodicExtension (L : ℝ) (g G : ℝ → ℝ) : Prop where
  odd : ∀ x, G (-x) = -G x
  periodic : Function.Periodic G (2 * L)
  eqOn : ∀ x ∈ Icc 0 L, G x = g x

namespace IsOddPeriodicExtension

variable {L : ℝ} {g G : ℝ → ℝ}

theorem apply_zero (h : IsOddPeriodicExtension L g G) : G 0 = 0 := by
  have := h.odd 0
  simp only [neg_zero] at this
  linarith

/-- Reflection about the right endpoint: `G(L + x) = −G(L − x)`. -/
theorem reflect_right (h : IsOddPeriodicExtension L g G) (x : ℝ) : G (L + x) = -G (L - x) := by
  have h1 : G (x - L + 2 * L) = G (x - L) := h.periodic (x - L)
  rw [show x - L + 2 * L = L + x by ring] at h1
  rw [h1, show x - L = -(L - x) by ring, h.odd]

theorem apply_L (h : IsOddPeriodicExtension L g G) : G L = 0 := by
  have := h.reflect_right 0
  simp only [add_zero, sub_zero] at this
  linarith

end IsOddPeriodicExtension

/-- The fixed-ends solution `u(x,t) = ½[G(x+ct) + G(x−ct)]` built from the extension `G`. -/
noncomputable def fixedEndsSolution (c : ℝ) (G : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (G (x + c * t) + G (x - c * t)) / 2

theorem fixedEndsSolution_eq_dAlembert (c : ℝ) (G : ℝ → ℝ) :
    fixedEndsSolution c G = dAlembert c G 0 := by
  funext x t; simp [fixedEndsSolution, dAlembert]

/-- The fixed-ends solution solves the whole-line initial value problem with data `(G, 0)`. -/
theorem isSolutionWaveIVP1D_fixedEndsSolution {c : ℝ} (hc : 0 < c) {G : ℝ → ℝ}
    (hG : ContDiff ℝ 2 G) : IsSolutionWaveIVP1D c G 0 (fixedEndsSolution c G) := by
  rw [fixedEndsSolution_eq_dAlembert]
  exact isSolutionWaveIVP1D_dAlembert hc hG contDiff_const

theorem fixedEndsSolution_apply_zero_time (c : ℝ) (G : ℝ → ℝ) (x : ℝ) :
    fixedEndsSolution c G x 0 = G x := by
  simp [fixedEndsSolution]

/-- Left boundary condition from oddness. -/
theorem fixedEndsSolution_left {G : ℝ → ℝ} (hodd : ∀ x, G (-x) = -G x) (c t : ℝ) :
    fixedEndsSolution c G 0 t = 0 := by
  simp [fixedEndsSolution, hodd]

/-- Right boundary condition from the reflection identity `G(L+x) = −G(L−x)`. -/
theorem fixedEndsSolution_right {L : ℝ} {g G : ℝ → ℝ} (h : IsOddPeriodicExtension L g G)
    (c t : ℝ) : fixedEndsSolution c G L t = 0 := by
  have hr := h.reflect_right (c * t)
  simp [fixedEndsSolution, hr]

end Wave
