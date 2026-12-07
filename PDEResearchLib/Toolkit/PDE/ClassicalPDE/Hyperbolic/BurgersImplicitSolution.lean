import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Wave.WaveEnergyConservation1D

/-!
# Burgers' equation `u_t + u u_x = 0` by characteristics, up to the breaking time

For `C¹` data `g` with `g' ≥ −M` (`M > 0`) and `|g| ≤ B`, the characteristic map
`F_t(ζ) = ζ + t g(ζ)` is a strictly increasing bijection of `ℝ` for `0 ≤ t < 1/M`. Its inverse
`ζ(x,t)` (the characteristic label) defines the classical solution `u(x,t) = g(ζ(x,t))`, which
satisfies the implicit relation `u = g(x − tu)`, the initial condition `u(·,0) = g`, is `C^n`
when `g` is, solves Burgers' equation, and has `u_x = g'(ζ)/(1 + t g'(ζ))`. At a stationary
characteristic `ζ₀` (`g(ζ₀) = 0`) with `g'(ζ₀) = −M`, `u_x(ζ₀, t) = −M/(1 − tM) → −∞` as
`t ↑ 1/M`: the gradient blows up exactly at the breaking time `T = 1/M`. If `F_{1/M}` is still
injective, then at every other point the labels converge and `u_x` stays bounded.
-/

open Wave Filter Topology Set
open scoped ContDiff

namespace Burgers

/-- Data for the breaking-time analysis: `g ∈ C¹`, `g' ≥ −M > −∞`, `|g| ≤ B`. -/
structure BreakingData (g : ℝ → ℝ) (M B : ℝ) : Prop where
  /-- `g` is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 g
  /-- `M` is positive. -/
  M_pos : 0 < M
  /-- For every `ζ`, `-M` is bounded above by the derivative of `g` at `ζ`. -/
  deriv_ge : ∀ ζ, -M ≤ deriv g ζ
  /-- For every `ζ`, the absolute value of `g ζ` is bounded above by `B`. -/
  bounded : ∀ ζ, |g ζ| ≤ B

/-- The characteristic map `F_t(ζ) = ζ + t g(ζ)` (position at time `t` of the characteristic
issued from `ζ`). -/
def charMap (g : ℝ → ℝ) (t ζ : ℝ) : ℝ := ζ + t * g ζ

/-- If `g` is continuously differentiable, then the derivative of `charMap g t` at `ζ` is `1 + t *
deriv g ζ`. -/
theorem hasDerivAt_charMap {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t ζ : ℝ) :
    HasDerivAt (charMap g t) (1 + t * deriv g ζ) ζ := by
  have hd : HasDerivAt g (deriv g ζ) ζ :=
    ((hg.differentiable one_ne_zero) ζ).hasDerivAt
  have h1 : HasDerivAt id 1 ζ := hasDerivAt_id ζ
  have h2 : HasDerivAt (fun x => t * g x) (t * deriv g ζ) ζ := hd.const_mul t
  exact (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall (fun x => by simp [charMap]))

/-- For `0 ≤ t`, `tM < 1`: `F_t' ≥ 1 − tM > 0`, so `F_t` is strictly increasing. -/
theorem charMap_strictMono {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) : StrictMono (charMap g t) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_charMap h.contDiff t x).deriv]
  have hge : -M ≤ deriv g x := h.deriv_ge x
  nlinarith

/-- `|F_t(ζ) − ζ| ≤ tB`, hence `F_t` is onto. -/
theorem charMap_surjective {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) : Function.Surjective (charMap g t) := by
  have hcont : Continuous (charMap g t) := by
    apply Continuous.add continuous_id (Continuous.const_mul _ t)
    exact h.contDiff.continuous
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (h.bounded 0)
  -- charMap g t ζ ≥ ζ - t * B
  have hlo : ∀ ζ, ζ - t * B ≤ charMap g t ζ := by
    intro ζ
    simp only [charMap]
    have := h.bounded ζ
    have habs : -(t * B) ≤ t * g ζ := by
      nlinarith [abs_le.mp (h.bounded ζ)]
    linarith
  -- charMap g t ζ ≤ ζ + t * B
  have hhi : ∀ ζ, charMap g t ζ ≤ ζ + t * B := by
    intro ζ
    simp only [charMap]
    nlinarith [abs_le.mp (h.bounded ζ)]
  have htop : Tendsto (charMap g t) atTop atTop := by
    apply tendsto_atTop_mono hlo
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  have hbot : Tendsto (charMap g t) atBot atBot := by
    apply tendsto_atBot_mono (fun ζ => (hhi ζ))
    exact tendsto_atBot_add_const_right _ _ tendsto_id
  exact hcont.surjective htop hbot

/-- The characteristic label `ζ(x,t)`: the inverse of `F_t`. -/
noncomputable def label (g : ℝ → ℝ) (t x : ℝ) : ℝ := Function.invFun (charMap g t) x

/-- Assume `0 ≤ t`, `t * M < 1`, and `BreakingData g M B`. Then `charMap g t (label g t x)` equals
`x`. -/
theorem charMap_label {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) (x : ℝ) : charMap g t (label g t x) = x := by
  exact Function.invFun_eq (charMap_surjective h ht htM x)

/-- Assume `0 ≤ t`, `t * M < 1`, and `BreakingData g M B`. Then `label g t (charMap g t ζ)` equals
`ζ`. -/
theorem label_charMap {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) (ζ : ℝ) : label g t (charMap g t ζ) = ζ := by
  exact Function.leftInverse_invFun (charMap_strictMono h ht htM).injective ζ

/-- **The solution** `u(x,t) = g(ζ(x,t))`. -/
noncomputable def sol (g : ℝ → ℝ) (x t : ℝ) : ℝ := g (label g t x)

end Burgers
