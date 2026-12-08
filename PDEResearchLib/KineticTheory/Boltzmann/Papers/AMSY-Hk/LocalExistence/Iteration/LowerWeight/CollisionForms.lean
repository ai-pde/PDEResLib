import Mathlib.MeasureTheory.Function.Holder
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionExtension

/-! # Spatially integrated velocity forms for (7.15) and (7.21) -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

section Spatial

variable {X F G H : Type*} [MeasurableSpace X] (ν : Measure X)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The real spatial pairing when the background is bounded in space
and both trial and test functions are square-integrable in space. -/
def integrateVelocityForm (B : F →L[ℝ] G →L[ℝ] H →L[ℝ] ℂ) :
    Lp F ⊤ ν →L[ℝ] Lp G 2 ν →L[ℝ] StrongDual ℝ (Lp H 2 ν) :=
  let J := (ContinuousLinearMap.id ℝ (H →L[ℝ] ℂ)).lpPairing ν 2 2
  let R := (ContinuousLinearMap.compL ℝ (Lp H 2 ν) ℂ ℝ) Complex.reCLM
  ((R.comp J).postcomp (Lp G 2 ν)).comp (B.holderL ν ⊤ 2 2)

/-- The spatially integrated form agrees with its fiberwise velocity
pairing on the representative functions. -/
theorem integrateVelocityForm_apply (B : F →L[ℝ] G →L[ℝ] H →L[ℝ] ℂ)
    (f : Lp F ⊤ ν) (g : Lp G 2 ν) (h : Lp H 2 ν) :
    integrateVelocityForm ν B f g h = (∫ x, B (f x) (g x) (h x) ∂ν).re := by
  unfold integrateVelocityForm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.postcomp_apply,
    ContinuousLinearMap.compL_apply, Complex.reCLM_apply]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [B.coeFn_holder (r := 2) f g] with x hx
  exact congrArg (fun A : H →L[ℝ] ℂ => A (h x)) hx

/-- `fun x => B (f x) (g x) (h x)` is integrable with respect to `ν`. -/
theorem integrable_velocityForm (B : F →L[ℝ] G →L[ℝ] H →L[ℝ] ℂ)
    (f : Lp F ⊤ ν) (g : Lp G 2 ν) (h : Lp H 2 ν) :
    Integrable (fun x => B (f x) (g x) (h x)) ν := by
  let R := B.holderL ν ⊤ 2 2 f g
  let A := ContinuousLinearMap.apply ℝ ℂ (E := H)
  let S := A.holderL ν 2 2 1 h R
  refine (memLp_one_iff_integrable.mp (Lp.memLp S)).congr ?_
  filter_upwards [B.coeFn_holder (r := 2) f g, A.coeFn_holder (r := 1) h R] with x hx hy
  exact hy.trans (congrArg (fun A : H →L[ℝ] ℂ => A (h x)) hx)

/-- `integrateVelocityForm ν B f g h` is the integral `∫ x, (B (f x) (g x) (h x)).re ∂ν`. -/
theorem integrateVelocityForm_eq_integral_re (B : F →L[ℝ] G →L[ℝ] H →L[ℝ] ℂ)
    (f : Lp F ⊤ ν) (g : Lp G 2 ν) (h : Lp H 2 ν) :
    integrateVelocityForm ν B f g h = ∫ x, (B (f x) (g x) (h x)).re ∂ν :=
  (integrateVelocityForm_apply ν B f g h).trans
    (integral_re (integrable_velocityForm ν B f g h)).symm

end Spatial

end KineticTheory.Boltzmann.AMSY
