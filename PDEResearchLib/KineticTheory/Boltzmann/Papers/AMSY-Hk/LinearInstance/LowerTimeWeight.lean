import PDEResearchLib.Toolkit.PDE.LinearEvolution.Uniqueness

/-! # Exponential conjugation of the lower-weight form in (E1) -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {W V H : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}

/-- The pivot-space inner product pulled back to the lower-order trial and test spaces. -/
private def lowerPivotPairing (R : WeakerTriple W V H T) : W →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip R.inc).comp
    ((innerSL ℝ).comp (R.inc.comp R.incW))

/-- The lower-weight uniqueness triple after the same exponential time weight as (E1). -/
def forwardWeightedLowerTriple (R : WeakerTriple W V H T) (rate : ℝ) (hrate : 0 ≤ rate) :
    WeakerTriple W V H T := by
  let B := rate • lowerPivotPairing R
  refine { R with
    gardingForm := fun t => R.gardingForm t - B
    memLp_gardingForm := R.memLp_gardingForm.sub (memLp_const B)
    gardingCoeff := fun t => R.gardingCoeff t + rate
    integrableOn_gardingCoeff := R.integrableOn_gardingCoeff.add
      (integrableOn_const (by simp [Real.volume_Ioo]))
    gardingCoeff_nonneg := R.gardingCoeff_nonneg.mono fun t ht => add_nonneg ht hrate
    garding := ?_ }
  filter_upwards [R.garding] with t ht
  intro w
  have hb : B w (R.incW w) = rate * ‖R.inc (R.incW w)‖ ^ 2 := by
    change rate * ⟪R.inc (R.incW w), R.inc (R.incW w)⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq]
  have h := sub_le_sub_right (ht w) (B w (R.incW w))
  simpa only [add_mul, sub_sub, sub_apply, hb] using h

/-- If `0 ≤ rate`, then `(forwardWeightedLowerTriple R rate hrate).gardingForm t w v` equals
`R.gardingForm t w v - rate * ⟪R.inc (R.incW w), R.inc v⟫_ℝ`. -/
theorem forwardWeightedLowerTriple_gardingForm (R : WeakerTriple W V H T) (rate : ℝ)
    (hrate : 0 ≤ rate) (t : ℝ) (w : W) (v : V) :
    (forwardWeightedLowerTriple R rate hrate).gardingForm t w v =
      R.gardingForm t w v - rate * ⟪R.inc (R.incW w), R.inc v⟫_ℝ := by
  change (R.gardingForm t - rate • lowerPivotPairing R) w v = _
  rw [sub_apply, sub_apply, smul_apply, smul_apply]
  rfl

/-- If `0 ≤ rate`, then `(forwardWeightedLowerTriple R rate hrate).incW` equals `R.incW`. -/
@[simp] theorem forwardWeightedLowerTriple_incW (R : WeakerTriple W V H T) (rate : ℝ)
    (hrate : 0 ≤ rate) : (forwardWeightedLowerTriple R rate hrate).incW = R.incW := rfl

/-- If `0 ≤ rate`, then `(forwardWeightedLowerTriple R rate hrate).inc` equals `R.inc`. -/
@[simp] theorem forwardWeightedLowerTriple_inc (R : WeakerTriple W V H T) (rate : ℝ)
    (hrate : 0 ≤ rate) : (forwardWeightedLowerTriple R rate hrate).inc = R.inc := rfl

/-- If `0 ≤ rate`, then `(forwardWeightedLowerTriple R rate hrate).skewForm` equals `R.skewForm`.
-/
@[simp] theorem forwardWeightedLowerTriple_skewForm (R : WeakerTriple W V H T) (rate : ℝ)
    (hrate : 0 ≤ rate) : (forwardWeightedLowerTriple R rate hrate).skewForm = R.skewForm := rfl

end KineticTheory.Boltzmann.AMSY
