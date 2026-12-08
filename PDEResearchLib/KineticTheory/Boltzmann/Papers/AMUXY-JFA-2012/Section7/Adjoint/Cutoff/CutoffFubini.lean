import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Cutoff.CutoffOutput

/-! # Phase-space Fubini for the truncated collision output

Measure-theoretic tools for the cutoff collision output, which is an integral over relative
coordinates `y` of shifted phase products. To test it against a compact phase function one must
exchange the `y` integral with the phase integral, and then split the phase integral into position
and velocity.

## Main results

* `integrable_shiftedPhaseProduct_mul_test`: `k(y) f(y, z) φ(z)` is integrable on `A × ℝ⁶` when `f`
  is continuous, `k` is integrable on `A`, `A` lies in a compact set and `φ` has compact support.
* `integral_phase_prod_interchange`, `integrable_phase_prod_interchange`: Fubini in the order
  `y, z = (x, v)` versus `x, y, v`.

## Implementation notes

`Y` is the relative coordinate space `ℝ³ × S²` with the product of Lebesgue and surface measure. The
lemmas are stated for any s-finite `μ` on a topological space `Y`, which keeps them independent of
the collision geometry.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "S" => smoothCollisionCore
local notation "V" => Vel 3

/-- Compactness of the sets of shifts and test points supplies the integrability needed to exchange
the phase and collision integrations: `k(y) f(y, z) φ(z)` is integrable on `A × ℝ⁶`. The continuous
`f` is bounded on the compact set `K × tsupport φ`, and outside it the integrand vanishes. -/
theorem integrable_shiftedPhaseProduct_mul_test
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [SFinite μ] {A : Set Y} (hA : MeasurableSet A)
    {K : Set Y} (hK : IsCompact K) (hAK : A ⊆ K)
    {f : Y × Phase → ℝ} (hf : Continuous f) {k : Y → ℝ} (hk : IntegrableOn k A μ)
    (φ : S) :
    Integrable (fun z : Y × Phase => k z.1 * (f z * (φ : Phase → ℝ) z.2))
      ((μ.restrict A).prod volume) := by
  let J := tsupport (φ : Phase → ℝ)
  have hJ : IsCompact J := φ.property.2
  let F (z : Y × Phase) := f z * (φ : Phase → ℝ) z.2
  have hF : Continuous F := hf.mul (φ.property.1.continuous.comp continuous_snd)
  obtain ⟨C, hC⟩ := ((hK.prod hJ).image hF.norm).bddAbove
  have hBound : Integrable (J.indicator fun _ : Phase => max C 0) volume := by
    rw [integrable_indicator_iff hJ.measurableSet]
    exact (integrable_const_iff).2 (Or.inr (isFiniteMeasure_restrict.2
      (hJ.measure_lt_top (μ := volume)).ne))
  refine (hk.norm.mul_prod hBound).mono' ((hk.aestronglyMeasurable.comp_fst).mul
    hF.aestronglyMeasurable) ?_
  have hFirst : ∀ᵐ z ∂(μ.restrict A).prod (volume : Measure Phase), z.1 ∈ A :=
    (Measure.quasiMeasurePreserving_fst (μ := μ.restrict A) (ν := volume)).ae
      (ae_restrict_mem hA)
  filter_upwards [hFirst] with z hz
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases h : z.2 ∈ J
  · rw [indicator_of_mem h]
    exact (hC ⟨z, ⟨hAK hz, h⟩, rfl⟩).trans (le_max_left _ _)
  · rw [indicator_of_notMem h]
    simp only [image_eq_zero_of_notMem_tsupport h, mul_zero, norm_zero, le_refl]

/-- Move the integration in relative velocity and angle between the spatial integral and the
test-velocity integral: `∫_y ∫_z F = ∫_x ∫_y ∫_v F`. -/
theorem integral_phase_prod_interchange {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SFinite μ] {F : Y × Phase → ℝ}
    (hF : Integrable F (μ.prod volume)) :
    (∫ y, ∫ z : Phase, F (y, z) ∂volume ∂μ) =
      ∫ x : V, ∫ y, ∫ v : V, F (y, (x, v)) ∂volume ∂μ := by
  let ν : Measure V := volume
  let e : V × (V × Y) ≃ᵐ Y × Phase :=
    MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e (ν.prod (ν.prod μ)) (μ.prod volume) :=
    (Measure.measurePreserving_swap (μ := ν.prod ν) (ν := μ)).comp
      ((measurePreserving_prodAssoc ν ν μ).symm MeasurableEquiv.prodAssoc)
  have h := he.integrable_comp_of_integrable hF
  calc
    _ = ∫ q, F q ∂μ.prod volume := (integral_prod _ hF).symm
    _ = ∫ q, F (e q) ∂ν.prod (ν.prod μ) := (he.integral_comp' F).symm
    _ = ∫ x, ∫ q, F (e (x, q)) ∂ν.prod μ ∂ν := integral_prod _ h
    _ = _ := by
      apply integral_congr_ae
      exact h.prod_right_ae.mono fun x hx => integral_prod_symm _ hx

/-- For the interchanged order of integration, the velocity integral `∫_v F(y, (x, v))` is
integrable in the pair `(x, y)` of remaining variables. -/
theorem integrable_phase_prod_interchange {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SFinite μ] {F : Y × Phase → ℝ}
    (hF : Integrable F (μ.prod volume)) :
    Integrable (fun q : V × Y => ∫ v : V, F (q.2, (q.1, v)))
      ((volume : Measure V).prod μ) := by
  let ν : Measure V := volume
  let e : (V × Y) × V ≃ᵐ Y × Phase :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl V) |>.trans
      MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e ((ν.prod μ).prod ν) (μ.prod volume) :=
    (measurePreserving_prodAssoc μ ν ν).comp
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id ν))
  exact (he.integrable_comp_of_integrable hF).integral_prod_left

end KineticTheory.Boltzmann.AMUXY.JFA
