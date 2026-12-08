import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroTensor

/-! # Tensor convergence of the energy and collision coordinates

The macroscopic part `P g = ∑ᵢ cᵢ(x) ψᵢ(v)` is a finite sum of tensors of a spatial coefficient and
a Gaussian velocity profile (the basis (6.2) on p. 990). This file provides the tensor
`c ⊗ v ∈ L²(μ × ν)` of a scalar `L²` function and a vector-valued `L²` function. It applies both to
the energy coordinate and to the vector of collision increments. It is jointly continuous, which
lets approximations of the coefficients and of the profiles pass to the tensor.

## Main definitions and results

* `macroTensorLp`: `(c, v) ↦ (z ↦ c(z.1) • v(z.2))`.
* `continuous_macroTensorLp`, `macroTensorLp_ae`.
-/

open Filter MeasureTheory MeasureTheory.Measure PDEResLib TimeDependent
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite ν] [IsSeparable ν]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]

/-- The spatial tensor `c(x) • v(y)` in `L²(μ × ν)`. It is used for the scalar energy coordinate and
the vector collision coordinate of a Gaussian profile. -/
def macroTensorLp (q : Lp ℝ 2 μ) (v : Lp E 2 ν) : Lp E 2 (μ.prod ν) :=
  lpUncurry ℝ ENNReal.ofNat_ne_top ((ContinuousLinearMap.toSpanSingleton ℝ v).compLp q)

/-- The tensor map is jointly continuous on `L²(μ) × L²(ν; E)`. -/
theorem continuous_macroTensorLp :
    Continuous (fun w : Lp ℝ 2 μ × Lp E 2 ν => macroTensorLp w.1 w.2) := by
  let B : Lp E 2 ν →L[ℝ] ℝ →L[ℝ] Lp E 2 ν :=
    ContinuousLinearMap.toSpanSingletonCLE.toContinuousLinearMap
  have he : Continuous (fun w : Lp ℝ 2 μ × Lp E 2 ν =>
      (B.compLpL₂ 2 μ w.2) w.1) := (B.compLpL₂ 2 μ).continuous.comp continuous_snd
        |>.clm_apply continuous_fst
  exact (lpUncurry (E := E) (p := 2) ℝ ENNReal.ofNat_ne_top).continuous.comp he

/-- `macroTensorLp c v` is a.e. equal to `z ↦ c(z.1) • v(z.2)`. -/
theorem macroTensorLp_ae [SFinite μ] [MeasurableSpace E] [BorelSpace E]
    (q : Lp ℝ 2 μ) (v : Lp E 2 ν) :
    ⇑(macroTensorLp q v) =ᵐ[μ.prod ν] fun z => q z.1 • v z.2 := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  let f := L.compLp q
  change ⇑(lpUncurry ℝ ENNReal.ofNat_ne_top f) =ᵐ[μ.prod ν] _
  have hμ : Measurable (fun z : X × Y => q z.1 • v z.2) :=
    ((Lp.stronglyMeasurable q).measurable.comp measurable_fst).smul
      ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  apply (ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable hμ)).2
  filter_upwards [lpUncurry_apply_ae ℝ ENNReal.ofNat_ne_top f,
    ContinuousLinearMap.coeFn_compLp L q] with x hx hq
  have hv : (f x : Y → E) =ᵐ[ν] fun y => q x • v y := by
    change f x = L (q x) at hq
    rw [hq, ContinuousLinearMap.toSpanSingleton_apply]
    exact Lp.coeFn_smul (q x) v
  exact hx.trans hv

end KineticTheory.Boltzmann.AMUXY.JFA
