import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# Weighted `Lᵖ` norms and the unitary map `L²(w μ) ≅ L²(μ)`, `f ↦ √w f`

For a measure `μ` and an a.e.-measurable weight `w ≥ 0`, write `w μ` for
`μ.withDensity (fun x => ENNReal.ofReal (w x))`. Multiplication by `w^{1/p}` turns `Lᵖ(w μ)` norms
into `Lᵖ(μ)` norms, and for `p = 2` and `w > 0` a.e., multiplication by `√w` is a linear isometric
equivalence `L²(w μ; E) ≃ L²(μ; E)` with inverse multiplication by `1/√w` (`E` a normed space over
`𝕜 = ℝ` or `ℂ`).

## Main definitions

* `PDEResLib.sqrtWeightIso 𝕜 E μ hw hpos : L²(w μ; E) ≃ₗᵢ[𝕜] L²(μ; E)`, `f ↦ √w f`.

## Main results

* `PDEResLib.eLpNorm_sqrt_smul`: `‖√w g‖_{L²(μ)} = ‖g‖_{L²(w μ)}` for every `g`, the case `p = 2`
  of `PDEResLib.eLpNorm_rpow_smul` (`Sobolev/Basic/Lp.lean`).
* `PDEResLib.memLp_sqrt_smul`, `PDEResLib.memLp_inv_sqrt_smul`: the two multiplications between
  `L²(w μ)` and `L²(μ)`.
* `PDEResLib.sqrtWeightIso_apply_ae`, `PDEResLib.sqrtWeightIso_symm_apply_ae`: the pointwise
  formulas.

The weight only needs to be a.e.-measurable, and a.e. positive for the isometric equivalence.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {𝕜 E : Type*} {α : Type*} [MeasurableSpace α] {μ : Measure α} {w : α → ℝ}

/-- `μ ≪ w μ` for an a.e.-measurable, a.e. positive weight `w`. -/
theorem absolutelyContinuous_withDensity_ofReal (hw : AEMeasurable w μ)
    (hpos : ∀ᵐ x ∂μ, 0 < w x) :
    μ ≪ μ.withDensity fun x => ENNReal.ofReal (w x) :=
  withDensity_absolutelyContinuous' hw.ennreal_ofReal (hpos.mono fun x hx => by simpa using hx)

/-- `‖√w g‖_{L²(μ)} = ‖g‖_{L²(w μ)}` for an a.e.-measurable weight `w ≥ 0` and every `g`. -/
theorem eLpNorm_sqrt_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hw : AEMeasurable w μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ w x) (g : α → E) :
    eLpNormWithoutMeasurability (fun x => √(w x) • g x) 2 μ =
      eLpNormWithoutMeasurability g 2 (μ.withDensity fun x => ENNReal.ofReal (w x)) := by
  rw [← eLpNorm_rpow_smul hw hnn two_ne_zero ENNReal.ofNat_ne_top g]
  congr 1
  funext x
  rw [Real.sqrt_eq_rpow]
  norm_num

variable [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [IsScalarTower ℝ 𝕜 E]

omit [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] in
/-- Multiplication by `√w` maps `L²(w μ)` to `L²(μ)`. -/
theorem memLp_sqrt_smul (hw : AEMeasurable w μ) (hpos : ∀ᵐ x ∂μ, 0 < w x) {g : α → E}
    (hg : MemLp g 2 (μ.withDensity fun x => ENNReal.ofReal (w x))) :
    MemLp (fun x => √(w x) • g x) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => √(w x) • g x) μ :=
    hw.sqrt.aestronglyMeasurable.smul
      (hg.aestronglyMeasurable.mono_ac (absolutelyContinuous_withDensity_ofReal hw hpos))
  rw [memLp_iff, ← eLpNormWithoutMeasurability_eq hm,
    eLpNorm_sqrt_smul hw (hpos.mono fun x hx => hx.le),
    eLpNormWithoutMeasurability_eq hg.aestronglyMeasurable]
  exact hg.eLpNorm_lt_top

omit [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] in
/-- Multiplication by `1/√w` maps `L²(μ)` to `L²(w μ)`. -/
theorem memLp_inv_sqrt_smul (hw : AEMeasurable w μ) (hpos : ∀ᵐ x ∂μ, 0 < w x) {g : α → E}
    (hg : MemLp g 2 μ) :
    MemLp (fun x => (√(w x))⁻¹ • g x) 2 (μ.withDensity fun x => ENNReal.ofReal (w x)) := by
  have hm : AEStronglyMeasurable (fun x => (√(w x))⁻¹ • g x) μ :=
    hw.sqrt.inv.aestronglyMeasurable.smul hg.aestronglyMeasurable
  rw [memLp_iff, ← eLpNormWithoutMeasurability_eq (hm.mono_ac (withDensity_absolutelyContinuous μ _)),
    ← eLpNorm_sqrt_smul hw (hpos.mono fun x hx => hx.le)]
  have hm' : AEStronglyMeasurable (fun x => √(w x) • ((√(w x))⁻¹ • g x)) μ :=
    hw.sqrt.aestronglyMeasurable.smul hm
  rw [eLpNormWithoutMeasurability_eq hm']
  refine (eLpNorm_congr_ae (hpos.mono fun x hx => ?_)).trans_lt hg.eLpNorm_lt_top
  rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hx).ne', one_smul]

variable (𝕜 E μ) in
/-- The unitary map `f ↦ √w f : L²(w μ; E) → L²(μ; E)`, for an a.e.-measurable, a.e. positive
weight `w`. -/
def sqrtWeightIso (hw : AEMeasurable w μ) (hpos : ∀ᵐ x ∂μ, 0 < w x) :
    Lp E 2 (μ.withDensity fun x => ENNReal.ofReal (w x)) ≃ₗᵢ[𝕜] Lp E 2 μ where
  toFun f := (memLp_sqrt_smul hw hpos (Lp.memLp f)).toLp _
  invFun g := (memLp_inv_sqrt_smul hw hpos (Lp.memLp g)).toLp _
  map_add' f g := by
    have hac := absolutelyContinuous_withDensity_ofReal hw hpos
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_sqrt_smul hw hpos (Lp.memLp (f + g))),
      MemLp.coeFn_toLp (memLp_sqrt_smul hw hpos (Lp.memLp f)),
      MemLp.coeFn_toLp (memLp_sqrt_smul hw hpos (Lp.memLp g)),
      Lp.coeFn_add (MemLp.toLp _ (memLp_sqrt_smul hw hpos (Lp.memLp f)))
        (MemLp.toLp _ (memLp_sqrt_smul hw hpos (Lp.memLp g))),
      hac.ae_le (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, smul_add]
  map_smul' c f := by
    have hac := absolutelyContinuous_withDensity_ofReal hw hpos
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_sqrt_smul hw hpos (Lp.memLp (c • f))),
      MemLp.coeFn_toLp (memLp_sqrt_smul hw hpos (Lp.memLp f)),
      Lp.coeFn_smul c (MemLp.toLp _ (memLp_sqrt_smul hw hpos (Lp.memLp f))),
      hac.ae_le (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_comm]
  left_inv f := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_inv_sqrt_smul hw hpos (Lp.memLp
      ((memLp_sqrt_smul hw hpos (Lp.memLp f)).toLp _))),
      (withDensity_absolutelyContinuous μ _).ae_le
        (MemLp.coeFn_toLp (memLp_sqrt_smul hw hpos (Lp.memLp f))),
      (withDensity_absolutelyContinuous μ _).ae_le hpos] with x h1 h2 h3
    rw [h1, h2, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 h3).ne', one_smul]
  right_inv g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_sqrt_smul hw hpos (Lp.memLp
      ((memLp_inv_sqrt_smul hw hpos (Lp.memLp g)).toLp _))),
      (absolutelyContinuous_withDensity_ofReal hw hpos).ae_le
        (MemLp.coeFn_toLp (memLp_inv_sqrt_smul hw hpos (Lp.memLp g))), hpos] with x h1 h2 h3
    rw [h1, h2, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h3).ne', one_smul]
  norm_map' f := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hm := (memLp_sqrt_smul hw hpos (Lp.memLp f)).aestronglyMeasurable
    rw [Lp.norm_toLp, ← eLpNormWithoutMeasurability_eq hm,
      eLpNorm_sqrt_smul hw (hpos.mono fun x hx => hx.le),
      eLpNormWithoutMeasurability_eq (Lp.memLp f).aestronglyMeasurable, Lp.norm_def]

/-- `sqrtWeightIso` is multiplication by `√w`. -/
theorem sqrtWeightIso_apply_ae (hw : AEMeasurable w μ) (hpos : ∀ᵐ x ∂μ, 0 < w x)
    (f : Lp E 2 (μ.withDensity fun x => ENNReal.ofReal (w x))) :
    (sqrtWeightIso 𝕜 E μ hw hpos f : α → E) =ᵐ[μ] fun x => √(w x) • f x :=
  (memLp_sqrt_smul hw hpos (Lp.memLp f)).coeFn_toLp

/-- The inverse of `sqrtWeightIso` is multiplication by `1/√w`. -/
theorem sqrtWeightIso_symm_apply_ae (hw : AEMeasurable w μ) (hpos : ∀ᵐ x ∂μ, 0 < w x)
    (g : Lp E 2 μ) :
    ((sqrtWeightIso 𝕜 E μ hw hpos).symm g : α → E)
      =ᵐ[μ.withDensity fun x => ENNReal.ofReal (w x)] fun x => (√(w x))⁻¹ • g x :=
  (memLp_inv_sqrt_smul hw hpos (Lp.memLp g)).coeFn_toLp

end PDEResLib
