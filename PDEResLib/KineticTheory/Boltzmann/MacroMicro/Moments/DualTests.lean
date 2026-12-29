import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Moments.TransportExpansion

/-! # Gaussian tests extracting the macroscopic transport coefficients -/

open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

local notation "S" => 𝓢(Vel 3, ℝ)
local notation "L" => Lp ℝ 2 (volume : Measure (Vel 3))
local notation "J" => MacroMomentIdx

/-- The moment functions as elements of `L²`. -/
private def macroMomentLp (j : J) : L := (macroMomentSchwartz j).toLp 2 volume

/-- The map from Schwartz functions to `L²` is injective. -/
private theorem schwartzToLp_injective :
    Function.Injective (SchwartzMap.toLpCLM ℝ ℝ 2 volume : S →L[ℝ] L) := by
  intro f g he
  change f.toLp 2 volume = g.toLp 2 volume at he
  have hf := f.coeFn_toLp two_ne_zero volume
  have hg := g.coeFn_toLp two_ne_zero volume
  have hfg : (f : Vel 3 → ℝ) =ᵐ[volume] g := hf.symm.trans (he ▸ hg)
  exact DFunLike.coe_injective (Measure.eq_of_ae_eq hfg f.continuous g.continuous)

/-- The moment functions are linearly independent in `L²`. -/
private theorem linearIndependent_macroMomentLp : LinearIndependent ℝ macroMomentLp :=
  linearIndependent_macroMomentSchwartz.map'
    (SchwartzMap.toLpCLM ℝ ℝ 2 volume : S →L[ℝ] L).toLinearMap
    (LinearMap.ker_eq_bot.mpr schwartzToLp_injective)

/-- The Gram matrix of the moment functions. -/
private def macroMomentGram : Matrix J J ℝ := Matrix.gram ℝ macroMomentLp

/-- The Gram matrix of the moment functions is invertible. -/
private theorem macroMomentGram_det_unit : IsUnit macroMomentGram.det :=
  isUnit_iff_ne_zero.mpr
    (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr linearIndependent_macroMomentLp)

/-- The Gaussian moment dual in (6.2) is a finite linear combination of
the same Schwartz velocity polynomials. -/
def macroMomentDual (i : J) : S :=
  ∑ j, (macroMomentGram⁻¹) j i • macroMomentSchwartz j

/-- The coefficients of the dual tests are those of a finite change
of basis in the Gaussian moment span. -/
theorem exists_macroMomentDual_eq_sum (i : J) :
    ∃ c : J → ℝ, macroMomentDual i = ∑ j, c j • macroMomentSchwartz j :=
  ⟨fun j ↦ (macroMomentGram⁻¹) j i, rfl⟩

/-- The dual moment functions are combinations of the moment functions with the inverse Gram matrix.
-/
private theorem macroMomentDual_toLp (i : J) :
    (macroMomentDual i).toLp 2 volume = ∑ j, (macroMomentGram⁻¹) j i • macroMomentLp j := by
  change (SchwartzMap.toLpCLM ℝ ℝ 2 volume : S →L[ℝ] L) (∑ j, _) = _
  rw [map_sum]
  simp only [map_smul]
  rfl

/-- The tested Gaussian basis extracts exactly one moment coefficient. -/
theorem inner_macroMoment_macroMomentDual (i j : J) :
    ⟪(macroMomentSchwartz i).toLp 2 volume, (macroMomentDual j).toLp 2 volume⟫ =
      if i = j then 1 else 0 := by
  rw [macroMomentDual_toLp, inner_sum]
  simp only [real_inner_smul_right]
  have h := congrArg (fun M : Matrix J J ℝ ↦ M i j) (Matrix.mul_nonsing_inv macroMomentGram
    macroMomentGram_det_unit)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]; rfl

/-- Testing the velocity transport polynomial with the moment dual
extracts the corresponding left-hand side in (6.3). -/
theorem integral_macroTransport_mul_dual (dt : MacroCoefficients) (dx : Fin 3 → MacroCoefficients)
    (i : J) :
    (∫ v, (dt.field v + ∑ j, v j * (dx j).field v) * macroMomentDual i v) =
      macroTransportMomentCoefficients dt dx i := by
  let f : S := ∑ j, macroTransportMomentCoefficients dt dx j • macroMomentSchwartz j
  have hf (v : Vel 3) : f v = dt.field v + ∑ j, v j * (dx j).field v := by
    simpa only [f, sum_apply, smul_apply, smul_eq_mul] using (macroTransport_field_eq_sum dt dx
      v).symm
  simp_rw [← hf]
  have he :
      ⟪f.toLp 2 volume, (macroMomentDual i).toLp 2 volume⟫ =
        ∫ v, f v * macroMomentDual i v := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [f.coeFn_toLp two_ne_zero volume,
      (macroMomentDual i).coeFn_toLp two_ne_zero volume] with v hv hw
    rw [hv, hw, Real.inner_apply, mul_comm]
  rw [← he]
  change ⟪(SchwartzMap.toLpCLM ℝ ℝ 2 volume : S →L[ℝ] L) f, _⟫ = _
  simp only [f, map_sum, map_smul, sum_inner, real_inner_smul_left, SchwartzMap.toLpCLM_apply,
    inner_macroMoment_macroMomentDual, mul_ite, mul_one, mul_zero]
  simp

end KineticTheory.Boltzmann
