import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The mean value inequality on a segment with endpoint continuity only

Mathlib's convex-set mean value inequalities (`Convex.norm_image_sub_le_of_norm_fderiv_le`,
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`) need differentiability at every point of the
convex set, endpoints included. The segment form below only asks for continuity on the closed
segment and a Fréchet derivative on the open segment, with an arbitrary comparison map `A`.

Adapted from the reference snapshot `PDE/Background/FunctionalAnalysis/MeanValueInequality.lean`.
-/

/-! ## L109: Mean value inequalities on segments -/

namespace Library

section
open Set

namespace MeanValue

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

end MeanValue

end

end Library

namespace Library

section
open Set

namespace MeanValue

/-- [tbnode: ref:1666a930b22d06c251bcaa03] **Fundamental theorem of calculus along a segment**:
let `U` be open in a real normed space `E`, `v : E → ℝ` of class `C¹` on `U`, and `x, y` with
`x + t(y − x) ∈ U` for every `t ∈ [0, 1]`. Then `∫₀¹ Dv(x + t(y − x))(y − x) dt = v(y) − v(x)`.

Reference: `SegmentFTC.integral_segment_eq_sub`
(`PDE/Background/CalculusMeasureTheory/SegmentFTCConvex.lean`, lines 69–78). -/
theorem integral_fderiv_segment_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {v : E → ℝ} (hv : ContDiffOn ℝ 1 v U) {x y : E}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    ∫ t in (0 : ℝ)..1, fderiv ℝ v (x + t • (y - x)) (y - x) = v y - v x := by
  have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
  have hdiff : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => v (x + s • (y - x)))
      (fderiv ℝ v (x + s • (y - x)) (y - x)) s := fun s hs =>
    ((hv.differentiableOn one_ne_zero _ (hseg s hs)).differentiableAt
      (hU.mem_nhds (hseg s hs))).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hcont : ContinuousOn (fun s : ℝ => fderiv ℝ v (x + s • (y - x)) (y - x)) (Icc 0 1) := by
    have hf : ContinuousOn (fderiv ℝ v) U := hv.continuousOn_fderiv_of_isOpen hU le_rfl
    exact ((hf.comp (Continuous.continuousOn (by fun_prop)) (fun s hs => hseg s hs)).clm_apply
      continuousOn_const)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => v (x + s • (y - x)))
    (fun s hs => hdiff s (by rwa [uIcc_of_le zero_le_one] at hs))
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  simpa using h

end MeanValue

end

end Library

namespace Library

namespace MeanValue

end MeanValue

section
open Set Filter Topology

namespace MeanValue

end MeanValue

end

end Library

namespace Library

section
open Set Filter Topology

namespace MeanValue

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
  [IsScalarTower ℝ 𝕜 X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
  [IsScalarTower ℝ 𝕜 Y]

end MeanValue

end

end Library

namespace Library

section
open Set

end

end Library

namespace Library

section
open Set Filter Topology

namespace MeanValue

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
  [IsScalarTower ℝ 𝕜 X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
  [IsScalarTower ℝ 𝕜 Y]

end MeanValue

end

end Library

namespace Library

section
open Set intervalIntegral

namespace MeanValue

end MeanValue

end

end Library

namespace Library

open Set

end Library
