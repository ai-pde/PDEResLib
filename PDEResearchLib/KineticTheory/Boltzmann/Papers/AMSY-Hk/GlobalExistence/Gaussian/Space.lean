import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.GaussianDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.YSpace

/-! # Gaussian phase space with two spatial derivatives -/

open MeasureTheory Set
open scoped ENNReal Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The Gaussian phase space in dimension three. -/
local notation "G" => GaussianPhaseSpace 3
/-- The Gaussian velocity space in dimension three. -/
local notation "V" => GaussianVelocitySpace 3
/-- A spatial derivative index of order zero, one, or two. -/
local notation "D" => SpatialDerivative
/-- Local notation for `PiLp 2 (fun _ : SpatialDerivative => GaussianPhaseSpace 3)`. -/
local notation "Components" => PiLp 2 (fun _ : SpatialDerivative => GaussianPhaseSpace 3)

/-- The spatial Fourier coefficient at mode `n` of the selected Gaussian component. -/
private def gaussianCoeff (a : D) (n : Fin 3 → ℤ) : Components →L[ℂ] V :=
  (torusModeCoeff V n).comp (PiLp.proj 2 (𝕜 := ℂ) (fun _ : D => G) a)

/-- The closed Fourier relations specifying the first and second spatial derivatives. -/
def gaussianSpatialSubmodule : Submodule ℂ Components :=
  ⨅ (a : D) (n : Fin 3 → ℤ),
    (gaussianCoeff a n - a.symbol n • gaussianCoeff none n).ker

/-- `x` belongs to `gaussianSpatialSubmodule` if and only if for every `a n`, `torusModeCoeff V n
(x a)` equals `a.symbol n • torusModeCoeff V n (x none)`. -/
theorem mem_gaussianSpatialSubmodule (x : Components) :
    x ∈ gaussianSpatialSubmodule ↔ ∀ a n,
      torusModeCoeff V n (x a) = a.symbol n • torusModeCoeff V n (x none) := by
  simp only [gaussianSpatialSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ a n, torusModeCoeff V n (x a) - a.symbol n • torusModeCoeff V n (x none) = 0)
    ↔ _
  simp only [sub_eq_zero]

/-- Gaussian velocity space with the same two spatial derivatives as the polynomial energy. -/
abbrev GaussianSpatialSpace := ↥gaussianSpatialSubmodule

/-! The instances of the Gaussian spatial space are declared once, by name, so that instance
search does not rebuild them through the submodule and `PiLp` structure at every use. -/

instance GaussianSpatialSpace.instNormedAddCommGroup : NormedAddCommGroup GaussianSpatialSpace :=
  Submodule.normedAddCommGroup _

instance GaussianSpatialSpace.instInnerProductSpace : InnerProductSpace ℂ GaussianSpatialSpace :=
  Submodule.innerProductSpace _

instance GaussianSpatialSpace.instNormedSpace : NormedSpace ℂ GaussianSpatialSpace :=
  GaussianSpatialSpace.instInnerProductSpace.toNormedSpace

instance GaussianSpatialSpace.instModule : Module ℂ GaussianSpatialSpace :=
  GaussianSpatialSpace.instNormedSpace.toModule

instance GaussianSpatialSpace.instAddCommGroup : AddCommGroup GaussianSpatialSpace :=
  GaussianSpatialSpace.instNormedAddCommGroup.toAddCommGroup

instance GaussianSpatialSpace.instNorm : Norm GaussianSpatialSpace :=
  GaussianSpatialSpace.instNormedAddCommGroup.toNorm

instance GaussianSpatialSpace.instSeminormedAddCommGroup :
    SeminormedAddCommGroup GaussianSpatialSpace :=
  GaussianSpatialSpace.instNormedAddCommGroup.toSeminormedAddCommGroup

instance GaussianSpatialSpace.instAddCommMonoid : AddCommMonoid GaussianSpatialSpace :=
  GaussianSpatialSpace.instAddCommGroup.toAddCommMonoid

instance GaussianSpatialSpace.instSub : Sub GaussianSpatialSpace :=
  GaussianSpatialSpace.instAddCommGroup.toSub

instance GaussianSpatialSpace.instNeg : Neg GaussianSpatialSpace :=
  GaussianSpatialSpace.instAddCommGroup.toNeg

instance GaussianSpatialSpace.instSMul : SMul ℂ GaussianSpatialSpace :=
  GaussianSpatialSpace.instModule.toSMul

instance GaussianSpatialSpace.instInner : Inner ℂ GaussianSpatialSpace :=
  GaussianSpatialSpace.instInnerProductSpace.toInner

instance GaussianSpatialSpace.instNormedSpaceReal : NormedSpace ℝ GaussianSpatialSpace :=
  NormedSpace.complexToReal

instance GaussianSpatialSpace.instModuleReal : Module ℝ GaussianSpatialSpace :=
  GaussianSpatialSpace.instNormedSpaceReal.toModule

instance GaussianSpatialSpace.instSMulReal : SMul ℝ GaussianSpatialSpace :=
  GaussianSpatialSpace.instModuleReal.toSMul

instance GaussianSpatialSpace.instIsScalarTower : IsScalarTower ℝ ℂ GaussianSpatialSpace :=
  inferInstance

private theorem isClosed_gaussianSpatialSubmodule :
    IsClosed (gaussianSpatialSubmodule : Set Components) := by
  unfold gaussianSpatialSubmodule
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun a => isClosed_iInter fun n =>
    (gaussianCoeff a n - a.symbol n • gaussianCoeff none n).isClosed_ker

/-- `GaussianSpatialSpace` is complete. -/
instance instCompleteGaussianSpatialSpace : CompleteSpace GaussianSpatialSpace :=
  isClosed_gaussianSpatialSubmodule.completeSpace_coe

/-- The Gaussian derivative of order `a.order` in the closed Fourier graph. -/
def GaussianSpatialSpace.derivative (a : D) : GaussianSpatialSpace →L[ℂ] G :=
  (PiLp.proj 2 (𝕜 := ℂ) (fun _ : D => G) a).comp gaussianSpatialSubmodule.subtypeL

theorem GaussianSpatialSpace.coeff_derivative (x : GaussianSpatialSpace)
    (a : D) (n : Fin 3 → ℤ) :
    torusModeCoeff V n (x.derivative a) =
      a.symbol n • torusModeCoeff V n (x.derivative none) :=
  (mem_gaussianSpatialSubmodule x.val).mp x.property a n

/-- Strong continuity in the Gaussian graph is componentwise continuity. -/
theorem GaussianSpatialSpace.continuousOn_of_derivative
    {f : ℝ → GaussianSpatialSpace} {U : Set ℝ}
    (h : ∀ a : D, ContinuousOn (fun t => (f t).derivative a) U) :
    ContinuousOn f U := by
  have hPi : ContinuousOn (fun t (a : D) => (f t).derivative a) U :=
    continuousOn_pi.mpr h
  have hL : ContinuousOn (fun t => (f t).val) U :=
    (PiLp.continuous_toLp 2 (fun _ : D => G)).comp_continuousOn hPi
  exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hL

/-- The squared norm of `x` expands as the sum `∑ a : D, ‖x.component a‖ ^ 2`. -/
theorem GaussianSpatialSpace.norm_sq_eq (x : GaussianSpatialSpace) :
    ‖x‖ ^ 2 = ∑ a : D, ‖x.derivative a‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ x.val

set_option maxHeartbeats 500000 in
/-- A Fourier-diagonal Gaussian phase operator acts on every spatial derivative. -/
def GaussianSpatialSpace.lift (A : G →L[ℂ] G)
    (B : (Fin 3 → ℤ) → V →L[ℂ] V)
    (hB : ∀ n x, torusModeCoeff V n (A x) = B n (torusModeCoeff V n x)) :
    GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace := by
  let L : GaussianSpatialSpace →L[ℂ] Components :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : D => G)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun a : D => A.comp (derivative a))
  exact L.codRestrict gaussianSpatialSubmodule fun x =>
    (mem_gaussianSpatialSubmodule _).2 fun a n => by
      change torusModeCoeff V n (A (x.val a)) =
        a.symbol n • torusModeCoeff V n (A (x.val none))
      rw [hB n (x.val a), hB n (x.val none)]
      exact (congrArg (B n) ((mem_gaussianSpatialSubmodule x.val).1 x.property a n)).trans
        (map_smul (B n) _ _)

@[simp] theorem GaussianSpatialSpace.derivative_lift (A : G →L[ℂ] G)
    (B : (Fin 3 → ℤ) → V →L[ℂ] V)
    (hB : ∀ n x, torusModeCoeff V n (A x) = B n (torusModeCoeff V n x))
    (a : D) (x : GaussianSpatialSpace) :
    (lift A B hB x).derivative a = A (x.derivative a) := rfl

theorem GaussianSpatialSpace.norm_lift_le (A : G →L[ℂ] G)
    (B : (Fin 3 → ℤ) → V →L[ℂ] V)
    (hB : ∀ n x, torusModeCoeff V n (A x) = B n (torusModeCoeff V n x)) :
    ‖lift A B hB‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    ‖lift A B hB x‖ ^ 2 = ∑ a : D, ‖(lift A B hB x).derivative a‖ ^ 2 := norm_sq_eq _
    _ ≤ ∑ a : D, ‖A‖ ^ 2 * ‖x.derivative a‖ ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      have ha : ‖(lift A B hB x).derivative a‖ ≤ ‖A‖ * ‖x.derivative a‖ :=
        (congrArg norm (derivative_lift A B hB a x)).le.trans (A.le_opNorm (x.derivative a))
      exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans_eq (mul_pow _ _ 2)
    _ = (‖A‖ * ‖x‖) ^ 2 :=
      (Finset.mul_sum ..).symm.trans
        ((congrArg (‖A‖ ^ 2 * ·) (norm_sq_eq x).symm).trans (mul_pow _ _ 2).symm)

end KineticTheory.Boltzmann.AMSY
