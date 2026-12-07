import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianSpace

/-! # Gaussian semigroup and decay in the two-derivative norm -/

open Set
open scoped Topology NNReal

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The Gaussian phase space in dimension three. -/
local notation "G" => GaussianPhaseSpace 3
/-- The Gaussian velocity space in dimension three. -/
local notation "V" => GaussianVelocitySpace 3
/-- The spatial Gaussian Hilbert space. -/
local notation "G₂" => GaussianSpatialSpace

/-- If `∀ a, x.component a = y.component a`, then `x` equals `y`. -/
private theorem gaussianSpatial_ext {x y : G₂}
    (h : ∀ a, x.component a = y.component a) : x = y :=
  Subtype.ext (PiLp.ext h)

/-- The spatial Gaussian operator acting on each Fourier mode by its contraction semigroup at time
`max t 0`. -/
private irreducible_def gaussianSpatialOp (S : (Fin 3 → ℤ) → C0Semigroup ℂ V)
    (hS : ∀ n, (S n).IsBound 1 0) (t : ℝ) : G₂ →L[ℂ] G₂ :=
  GaussianSpatialSpace.lift (phaseSemigroup S hS (max t 0))
    (fun n => S n (max t 0)) fun n x =>
      torusModeCoeff_phaseSemigroup S hS (le_max_right _ _) x n

/-- If `∀ n, (S n).IsBound 1 0` and `0 ≤ t`, then `(gaussianSpatialOp S hS t x).component a`
equals `phaseSemigroup S hS t (x.component a)`. -/
private theorem gaussianSpatialOp_component
    (S : (Fin 3 → ℤ) → C0Semigroup ℂ V) (hS : ∀ n, (S n).IsBound 1 0)
    {t : ℝ} (ht : 0 ≤ t) (x : G₂) (a : SpatialDerivative) :
    (gaussianSpatialOp S hS t x).component a = phaseSemigroup S hS t (x.component a) := by
  have h := congrArg (fun A : G₂ →L[ℂ] G₂ => (A x).component a)
    (gaussianSpatialOp_def S hS t)
  exact h.trans ((GaussianSpatialSpace.component_lift (phaseSemigroup S hS (max t 0))
    (fun n => S n (max t 0)) (fun n y =>
      torusModeCoeff_phaseSemigroup S hS (le_max_right _ _) y n) a x).trans
    (congrArg (fun r => phaseSemigroup S hS r (x.component a)) (max_eq_left ht)))

/-- If `∀ n, (S n).IsBound 1 0`, then `fun t => gaussianSpatialOp S hS t x` is continuous on `Ici
0`. -/
private theorem continuousOn_gaussianSpatialOp
    (S : (Fin 3 → ℤ) → C0Semigroup ℂ V) (hS : ∀ n, (S n).IsBound 1 0) (x : G₂) :
    ContinuousOn (fun t => gaussianSpatialOp S hS t x) (Ici 0) :=
  GaussianSpatialSpace.continuousOn_of_component fun a =>
    ((phaseSemigroup S hS).continuousOn_apply (x.component a)).congr
      fun t ht => gaussianSpatialOp_component S hS ht x a

/-- If `∀ n, (S n).IsBound 1 0`, then `gaussianSpatialOp S hS 0` equals one. -/
private theorem gaussianSpatialOp_zero
    (S : (Fin 3 → ℤ) → C0Semigroup ℂ V) (hS : ∀ n, (S n).IsBound 1 0) :
    gaussianSpatialOp S hS 0 = 1 :=
  ContinuousLinearMap.ext fun x => gaussianSpatial_ext fun a =>
    (gaussianSpatialOp_component S hS le_rfl x a).trans
      ((phaseSemigroup S hS).map_zero_apply (x.component a))

/-- Assume `∀ n, (S n).IsBound 1 0`, `0 ≤ s`, and `0 ≤ t`. Then `gaussianSpatialOp S hS (s + t)`
equals `gaussianSpatialOp S hS s * gaussianSpatialOp S hS t`. -/
private theorem gaussianSpatialOp_add
    (S : (Fin 3 → ℤ) → C0Semigroup ℂ V) (hS : ∀ n, (S n).IsBound 1 0)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    gaussianSpatialOp S hS (s + t) = gaussianSpatialOp S hS s * gaussianSpatialOp S hS t := by
  apply ContinuousLinearMap.ext
  intro x
  apply gaussianSpatial_ext
  intro a
  change (gaussianSpatialOp S hS (s + t) x).component a =
    (gaussianSpatialOp S hS s (gaussianSpatialOp S hS t x)).component a
  calc
    _ = phaseSemigroup S hS (s + t) (x.component a) :=
      gaussianSpatialOp_component S hS (add_nonneg hs ht) x a
    _ = phaseSemigroup S hS s (phaseSemigroup S hS t (x.component a)) :=
      (phaseSemigroup S hS).map_add_apply hs ht _
    _ = _ := ((gaussianSpatialOp_component S hS hs (gaussianSpatialOp S hS t x) a).trans
      (congrArg (phaseSemigroup S hS s) (gaussianSpatialOp_component S hS ht x a))).symm

/-- The Gaussian mode semigroups act simultaneously on the spatial derivatives. -/
def gaussianSpatialSemigroup (S : (Fin 3 → ℤ) → C0Semigroup ℂ V)
    (hS : ∀ n, (S n).IsBound 1 0) : C0Semigroup ℂ G₂ where
  toFun := gaussianSpatialOp S hS
  map_zero' := gaussianSpatialOp_zero S hS
  map_add' := gaussianSpatialOp_add S hS
  continuousOn_apply' := continuousOn_gaussianSpatialOp S hS

/-- If `∀ n, (S n).IsBound 1 0` and `0 ≤ t`, then `(gaussianSpatialSemigroup S hS t x).component
a` equals `phaseSemigroup S hS t (x.component a)`. -/
@[simp] theorem gaussianSpatialSemigroup_component
    (S : (Fin 3 → ℤ) → C0Semigroup ℂ V) (hS : ∀ n, (S n).IsBound 1 0)
    {t : ℝ} (ht : 0 ≤ t) (x : G₂) (a : SpatialDerivative) :
    (gaussianSpatialSemigroup S hS t x).component a = phaseSemigroup S hS t (x.component a) :=
  gaussianSpatialOp_component S hS ht x a

/-- The assembled spatial Gaussian semigroup is contractive when its mode semigroups are
contractive. -/
theorem gaussianSpatialSemigroup_isBound
    (S : (Fin 3 → ℤ) → C0Semigroup ℂ V) (hS : ∀ n, (S n).IsBound 1 0) :
    (gaussianSpatialSemigroup S hS).IsBound 1 0 := by
  intro t ht
  change ‖gaussianSpatialOp S hS t‖ ≤ 1 * Real.exp (0 * t)
  have he := congrArg (fun A : G₂ →L[ℂ] G₂ => ‖A‖) (gaussianSpatialOp_def S hS t)
  have hb : ‖phaseSemigroup S hS (max t 0)‖ ≤ 1 * Real.exp (0 * t) := by
    rw [max_eq_left ht]
    exact phaseSemigroup_isBound S hS t ht
  exact he.le.trans ((GaussianSpatialSpace.norm_lift_le (phaseSemigroup S hS (max t 0))
    (fun n => S n (max t 0)) (fun n x =>
      torusModeCoeff_phaseSemigroup S hS (le_max_right _ _) x n)).trans hb)

/-- Assume `∀ n, (S n).IsBound 1 0`, `0 ≤ t`, and `∀ n, (S n).IsBound 1 (-rate)`. Then the norm of
`phaseSemigroup S hS t` is bounded above by the exponential of `-rate * t`. -/
private theorem norm_phaseSemigroup_le_decay
    (S : (Fin 3 → ℤ) → C0Semigroup ℂ V) (hS : ∀ n, (S n).IsBound 1 0)
    {t rate : ℝ} (ht : 0 ≤ t) (h : ∀ n, (S n).IsBound 1 (-rate)) :
    ‖phaseSemigroup S hS t‖ ≤ Real.exp (-rate * t) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun f => ?_
  have hsq : ‖phaseSemigroup S hS t f‖ ^ 2 ≤ (Real.exp (-rate * t) * ‖f‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun n => ?_) (hasSum_sq_norm_torusModeCoeff _)
      ((hasSum_sq_norm_torusModeCoeff f).mul_left (Real.exp (-rate * t) ^ 2))
    rw [torusModeCoeff_phaseSemigroup S hS ht, ← mul_pow]
    have hn := (h n).norm_apply_le ht (torusModeCoeff V n f)
    rw [one_mul] at hn
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- A uniform decay rate for all Gaussian modes lifts to the space
with two spatial derivatives. -/
theorem gaussianSpatialSemigroup_isBound_of_modes
    (S : (Fin 3 → ℤ) → C0Semigroup ℂ V) (hS : ∀ n, (S n).IsBound 1 0) {rate : ℝ}
    (h : ∀ n, (S n).IsBound 1 (-rate)) :
    (gaussianSpatialSemigroup S hS).IsBound 1 (-rate) := by
  intro t ht
  change ‖gaussianSpatialOp S hS t‖ ≤ 1 * Real.exp (-rate * t)
  have he := congrArg (fun A : G₂ →L[ℂ] G₂ => ‖A‖) (gaussianSpatialOp_def S hS t)
  have hb : ‖phaseSemigroup S hS (max t 0)‖ ≤ 1 * Real.exp (-rate * t) := by
    rw [max_eq_left ht, one_mul]
    exact norm_phaseSemigroup_le_decay S hS ht h
  exact he.le.trans ((GaussianSpatialSpace.norm_lift_le (phaseSemigroup S hS (max t 0))
    (fun n => S n (max t 0)) (fun n x =>
      torusModeCoeff_phaseSemigroup S hS (le_max_right _ _) x n)).trans hb)

/-- The Gaussian macroscopic projection acting on the graph of spatial derivatives. -/
def gaussianSpatialMacroProj : G₂ →L[ℂ] G₂ :=
  GaussianSpatialSpace.lift (phaseMacroProj 3)
    (fun n => if n = 0 then macroProjL2 else 0) fun n x => by
      rw [torusModeCoeff_phaseMacroProj]
      by_cases hn : n = 0 <;> simp [hn]

/-- `(gaussianSpatialMacroProj x).component a` equals `phaseMacroProj 3 (x.component a)`. -/
@[simp] theorem gaussianSpatialMacroProj_component (x : G₂) (a : SpatialDerivative) :
    (gaussianSpatialMacroProj x).component a = phaseMacroProj 3 (x.component a) := rfl

/-- A Gaussian-mode estimate with the macroscopic projection removed holds with
the same rate and constant in the two-derivative Gaussian phase norm. -/
theorem norm_gaussianSpatialSemigroup_sub_macro_le
    (S : (Fin 3 → ℤ) → C0Semigroup ℂ V) (hS : ∀ n, (S n).IsBound 1 0)
    {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (h : ‖((1 : G →L[ℂ] G) - phaseMacroProj 3).comp (phaseSemigroup S hS t)‖ ≤ C) :
    ‖((1 : G₂ →L[ℂ] G₂) - gaussianSpatialMacroProj).comp (gaussianSpatialSemigroup S hS t)‖
      ≤ C := by
  let A := ((1 : G →L[ℂ] G) - phaseMacroProj 3).comp (phaseSemigroup S hS t)
  let L := ((1 : G₂ →L[ℂ] G₂) - gaussianSpatialMacroProj).comp (gaussianSpatialSemigroup S hS t)
  have ha (x : G₂) (a : SpatialDerivative) :
      (L x).component a = A (x.component a) := by
    set_option synthInstance.maxHeartbeats 200000 in
    simp only [L, A, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.one_apply,
      map_sub, gaussianSpatialSemigroup_component _ _ ht, gaussianSpatialMacroProj_component]
  refine ContinuousLinearMap.opNorm_le_bound L hC fun x =>
    le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  calc
    ‖L x‖ ^ 2 = ∑ a : SpatialDerivative, ‖(L x).component a‖ ^ 2 :=
      GaussianSpatialSpace.norm_sq_eq _
    _ ≤ ∑ a : SpatialDerivative, C ^ 2 * ‖x.component a‖ ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      have hb : ‖(L x).component a‖ ≤ C * ‖x.component a‖ :=
        (congrArg norm (ha x a)).le.trans (A.le_of_opNorm_le h (x.component a))
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (mul_pow _ _ 2)
    _ = (C * ‖x‖) ^ 2 :=
      (Finset.mul_sum ..).symm.trans
        ((congrArg (C ^ 2 * ·) (GaussianSpatialSpace.norm_sq_eq x).symm).trans
          (mul_pow _ _ 2).symm)

end KineticTheory.Boltzmann.AMSY
