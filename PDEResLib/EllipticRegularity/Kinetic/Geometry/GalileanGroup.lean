import Mathlib.Analysis.InnerProductSpace.Dual
import PDEResLib.EllipticRegularity.Kinetic.Convolution.Young

/-!
# The Galilean group and its invariant derivatives

Phase space `ℝ × ℝᵈ × ℝᵈ` with the law `z ∘ ζ = (t + s, x + y + s v, v + w)` for `z = (t, x, v)`,
`ζ = (s, y, w)`. The transport derivative `∂ₜ + v · ∇ₓ` and the velocity gradient `∇ᵥ` are the
derivatives along right translations, so they commute with left translations.

## Main definitions

* `kmul z ζ`, `kinv z`: the group law and the inverse.
* `transport φ`: the derivative `(∂ₜ + v · ∇ₓ) φ`.
* `vGrad φ`, `vDiv S`: the gradient and the divergence in the velocity.

## Main results

* `isKernel_kmul`: the group law is a convolution kernel for the Lebesgue measure.
* `transport_comp_kmul`, `vGrad_comp_kmul`, `vDiv_comp_kmul`: invariance under left translations.
-/

open MeasureTheory Set PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- The Galilean group law `z ∘ ζ = (t + s, x + y + s v, v + w)`. -/
def kmul (z ζ : Phase d) : Phase d :=
  (z.1 + ζ.1, z.2.1 + ζ.2.1 + ζ.1 • z.2.2, z.2.2 + ζ.2.2)

/-- The inverse `(-t, -x + t v, -v)` of the Galilean group law. -/
def kinv (z : Phase d) : Phase d :=
  (-z.1, -z.2.1 + z.1 • z.2.2, -z.2.2)

/-- The group law is associative. -/
theorem kmul_assoc (a b c : Phase d) : kmul (kmul a b) c = kmul a (kmul b c) := by
  refine Prod.ext (add_assoc _ _ _) (Prod.ext ?_ (add_assoc _ _ _))
  simp only [kmul]
  module

/-- The origin is a right unit. -/
@[simp]
theorem kmul_zero (z : Phase d) : kmul z 0 = z := by simp [kmul]

/-- The origin is a left unit. -/
@[simp]
theorem zero_kmul (z : Phase d) : kmul 0 z = z := by simp [kmul]

/-- The inverse is a left inverse. -/
@[simp]
theorem kinv_kmul (z : Phase d) : kmul (kinv z) z = 0 := by simp [kmul, kinv]

/-- The inverse is a right inverse. -/
@[simp]
theorem kmul_kinv (z : Phase d) : kmul z (kinv z) = 0 := by simp [kmul, kinv]

/-- The kinetic difference is `ζ⁻¹ ∘ z`. -/
theorem kdiff_eq_kmul (z ζ : Phase d) : kdiff z ζ = kmul (kinv ζ) z := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [kdiff, kmul, kinv] <;> module

/-- The group law is smooth in both variables. -/
theorem contDiff_kmul : ContDiff ℝ ∞ fun q : Phase d × Phase d ↦ kmul q.1 q.2 := by
  unfold kmul; fun_prop

/-- The inverse is smooth. -/
theorem contDiff_kinv : ContDiff ℝ ∞ (kinv : Phase d → Phase d) := by
  unfold kinv; fun_prop

section Regularity

variable {X : Type*} {f g : X → Phase d}

/-- Products for the group law depend smoothly on a parameter. -/
@[fun_prop]
theorem _root_.ContDiff.kmul [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) : ContDiff ℝ n fun x ↦ kmul (f x) (g x) := by
  unfold Kinetic.kmul; fun_prop

/-- Inverses for the group law depend smoothly on a parameter. -/
@[fun_prop]
theorem _root_.ContDiff.kinv [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n fun x ↦ kinv (f x) := by
  unfold Kinetic.kinv; fun_prop

/-- Products for the group law depend continuously on a parameter. -/
@[fun_prop]
theorem _root_.Continuous.kmul [TopologicalSpace X] (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ kmul (f x) (g x) := by
  unfold Kinetic.kmul; fun_prop

/-- Inverses for the group law depend continuously on a parameter. -/
@[fun_prop]
theorem _root_.Continuous.kinv [TopologicalSpace X] (hf : Continuous f) :
    Continuous fun x ↦ kinv (f x) := by
  unfold Kinetic.kinv; fun_prop

/-- Products for the group law are measurable functions of a parameter. -/
@[fun_prop]
theorem _root_.Measurable.kmul [MeasurableSpace X] (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ kmul (f x) (g x) := by
  unfold Kinetic.kmul; fun_prop

end Regularity

/-- Left translations preserve the Lebesgue measure. -/
theorem measurePreserving_kmul_left (z : Phase d) :
    MeasurePreserving (kmul z) volume volume := by
  convert measurePreserving_kdiff_right (kinv z) using 2 with ζ
  rw [kdiff_eq_kmul]
  congr 1
  simp [kinv]

/-- Right translations preserve the Lebesgue measure. -/
theorem measurePreserving_kmul_right (ζ : Phase d) :
    MeasurePreserving (fun z ↦ kmul z ζ) volume volume := by
  have h : MeasurePreserving (fun z : Phase d ↦ (z.1, z.2.1 + ζ.1 • z.2.2, z.2.2)) volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_fiberShear ζ.1)
  convert (measurePreserving_add_right volume ζ).comp h using 1
  funext z
  exact Prod.ext rfl (Prod.ext (add_right_comm _ _ _) rfl)

/-- The group law is a convolution kernel for the Lebesgue measure. -/
theorem isKernel_kmul : KernelConvolution.IsKernel (volume : Measure (Phase d)) kmul where
  measurable := contDiff_kmul.continuous.measurable
  left := measurePreserving_kmul_left
  right := measurePreserving_kmul_right

/-! ### Invariant derivatives -/

/-- The transport derivative `(∂ₜ + v · ∇ₓ) φ`. -/
def transport (φ : Phase d → ℝ) (z : Phase d) : ℝ :=
  fderiv ℝ φ z (1, z.2.2, 0)

/-- The gradient in the velocity. -/
def vGrad (φ : Phase d → ℝ) (z : Phase d) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ _).symm
    ((fderiv ℝ φ z).comp ((ContinuousLinearMap.inr ℝ ℝ _).comp (ContinuousLinearMap.inr ℝ _ _)))

/-- The divergence in the velocity. -/
def vDiv (S : Phase d → EuclideanSpace ℝ (Fin d)) (z : Phase d) : ℝ :=
  ∑ i, fderiv ℝ S z (0, 0, EuclideanSpace.single i 1) i

/-- The velocity gradient represents the derivative in the velocity. -/
theorem inner_vGrad (φ : Phase d → ℝ) (z : Phase d) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (vGrad φ z) w = fderiv ℝ φ z (0, 0, w) := by
  simp [vGrad]

/-- The derivative of a left translation. -/
theorem hasFDerivAt_kmul (ζ z : Phase d) : HasFDerivAt (kmul ζ)
    ((ContinuousLinearMap.fst ℝ ℝ _).prod (((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ ℝ _) + (ContinuousLinearMap.fst ℝ ℝ _).smulRight ζ.2.2).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))) z :=
  (hasFDerivAt_fst.const_add _).prodMk (((hasFDerivAt_snd.fst.const_add _).add
    (hasFDerivAt_fst.smul_const _)).prodMk (hasFDerivAt_snd.snd.const_add _))

/-- The derivative of a function composed with a left translation. -/
theorem fderiv_comp_kmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : Phase d → F}
    (hφ : Differentiable ℝ φ) (ζ z q : Phase d) : fderiv ℝ (fun z ↦ φ (kmul ζ z)) z q =
      fderiv ℝ φ (kmul ζ z) (q.1, q.2.1 + q.1 • ζ.2.2, q.2.2) := by
  have h : HasFDerivAt (fun z ↦ φ (kmul ζ z)) _ z :=
    (hφ (kmul ζ z)).hasFDerivAt.comp z (hasFDerivAt_kmul ζ z)
  rw [h.fderiv]
  simp

/-- The transport derivative commutes with left translations. -/
theorem transport_comp_kmul {φ : Phase d → ℝ} (hφ : Differentiable ℝ φ) (ζ z : Phase d) :
    transport (fun z ↦ φ (kmul ζ z)) z = transport φ (kmul ζ z) := by
  rw [transport, fderiv_comp_kmul hφ]
  simp [transport, kmul, add_comm]

/-- The velocity gradient commutes with left translations. -/
theorem vGrad_comp_kmul {φ : Phase d → ℝ} (hφ : Differentiable ℝ φ) (ζ z : Phase d) :
    vGrad (fun z ↦ φ (kmul ζ z)) z = vGrad φ (kmul ζ z) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  simp [inner_vGrad, fderiv_comp_kmul hφ]

/-- The velocity divergence commutes with left translations. -/
theorem vDiv_comp_kmul {S : Phase d → EuclideanSpace ℝ (Fin d)} (hS : Differentiable ℝ S)
    (ζ z : Phase d) : vDiv (fun z ↦ S (kmul ζ z)) z = vDiv S (kmul ζ z) := by
  simp [vDiv, fderiv_comp_kmul hS]

/-- The transport derivative of a smooth function is smooth. -/
theorem contDiff_transport {φ : Phase d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (transport φ) := by
  exact (hφ.fderiv_right (m := ∞) (by simp)).clm_apply (by fun_prop)

/-- The velocity gradient of a smooth function is smooth. -/
theorem contDiff_vGrad {φ : Phase d → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (vGrad φ) := by
  exact (InnerProductSpace.toDual ℝ _).symm.contDiff.comp
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

/-- The velocity divergence of a smooth field is smooth. -/
theorem contDiff_vDiv {S : Phase d → EuclideanSpace ℝ (Fin d)} (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (vDiv S) := by
  have h := hS.fderiv_right (m := ∞) (by simp)
  exact ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    (h.clm_apply contDiff_const)

end EllipticRegularity.Kinetic
