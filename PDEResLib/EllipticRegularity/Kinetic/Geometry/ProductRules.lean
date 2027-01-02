import PDEResLib.EllipticRegularity.Kinetic.Geometry.GalileanGroup
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Product rules and integration by parts for the kinetic derivatives

## Main results

* `transport_mul`, `vGrad_mul`, `vDiv_smul`: the product rules.
* `transport_comp_real`, `vGrad_comp_real`: the chain rules for functions of a scalar function, and
  `transport_mul_comp`, `vGrad_mul_comp` with a further factor.
* `integral_transport_eq_zero`, `integral_vDiv_eq_zero`, `integral_inner_vGrad_eq_zero`: the
  integrals of derivatives of compactly supported functions vanish.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {φ u : Phase d → ℝ} {S : Phase d → EuclideanSpace ℝ (Fin d)} {z : Phase d}

/-- The product rule for the transport derivative. -/
theorem transport_mul (hφ : DifferentiableAt ℝ φ z) (hu : DifferentiableAt ℝ u z) :
    transport (fun z ↦ φ z * u z) z = φ z * transport u z + u z * transport φ z := by
  simp [transport, fderiv_fun_mul hφ hu]

/-- The product rule for the velocity gradient. -/
theorem vGrad_mul (hφ : DifferentiableAt ℝ φ z) (hu : DifferentiableAt ℝ u z) :
    vGrad (fun z ↦ φ z * u z) z = φ z • vGrad u z + u z • vGrad φ z := by
  refine ext_inner_right ℝ fun w ↦ ?_
  simp [inner_vGrad, inner_add_left, real_inner_smul_left, fderiv_fun_mul hφ hu]

/-- The product rule for the velocity divergence. -/
theorem vDiv_smul (hφ : DifferentiableAt ℝ φ z) (hS : DifferentiableAt ℝ S z) :
    vDiv (fun z ↦ φ z • S z) z = φ z * vDiv S z + inner ℝ (S z) (vGrad φ z) := by
  have h (i : Fin d) : vGrad φ z i = fderiv ℝ φ z (0, 0, EuclideanSpace.single i 1) := by
    rw [← inner_vGrad, EuclideanSpace.inner_single_right]; simp
  simp [vDiv, fderiv_fun_smul hφ hS, Finset.sum_add_distrib, Finset.mul_sum, PiLp.inner_apply, h]

/-- The chain rule for the transport derivative of `Φ(u)`. -/
theorem transport_comp_real {Φ : ℝ → ℝ} (hΦ : DifferentiableAt ℝ Φ (u z))
    (hu : DifferentiableAt ℝ u z) :
    transport (fun z ↦ Φ (u z)) z = deriv Φ (u z) * transport u z := by
  have h : HasFDerivAt (fun z ↦ Φ (u z)) _ z := hΦ.hasDerivAt.comp_hasFDerivAt z hu.hasFDerivAt
  simp [transport, h.fderiv]

/-- The chain rule for the velocity gradient of `Φ(u)`. -/
theorem vGrad_comp_real {Φ : ℝ → ℝ} (hΦ : DifferentiableAt ℝ Φ (u z))
    (hu : DifferentiableAt ℝ u z) :
    vGrad (fun z ↦ Φ (u z)) z = deriv Φ (u z) • vGrad u z := by
  have h : HasFDerivAt (fun z ↦ Φ (u z)) _ z := hΦ.hasDerivAt.comp_hasFDerivAt z hu.hasFDerivAt
  refine ext_inner_right ℝ fun w ↦ ?_
  simp [inner_vGrad, real_inner_smul_left, h.fderiv]

/-- The transport derivative of `φ Φ(u)`. -/
theorem transport_mul_comp {Φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ z) (hΦ : Differentiable ℝ Φ)
    (hu : DifferentiableAt ℝ u z) : transport (fun z ↦ φ z * Φ (u z)) z =
      φ z * (deriv Φ (u z) * transport u z) + Φ (u z) * transport φ z := by
  rw [transport_mul (u := fun z ↦ Φ (u z)) hφ ((hΦ _).comp z hu), transport_comp_real (hΦ _) hu]

/-- The velocity gradient of `φ Φ(u)`. -/
theorem vGrad_mul_comp {Φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ z) (hΦ : Differentiable ℝ Φ)
    (hu : DifferentiableAt ℝ u z) : vGrad (fun z ↦ φ z * Φ (u z)) z =
      (φ z * deriv Φ (u z)) • vGrad u z + Φ (u z) • vGrad φ z := by
  rw [vGrad_mul (u := fun z ↦ Φ (u z)) hφ ((hΦ _).comp z hu), vGrad_comp_real (hΦ _) hu, smul_smul]

/-- The transport derivative of a smooth function is continuous. -/
@[fun_prop]
theorem continuous_transport (hφ : ContDiff ℝ ∞ φ) : Continuous (transport φ) :=
  (contDiff_transport hφ).continuous

/-- The velocity gradient of a smooth function is continuous. -/
@[fun_prop]
theorem continuous_vGrad (hφ : ContDiff ℝ ∞ φ) : Continuous (vGrad φ) :=
  (contDiff_vGrad hφ).continuous

/-- The velocity divergence of a smooth field is continuous. -/
@[fun_prop]
theorem continuous_vDiv (hS : ContDiff ℝ ∞ S) : Continuous (vDiv S) :=
  (contDiff_vDiv hS).continuous

/-- The velocity gradient vanishes off the support. -/
theorem vGrad_of_notMem_tsupport (hz : z ∉ tsupport φ) : vGrad φ z = 0 := by
  simp [vGrad, fderiv_of_notMem_tsupport ℝ hz]

/-- The transport derivative vanishes off the support. -/
theorem transport_of_notMem_tsupport (hz : z ∉ tsupport φ) : transport φ z = 0 := by
  simp [transport, fderiv_of_notMem_tsupport ℝ hz]

/-- Integration by parts of a directional derivative against a smooth function. -/
private theorem integral_mul_fderiv_eq {c : Phase d → ℝ} (hc : ContDiff ℝ 1 c)
    (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) (q : Phase d) :
    Integrable (fun z ↦ c z * fderiv ℝ u z q) ∧
      ∫ z, c z * fderiv ℝ u z q = -∫ z, fderiv ℝ c z q * u z := by
  have h1 := (hc.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := q))
  have h2 := (hu.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := q))
  have h3 : Integrable (fun z ↦ c z * fderiv ℝ u z q) :=
    (hc.continuous.mul h2).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ q).mul_left
  exact ⟨h3, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((h1.mul hu.continuous).integrable_of_hasCompactSupport hs.mul_left) h3
    ((hc.continuous.mul hu.continuous).integrable_of_hasCompactSupport hs.mul_left)
    (fun z _ ↦ hc.differentiable one_ne_zero z) fun z _ ↦ hu.differentiable one_ne_zero z⟩

/-- The integral of a directional derivative vanishes. -/
private theorem integral_fderiv_apply_eq_zero (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (q : Phase d) : Integrable (fun z ↦ fderiv ℝ u z q) ∧ ∫ z, fderiv ℝ u z q = 0 := by
  simpa using integral_mul_fderiv_eq (c := fun _ ↦ 1) contDiff_const hu hs q

/-- The integral of the velocity gradient of a compactly supported function vanishes. -/
theorem integral_inner_vGrad_eq_zero (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (w : EuclideanSpace ℝ (Fin d)) : ∫ z, inner ℝ (vGrad u z) w = 0 := by
  simpa only [inner_vGrad] using (integral_fderiv_apply_eq_zero hu hs _).2

/-- The integral of the transport derivative of a compactly supported function vanishes. -/
theorem integral_transport_eq_zero (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) :
    ∫ z, transport u z = 0 := by
  let c (i : Fin d) : Phase d →L[ℝ] ℝ := (EuclideanSpace.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
  have h (z : Phase d) : transport u z = fderiv ℝ u z (1, 0, 0) +
      ∑ i, c i z * fderiv ℝ u z (0, EuclideanSpace.single i 1, 0) := by
    let ℓ := (fderiv ℝ u z).comp ((ContinuousLinearMap.inr ℝ ℝ _).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))
    have hv : ℓ z.2.2 = ∑ i, z.2.2 i * ℓ (EuclideanSpace.single i 1) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z.2.2]
      simp
    rw [transport, show ((1, z.2.2, 0) : Phase d) = (1, 0, 0) + (0, z.2.2, 0) by simp, map_add]
    exact congrArg _ hv
  have h0 (i : Fin d) :=
    integral_mul_fderiv_eq (c i).contDiff hu hs (0, EuclideanSpace.single i 1, 0)
  simp only [h]
  rw [integral_add (integral_fderiv_apply_eq_zero hu hs _).1
    (integrable_finsetSum _ fun i _ ↦ (h0 i).1), integral_finsetSum _ fun i _ ↦ (h0 i).1,
    (integral_fderiv_apply_eq_zero hu hs _).2]
  simp only [(h0 _).2, ContinuousLinearMap.fderiv]
  simp [c]

/-- The integral of the velocity divergence of a compactly supported field vanishes. -/
theorem integral_vDiv_eq_zero (hS : ContDiff ℝ 1 S) (hs : HasCompactSupport S) :
    ∫ z, vDiv S z = 0 := by
  have hi (i : Fin d) := integral_fderiv_apply_eq_zero (u := fun z ↦ S z i)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hS)
    (hs.comp_left (g := fun w : EuclideanSpace ℝ (Fin d) ↦ w i) rfl)
    (0, 0, EuclideanSpace.single i 1)
  have h (i : Fin d) (z q : Phase d) : fderiv ℝ S z q i = fderiv ℝ (fun z ↦ S z i) z q :=
    (congrArg (· q) ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z
      (hS.differentiable one_ne_zero z).hasFDerivAt).fderiv).symm
  simp only [vDiv, h]
  rw [integral_finsetSum _ fun i _ ↦ (hi i).1]
  simp [hi]

end EllipticRegularity.Kinetic
