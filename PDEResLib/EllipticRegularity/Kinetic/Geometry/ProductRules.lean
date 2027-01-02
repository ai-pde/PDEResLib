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
* `integral_mul_fderiv_eq`: integration by parts.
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

/-- The transport derivative and the velocity gradient of a `C¹` function are continuous. -/
theorem _root_.ContDiff.continuous_transport_vGrad (hφ : ContDiff ℝ 1 φ) :
    Continuous (transport φ) ∧ Continuous (vGrad φ) := by
  have h := hφ.continuous_fderiv one_ne_zero
  exact ⟨h.clm_apply (by fun_prop), (InnerProductSpace.toDual ℝ _).symm.continuous.comp
    (h.clm_comp continuous_const)⟩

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

/-- A function, its velocity gradient and its transport derivative vanish off the support. -/
theorem eq_zero_of_notMem_tsupport (hz : z ∉ tsupport φ) :
    φ z = 0 ∧ vGrad φ z = 0 ∧ transport φ z = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport hz, vGrad_of_notMem_tsupport hz,
    transport_of_notMem_tsupport hz⟩

/-- The transport derivative of a compactly supported `C¹` function is integrable. -/
theorem integrable_transport (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) :
    Integrable (transport u) :=
  hu.continuous_transport_vGrad.1.integrable_of_hasCompactSupport
    (.intro hs.isCompact fun _ ↦ transport_of_notMem_tsupport)

/-- The velocity divergence of a compactly supported `C¹` field is integrable. -/
theorem integrable_vDiv (hS : ContDiff ℝ 1 S) (hs : HasCompactSupport S) : Integrable (vDiv S) := by
  have h (q : Phase d) : Continuous fun z ↦ fderiv ℝ S z q :=
    (hS.continuous_fderiv one_ne_zero).clm_apply continuous_const
  unfold vDiv
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.intro hs.isCompact fun z hz ↦ by
    simp [fderiv_of_notMem_tsupport ℝ hz])

/-- Integration by parts of a directional derivative against a smooth function. -/
theorem integral_mul_fderiv_eq {c : Phase d → ℝ} (hc : ContDiff ℝ 1 c)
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
  let Φ : Phase d ≃ₜ Phase d := ⟨⟨fun z ↦ (z.1, z.2.1 + z.1 • z.2.2, z.2.2),
    fun z ↦ (z.1, z.2.1 - z.1 • z.2.2, z.2.2), fun z ↦ by simp, fun z ↦ by simp⟩,
    by fun_prop, by fun_prop⟩
  have hΦ : MeasurePreserving Φ volume volume := (MeasurePreserving.id volume).skew_product
    (g := fun (t : ℝ) (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (q.1 + t • q.2, q.2)) (by fun_prop)
    (.of_forall fun t ↦ (measurePreserving_fiberShear t).map_eq)
  have e (z : Phase d) : transport u (Φ z) = fderiv ℝ (u ∘ Φ) z (1, 0, 0) := by
    have hs : HasFDerivAt (fun z : Phase d ↦ z.2) (.snd ℝ _ _) z := hasFDerivAt_snd
    have h : HasFDerivAt Φ _ z :=
      hasFDerivAt_fst.prodMk ((hs.fst.fun_add (hasFDerivAt_fst.fun_smul hs.snd)).prodMk hs.snd)
    rw [((hu.differentiable one_ne_zero _).hasFDerivAt.comp z h).fderiv]
    simp [transport, Φ]
  rw [← hΦ.integral_comp Φ.measurableEmbedding]
  simp only [e]
  exact (integral_fderiv_apply_eq_zero (hu.comp (by simp [Φ]; fun_prop)) (hs.comp_homeomorph Φ) _).2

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
