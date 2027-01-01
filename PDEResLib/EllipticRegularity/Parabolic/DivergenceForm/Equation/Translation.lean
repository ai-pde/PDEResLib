import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.ProductRule
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import PDEResLib.Toolkit.MeasureTheory.Lp.BilinearConvergence
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Spatial weak derivatives and translations in space-time

Tools for testing parabolic equations with functions that have no time derivative.

## Main results

* `MemL2H1.hasWeakLineDeriv`: a function in `L²(H¹)` has weak derivatives in the spatial directions
  on the space-time cylinder.
* `hasWeakLineDeriv_cutoff`: the product with a cutoff has weak spatial derivatives on the whole
  space-time.
* `hasDerivAt_integral_mul_comp_add`: the derivative of `s ↦ ∫ V(z) ψ(z + s e) dz`.
* `abs_integral_bilin_le`: the Cauchy–Schwarz inequality for a bounded bilinear form.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter III.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped Distributions ENNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The slice of a differentiable function has the spatial part of the differential. -/
theorem fderiv_slice_apply {φ : ℝ × E → ℝ} (hφ : Differentiable ℝ φ) (t : ℝ) (x v : E) :
    fderiv ℝ (fun x ↦ φ (t, x)) x v = fderiv ℝ φ (t, x) (0, v) := by
  have h : HasFDerivAt (fun x : E ↦ (t, x)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    hasFDerivAt_prodMk_right t x
  have h' : HasFDerivAt (fun x ↦ φ (t, x))
      ((fderiv ℝ φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    (hφ (t, x)).hasFDerivAt.comp x h
  rw [h'.fderiv]
  rfl

/-- The time slice of a test function on a cylinder. -/
def sliceTest {T₀ T₁ : ℝ} {Ω : Opens E} (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) (t : ℝ) : 𝓓(Ω, ℝ) := by
  have hcl : IsClosed ((fun x : E ↦ (t, x)) ⁻¹' tsupport φ) :=
    (isClosed_tsupport φ).preimage (by fun_prop)
  have hsub : tsupport (fun x ↦ φ (t, x)) ⊆ (fun x : E ↦ (t, x)) ⁻¹' tsupport φ :=
    closure_minimal (fun x hx ↦ subset_tsupport φ hx) hcl
  refine ⟨fun x ↦ φ (t, x), φ.contDiff.comp (contDiff_const.prodMk contDiff_id), ?_,
    fun x hx ↦ (φ.tsupport_subset (hsub hx)).2⟩
  refine HasCompactSupport.of_support_subset_isCompact (φ.hasCompactSupport.isCompact.image
    continuous_snd) fun x hx ↦ ⟨(t, x), subset_tsupport φ hx, rfl⟩

/-- **Weak spatial derivatives on the cylinder**: a function in `L²((T₀, T₁); H¹(Ω))` has the weak
derivative `Du · v` along `(0, v)` on `(T₀, T₁) × Ω`. -/
theorem MemL2H1.hasWeakLineDeriv {T₀ T₁ : ℝ} {Ω : Opens E} {u : ℝ × E → ℝ}
    {Du : ℝ × E → E →L[ℝ] ℝ} (h : MemL2H1 T₀ T₁ Ω u Du) (v : E) :
    HasWeakLineDeriv volume (timeCylinder T₀ T₁ Ω) u (0, v) (fun z ↦ Du z v) := by
  have h1 := locallyIntegrableOn_of_memLp_restrict h.memLp one_le_two
  have h2 : LocallyIntegrableOn (fun z ↦ Du z v) (timeCylinder T₀ T₁ Ω) volume :=
    locallyIntegrableOn_of_memLp_restrict
      ((ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' h.memLp_deriv) one_le_two
  refine ⟨h1, h2, fun φ ↦ ?_⟩
  have i1 := (integrable_fderiv_testFunction_smul φ (0, v) h1).integrableOn
    (s := timeCylinder T₀ T₁ Ω)
  have i2 := (TestFunction.integrable_smul φ h2).integrableOn (s := timeCylinder T₀ T₁ Ω)
  refine (setIntegral_prod _ i1).trans (Eq.trans ?_ (congrArg _ (setIntegral_prod _ i2).symm))
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h.hasWeakFDeriv] with t ht
  refine Eq.trans (integral_congr_ae (.of_forall fun x ↦ ?_)) ((ht.2 v).2.2 (sliceTest φ t))
  change _ = fderiv ℝ (fun x ↦ φ (t, x)) x v • u (t, x)
  rw [fderiv_slice_apply (φ.contDiff.differentiable (by simp))]

/-- The spatial part of a space-time differential. -/
def spatialPart (ℓ : ℝ × E →L[ℝ] ℝ) : E →L[ℝ] ℝ := ℓ.comp (ContinuousLinearMap.inr ℝ ℝ E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The spatial part of a differential acts on spatial vectors. -/
theorem spatialPart_apply (ℓ : ℝ × E →L[ℝ] ℝ) (v : E) : spatialPart ℓ v = ℓ (0, v) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The spatial part depends continuously on the differential. -/
theorem continuous_spatialPart : Continuous (spatialPart (E := E)) :=
  continuous_id.clm_comp continuous_const

variable {Q : Opens (ℝ × E)} {w : ℝ × E → ℝ} {Dw : ℝ × E → E →L[ℝ] ℝ} {ψ : ℝ × E → ℝ}

/-- **Cutoff in space-time**: if `w` has the spatial weak differential `Dw` on `Q` and `ψ` is smooth
with compact support in `Q`, then `ψ w` has the spatial weak differential `ψ Dw + w Dₓψ` on the
whole space-time. -/
theorem hasWeakLineDeriv_cutoff (hw : ∀ v, HasWeakLineDeriv volume Q w (0, v) (fun z ↦ Dw z v))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψQ : tsupport ψ ⊆ Q) (v : E) :
    HasWeakLineDeriv volume ⊤ (fun z ↦ ψ z * w z) (0, v)
      (fun z ↦ (ψ z • Dw z + w z • spatialPart (fderiv ℝ ψ z)) v) := by
  have h0 : ∀ z ∉ tsupport ψ, ψ z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  have h0' : ∀ z ∉ tsupport ψ, fderiv ℝ ψ z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (tsupport_fderiv_subset ℝ h)
  have h := ((hw v).smul_of_contDiffOn (hψ.of_le (by simp)).contDiffOn).indicator_of_ae_eq_zero
    hψc.isCompact hψQ (.of_forall fun z hz ↦ by simp [h0 z hz])
    (.of_forall fun z hz ↦ by simp [h0 z hz, h0' z hz]) ⊤
  rw [indicator_eq_self.2 (Function.support_subset_iff'.2 fun z hz ↦ by
      simp [h0 z fun h ↦ hz (hψQ h)]), indicator_eq_self.2 (Function.support_subset_iff'.2
    fun z hz ↦ by simp [h0 z fun h ↦ hz (hψQ h), h0' z fun h ↦ hz (hψQ h)])] at h
  simpa [spatialPart_apply, mul_comm] using h

/-- A square integrable function on `Q` that vanishes off `Q` is square integrable. -/
theorem memLp_of_forall_notMem {G : Type*} [NormedAddCommGroup G] {W : ℝ × E → G}
    (hW : MemLp W 2 (volume.restrict Q)) (h0 : ∀ z ∉ (Q : Set (ℝ × E)), W z = 0) :
    MemLp W 2 volume := by
  rw [← indicator_eq_self.2 (Function.support_subset_iff'.2 h0)]
  exact (memLp_indicator_iff_restrict Q.isOpen.measurableSet.nullMeasurableSet).2 hW

/-- The product of a cutoff and a square integrable function is square integrable. -/
theorem memLp_cutoff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {W : ℝ × E → G}
    (hw : MemLp W 2 (volume.restrict Q)) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψQ : tsupport ψ ⊆ Q) : MemLp (fun z ↦ ψ z • W z) 2 volume := by
  refine memLp_of_forall_notMem (Q := Q) ((hψ.memLp_top_of_hasCompactSupport hψc _).smul hw)
    fun z hz ↦ ?_
  rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hψQ h), zero_smul]

/-- The spatial differential of a cutoff function is square integrable. -/
theorem memLp_cutoff_deriv (hw : MemLp w 2 (volume.restrict Q))
    (hDw : MemLp Dw 2 (volume.restrict Q)) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψQ : tsupport ψ ⊆ Q) :
    MemLp (fun z ↦ ψ z • Dw z + w z • spatialPart (fderiv ℝ ψ z)) 2 volume := by
  have hD : Continuous fun z ↦ spatialPart (fderiv ℝ ψ z) :=
    continuous_spatialPart.comp (hψ.continuous_fderiv (by simp))
  have hDc : HasCompactSupport fun z ↦ spatialPart (fderiv ℝ ψ z) :=
    (hψc.fderiv ℝ).comp_left (g := spatialPart) (by simp [spatialPart])
  refine MemLp.add (memLp_cutoff hDw hψ.continuous hψc hψQ) (memLp_of_forall_notMem (Q := Q)
    (hw.smul (hD.memLp_top_of_hasCompactSupport hDc _)) fun z hz ↦ ?_)
  have h0 : fderiv ℝ ψ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (hψQ (tsupport_fderiv_subset ℝ h))
  rw [h0, spatialPart, ContinuousLinearMap.zero_comp, smul_zero]

/-- **Differentiation of a translation under the integral**: for a locally integrable `V` and `ψ` of
class `C¹` with compact support, `s ↦ ∫ V(z) ψ(z + s e) dz` has the derivative
`∫ V(z) ∂ₑψ(z + s e) dz`. -/
theorem hasDerivAt_integral_mul_comp_add {V : ℝ × E → ℝ} (hV : LocallyIntegrable V volume)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (e : ℝ × E) (s : ℝ) :
    HasDerivAt (fun s ↦ ∫ z, V z * ψ (z + s • e))
      (∫ z, V z * fderiv ℝ ψ (z + s • e) e) s := by
  -- the integral is the convolution of `V` with the reflection of `ψ`, at the point `−s e`
  have hg : ContDiff ℝ 1 fun z ↦ ψ (-z) := hψ.comp contDiff_neg
  have hgc : HasCompactSupport fun z ↦ ψ (-z) := hψc.comp_homeomorph (Homeomorph.neg (ℝ × E))
  have hD (z : ℝ × E) : fderiv ℝ (fun z ↦ ψ (-z)) z = -fderiv ℝ ψ (-z) := by
    simpa using fderiv_comp_smul (f := ψ) (x := z) (-1 : ℝ)
  have h := (hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hV hg
    (-(s • e))).comp_hasDerivAt s ((hasDerivAt_id s).smul_const e).fun_neg
  rw [convolution_precompR_apply _ hV (hgc.fderiv ℝ) (hg.continuous_fderiv one_ne_zero)] at h
  simpa [Function.comp_def, convolution_def, hD, add_comm] using h

/-- The **Cauchy–Schwarz inequality** for a bilinear form of norm at most one. -/
theorem abs_integral_bilin_le {X V W : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) {f : X → V} {g : X → W} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) :
    |∫ x, L (f x) (g x) ∂ν| ≤ (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := by
  have hb : ‖∫ x, L (f x) (g x) ∂ν‖ₑ ≤ eLpNorm f 2 ν * eLpNorm g 2 ν := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_eNorm_le_eLpNorm_one.trans
      ((L.eLpNorm_bilin_le (p := 2) (q := 2) hf.aestronglyMeasurable
        hg.aestronglyMeasurable).trans ?_))
    rw [mul_assoc]
    exact mul_le_of_le_one_left' (by simpa [← ofReal_norm] using hL)
  rw [← ENNReal.toReal_mul, ← Real.norm_eq_abs, ← toReal_eNorm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hb

end EllipticRegularity.Parabolic
