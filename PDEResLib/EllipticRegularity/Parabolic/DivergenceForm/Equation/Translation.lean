import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.ProductRule
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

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
  have i1 := integrable_fderiv_testFunction_smul φ (0, v) h1
  have i2 := TestFunction.integrable_smul φ h2
  rw [← integrableOn_univ] at i1 i2
  have i1' := i1.mono_set (subset_univ (Ioo T₀ T₁ ×ˢ (Ω : Set E)))
  have i2' := i2.mono_set (subset_univ (Ioo T₀ T₁ ×ˢ (Ω : Set E)))
  change ∫ z in Ioo T₀ T₁ ×ˢ (Ω : Set E), _ ∂(volume.prod volume) =
    -∫ z in Ioo T₀ T₁ ×ˢ (Ω : Set E), _ ∂(volume.prod volume)
  rw [setIntegral_prod _ i1', setIntegral_prod _ i2', ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h.hasWeakFDeriv] with t ht
  have := (ht.2 v).2.2 (sliceTest φ t)
  refine Eq.trans (integral_congr_ae (.of_forall fun x ↦ ?_)) this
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
  have h := (hw v).smul_of_contDiffOn (hψ.of_le (by simp)).contDiffOn
  have h' := h.indicator_of_ae_eq_zero hψc.isCompact hψQ (.of_forall fun z hz ↦ by simp [h0 z hz])
    (.of_forall fun z hz ↦ by simp [h0 z hz, h0' z hz]) ⊤
  convert h' using 1
  · funext z
    by_cases hz : z ∈ (Q : Set (ℝ × E))
    · rw [indicator_of_mem hz, smul_eq_mul]
    · rw [indicator_of_notMem hz, h0 z fun h ↦ hz (hψQ h), zero_mul]
  · funext z
    by_cases hz : z ∈ (Q : Set (ℝ × E))
    · rw [indicator_of_mem hz]
      simp [spatialPart_apply, mul_comm]
    · rw [indicator_of_notMem hz]
      simp [h0 z fun h ↦ hz (hψQ h), h0' z fun h ↦ hz (hψQ h), spatialPart]

/-- A square integrable function on `Q` that vanishes off `Q` is square integrable. -/
theorem memLp_of_forall_notMem {G : Type*} [NormedAddCommGroup G] {W : ℝ × E → G}
    (hW : MemLp W 2 (volume.restrict Q)) (h0 : ∀ z ∉ (Q : Set (ℝ × E)), W z = 0) :
    MemLp W 2 volume := by
  refine ((memLp_indicator_iff_restrict (ε := G) Q.isOpen.measurableSet.nullMeasurableSet).2
    hW).ae_eq (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ (Q : Set (ℝ × E))
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz, h0 z hz]

/-- The product of a cutoff and a square integrable function is square integrable. -/
theorem memLp_cutoff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {W : ℝ × E → G}
    (hw : MemLp W 2 (volume.restrict Q)) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψQ : tsupport ψ ⊆ Q) : MemLp (fun z ↦ ψ z • W z) 2 volume := by
  obtain ⟨M, hM⟩ := hψc.exists_bound_of_continuous hψ
  refine memLp_of_forall_notMem (Q := Q) ((hw.const_smul M).of_le
    (hψ.aestronglyMeasurable.smul hw.aestronglyMeasurable) (.of_forall fun z ↦ ?_)) fun z hz ↦ ?_
  · rw [norm_smul, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_right ((hM z).trans (le_abs_self M)) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hψQ h), zero_smul]

/-- The spatial differential of a cutoff function is square integrable. -/
theorem memLp_cutoff_deriv (hw : MemLp w 2 (volume.restrict Q))
    (hDw : MemLp Dw 2 (volume.restrict Q)) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψQ : tsupport ψ ⊆ Q) :
    MemLp (fun z ↦ ψ z • Dw z + w z • spatialPart (fderiv ℝ ψ z)) 2 volume := by
  have hD : Continuous fun z ↦ spatialPart (fderiv ℝ ψ z) :=
    continuous_spatialPart.comp (hψ.continuous_fderiv (by simp))
  have hDc : HasCompactSupport fun z ↦ spatialPart (fderiv ℝ ψ z) :=
    (hψc.fderiv ℝ).comp_left (g := spatialPart) (by simp [spatialPart])
  obtain ⟨M, hM⟩ := hDc.exists_bound_of_continuous hD
  have h : MemLp (fun z ↦ w z • spatialPart (fderiv ℝ ψ z)) 2 volume := by
    have hm : AEStronglyMeasurable (fun z ↦ w z • spatialPart (fderiv ℝ ψ z))
        (volume.restrict (Q : Set (ℝ × E))) :=
      AEStronglyMeasurable.fun_smul hw.aestronglyMeasurable hD.aestronglyMeasurable
    refine memLp_of_forall_notMem (Q := Q) ((hw.const_mul M).of_le hm
      (.of_forall fun z ↦ ?_)) fun z hz ↦ ?_
    · rw [norm_smul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM z).trans (le_abs_self M)) (norm_nonneg _)
    · have : fderiv ℝ ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        hz (hψQ (tsupport_fderiv_subset ℝ h))
      rw [this, spatialPart, ContinuousLinearMap.zero_comp, smul_zero]
  exact MemLp.add (memLp_cutoff hDw hψ.continuous hψc hψQ) h

/-- **Differentiation of a translation under the integral**: for a locally integrable `V` and `ψ` of
class `C¹` with compact support, `s ↦ ∫ V(z) ψ(z + s e) dz` has the derivative
`∫ V(z) ∂ₑψ(z + s e) dz`. -/
theorem hasDerivAt_integral_mul_comp_add {V : ℝ × E → ℝ} (hV : LocallyIntegrable V volume)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (e : ℝ × E) (s : ℝ) :
    HasDerivAt (fun s ↦ ∫ z, V z * ψ (z + s • e))
      (∫ z, V z * fderiv ℝ ψ (z + s • e) e) s := by
  have hD : Continuous fun z ↦ fderiv ℝ ψ z e :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (hψc.fderiv_apply ℝ e).exists_bound_of_continuous hD
  set L : Set (ℝ × E) := cthickening ((|s| + 1) * ‖e‖) (tsupport ψ)
  have hL : IsCompact L := hψc.isCompact.cthickening
  have hmem : ∀ s' ∈ ball s 1, ∀ z, z + s' • e ∈ tsupport ψ → z ∈ L := fun s' hs' z hz ↦ by
    refine mem_cthickening_of_dist_le _ _ _ _ hz ?_
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
    rw [mem_ball, Real.dist_eq] at hs'
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith [abs_sub_abs_le_abs_sub s' s]
  have hm (s' : ℝ) : AEStronglyMeasurable (fun z ↦ V z * ψ (z + s' • e)) volume :=
    hV.aestronglyMeasurable.mul (hψ.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hi : Integrable (fun z ↦ V z * ψ (z + s • e)) := by
    have := hV.integrable_smul_right_of_hasCompactSupport (g := fun z ↦ ψ (z + s • e))
      (hψ.continuous.comp (by fun_prop)) (hψc.comp_homeomorph (Homeomorph.addRight (s • e)))
    simpa only [smul_eq_mul] using this
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s one_pos)
    (F' := fun s z ↦ V z * fderiv ℝ ψ (z + s • e) e)
    (bound := L.indicator fun z ↦ ‖V z‖ * M) (.of_forall hm) hi
    (hV.aestronglyMeasurable.mul (hD.comp (by fun_prop :
      Continuous fun z : ℝ × E ↦ z + s • e)).aestronglyMeasurable)
    (.of_forall fun z s' hs' ↦ ?_) ?_ (.of_forall fun z s' _ ↦ ?_)).2
  · by_cases hz : z + s' • e ∈ tsupport ψ
    · rw [indicator_of_mem (hmem s' hs' z hz), norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · have : fderiv ℝ ψ (z + s' • e) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        hz (tsupport_fderiv_subset ℝ h)
      rw [this, zero_apply, mul_zero, norm_zero]
      exact indicator_nonneg (fun z _ ↦ mul_nonneg (norm_nonneg _)
        ((norm_nonneg _).trans (hM 0))) z
  · exact (integrable_indicator_iff hL.measurableSet).2
      ((hV.integrableOn_isCompact hL).norm.mul_const _)
  · have h1 : HasDerivAt (fun s : ℝ ↦ z + s • e) e s' := by
      simpa using ((hasDerivAt_id s').smul_const e).const_add z
    exact ((hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s' h1).const_mul _

/-- The **Cauchy–Schwarz inequality** for a bilinear form of norm at most one. -/
theorem abs_integral_bilin_le {X V W : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) {f : X → V} {g : X → W} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) :
    |∫ x, L (f x) (g x) ∂ν| ≤ (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := by
  have hb : eLpNorm (fun x ↦ L (f x) (g x)) 1 ν ≤ eLpNorm f 2 ν * eLpNorm g 2 ν := by
    refine (eLpNorm_le_eLpNorm_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      (fun v w ↦ L v w) 1 (by fun_prop)
      hf.aestronglyMeasurable hg.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)).trans_eq (by simp)
    rw [one_mul, ← NNReal.coe_le_coe]
    refine (L.le_opNorm₂ _ _).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hL) (norm_nonneg _)
  rw [← ENNReal.toReal_mul, ← Real.norm_eq_abs, ← toReal_eNorm]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) ?_
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rwa [← eLpNorm_one_eq_lintegral_eNorm]
  exact L.aestronglyMeasurable_comp₂ hf.aestronglyMeasurable hg.aestronglyMeasurable

end EllipticRegularity.Parabolic
