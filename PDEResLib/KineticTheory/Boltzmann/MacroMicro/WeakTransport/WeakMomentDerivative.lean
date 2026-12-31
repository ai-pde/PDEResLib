import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import PDEResLib.KineticTheory.Boltzmann.MacroMicro.WeakTransport.MomentWeakForm
import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Moments.PhaseMoments
import PDEResLib.KineticTheory.Boltzmann.PhaseSobolev.WeakDerivatives
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.WeakDeriv
import PDEResLib.Toolkit.MeasureTheory.Lp.LpTensorProduct

/-! # Weak spatial differentiation of velocity moments -/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ContDiff Distributions LineDeriv SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

variable {dx dv : ℕ}
local notation "X" => Vel dx
local notation "Y" => Vel dv
local notation "P" => PhaseSpace dx dv
local notation "m" => velocityMoment (volume : Measure Y)

/-- Velocity moments of a phase L² field belong to spatial L². -/
theorem memLp_velocityMoment {f : P → ℝ} (hf : MemLp f 2 volume)
    (ψ : 𝓢(Y, ℝ)) : MemLp (m f ψ) 2 volume := by
  let ψL := ψ.toLp 2 volume
  let F := hf.toLp f
  refine (Lp.memLp (velocityMomentCLM ψL F)).ae_eq ?_
  have he : ∀ᵐ x ∂(volume : Measure X), (fun v ↦ F (x, v)) =ᵐ[volume] fun v ↦ f (x, v) :=
    Measure.ae_ae_of_ae_prod hf.coeFn_toLp
  filter_upwards [velocityMomentCLM_apply_ae ψL F, he] with x hx hF
  rw [hx]
  apply integral_congr_ae
  filter_upwards [hF, ψ.coeFn_toLp two_ne_zero volume] with v hv hp
  rw [hv, hp]

/-- A derivative in the first variable of a tensor product falls on the first factor. -/
private theorem lineDeriv_schwartzTensor_position (φ : 𝓢(X, ℝ)) (ψ : 𝓢(Y, ℝ)) (d : X) :
    ∂_{((d, 0) : P)} (schwartzTensor φ ψ) = schwartzTensor (∂_{d} φ) ψ := by
  ext z
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_schwartzTensor, schwartzTensor_apply,
    map_zero, mul_zero, add_zero]

/-- Testing a weak spatial derivative against a fixed Schwartz velocity
function commutes with the velocity integral. -/
theorem _root_.PDEResLib.HasWeakLineDeriv.velocityMoment {f g : P → ℝ} {d : X}
    (h : HasWeakLineDeriv volume ⊤ f (d, 0) g) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (ψ : 𝓢(Y, ℝ)) :
    HasWeakLineDeriv volume ⊤ (m f ψ) d (m g ψ) := by
  have hfM := memLp_velocityMoment hf ψ
  have hgM := memLp_velocityMoment hg ψ
  rw [hasWeakLineDeriv_iff_integral]
  refine ⟨?_, ?_, fun φ ↦ ?_⟩
  · exact hfM.locallyIntegrable (by norm_num) |>.locallyIntegrableOn _
  · exact hgM.locallyIntegrable (by norm_num) |>.locallyIntegrableOn _
  let : (volume : Measure P).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let u := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  let U := schwartzTensor u ψ
  let D := ∂_{d} u
  have he := h.integral_lineDerivOp_smul_eq_neg hf hg U
  rw [show ∂_{((d, 0) : P)} U = schwartzTensor D ψ from lineDeriv_schwartzTensor_position u ψ d]
    at he
  dsimp only [U] at he
  have hDF : MemLp (fun z : P ↦ D z.1 * ψ z.2) 2 volume :=
    (schwartzTensor D ψ).memLp 2 two_ne_zero (volume : Measure P)
  have hUG : MemLp (fun z : P ↦ u z.1 * ψ z.2) 2 volume :=
    U.memLp 2 two_ne_zero (volume : Measure P)
  have hF : Integrable (fun z : P ↦ f z * (D z.1 * ψ z.2)) volume := hf.integrable_mul hDF
  have hG : Integrable (fun z : P ↦ g z * (u z.1 * ψ z.2)) volume := hg.integrable_mul hUG
  have h₁ := integral_mul_velocityMoment f D ψ hF
  have h₂ := integral_mul_velocityMoment g u ψ hG
  simp only [smul_eq_mul, schwartzTensor_apply] at he ⊢
  have e₁ : (∫ z : P, (D z.1 * ψ z.2) * f z) = ∫ x, fderiv ℝ φ x d * m f ψ x := by
    simp_rw [mul_comm (D _ * ψ _) (f _)]
    exact h₁
  have e₂ : (∫ z : P, (u z.1 * ψ z.2) * g z) = ∫ x, φ x * m g ψ x := by
    simp_rw [mul_comm (u _ * ψ _) (g _)]
    exact h₂
  rw [e₁, e₂] at he
  exact he

/-- If a spatial scalar field has a weak derivative, multiplying it by a
fixed square-integrable velocity profile preserves that spatial derivative. -/
theorem _root_.PDEResLib.HasWeakLineDeriv.velocityTensor {f g : X → ℝ} {d : X}
    (h : HasWeakLineDeriv volume ⊤ f d g) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) {ψ : Y → ℝ} (hψ : MemLp ψ 2 volume) :
    HasWeakLineDeriv volume ⊤ (fun z : P ↦ f z.1 * ψ z.2) (d, 0)
      (fun z : P ↦ g z.1 * ψ z.2) := by
  have hF : MemLp (fun z : P ↦ f z.1 * ψ z.2) 2 volume := hf.mul_prod (by norm_num) hψ
  have hG : MemLp (fun z : P ↦ g z.1 * ψ z.2) 2 volume := hg.mul_prod (by norm_num) hψ
  rw [hasWeakLineDeriv_iff_integral]
  refine ⟨hF.locallyIntegrable (by norm_num) |>.locallyIntegrableOn _,
    hG.locallyIntegrable (by norm_num) |>.locallyIntegrableOn _, fun φ ↦ ?_⟩
  let : (volume : Measure P).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let φS := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  let dφ := ∂_{((d, 0) : P)} φS
  have hφ₂ : MemLp (φ : P → ℝ) 2 volume :=
    φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hd₂ : MemLp (fun z : P ↦ fderiv ℝ φ z (d, 0)) 2 volume := by
    have he : (dφ : P → ℝ) = fun z ↦ fderiv ℝ φ z (d, 0) :=
      funext fun z ↦ SchwartzMap.lineDerivOp_apply_eq_fderiv (d, 0) φS z
    have h := dφ.memLp 2 two_ne_zero (volume : Measure P)
    rwa [he] at h
  have iF : Integrable (fun z : P ↦ fderiv ℝ φ z (d, 0) * (f z.1 * ψ z.2)) volume :=
    hd₂.integrable_mul hF
  have iG : Integrable (fun z : P ↦ φ z * (g z.1 * ψ z.2)) volume := hφ₂.integrable_mul hG
  simp only [smul_eq_mul]
  change (∫ z : P, fderiv ℝ φ z (d, 0) * (f z.1 * ψ z.2) ∂((volume : Measure X).prod volume)) =
    -(∫ z : P, φ z * (g z.1 * ψ z.2) ∂((volume : Measure X).prod volume))
  rw [integral_prod_symm _ iF, integral_prod_symm _ iG, ← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun v ↦ by
    let S : X → P := fun x ↦ (x, v)
    have hSmooth : ContDiff ℝ ∞ (fun x : X ↦ φ (x, v)) :=
      φ.contDiff.comp (contDiff_id.prodMk contDiff_const)
    have hComp : HasCompactSupport (fun x : X ↦ φ (x, v)) :=
      TimeDependent.hasCompactSupport_prodMk_left
        (φ.hasCompactSupport.comp_homeomorph (Homeomorph.prodComm Y X)) v
    let χ : 𝓓((⊤ : Opens X), ℝ) := ⟨fun x ↦ φ (x, v), hSmooth, hComp, by simp⟩
    have hd (x : X) : fderiv ℝ χ x d = fderiv ℝ φ (x, v) (d, 0) := by
      let J := ContinuousLinearMap.inl ℝ X Y
      have hJ : HasFDerivAt S J x := by
        simpa [S, J] using (J.hasFDerivAt (x := x)).add_const (0, v)
      exact congrArg (fun L : X →L[ℝ] ℝ ↦ L d)
        ((φ.contDiff.differentiable (by simp) (x, v)).hasFDerivAt.comp x hJ).fderiv
    have he := ((hasWeakLineDeriv_iff_integral.mp h).2.2 χ)
    simp only [smul_eq_mul, hd] at he
    change (∫ x, fderiv ℝ φ (x, v) (d, 0) * f x) = -(∫ x, φ (x, v) * g x) at he
    change (∫ x, fderiv ℝ φ (x, v) (d, 0) * (f x * ψ v)) =
      -(∫ x, φ (x, v) * (g x * ψ v))
    simp_rw [← mul_assoc, integral_mul_const, he, neg_mul]

/-- A velocity derivative of a tensor acts only on its velocity factor. -/
theorem _root_.PDEResLib.HasWeakLineDeriv.spatialTensor {f g : Y → ℝ} {d : Y}
    (h : HasWeakLineDeriv volume ⊤ f d g) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) {ψ : X → ℝ} (hψ : MemLp ψ 2 volume) :
    HasWeakLineDeriv volume ⊤ (fun z : P ↦ ψ z.1 * f z.2) (0, d)
      (fun z : P ↦ ψ z.1 * g z.2) := by
  let : (volume : Measure (X × Y)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure (Y × X)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let L := ContinuousLinearEquiv.prodComm ℝ X Y
  have h' := (h.velocityTensor hf hg hψ).comp_continuousLinearEquiv
    (μ := (volume : Measure P)) L (w := (0, d))
  have hTop : Opens.comap ⟨L, L.continuous⟩ (⊤ : Opens (Y × X)) = ⊤ := by
    ext z
    simp
  rw [hTop] at h'
  change HasWeakLineDeriv volume ⊤ (fun z : P ↦ f z.2 * ψ z.1) (0, d)
    (fun z : P ↦ g z.2 * ψ z.1) at h'
  simpa only [mul_comm] using h'

end KineticTheory.Boltzmann
