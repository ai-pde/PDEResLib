import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.CancellationLemma.CancellationMultiplier
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable
import Mathlib.Analysis.Fourier.Convolution

/-!
# Fourier representation of the cutoff cancellation pairing

The cancellation kernel acts by convolution on the partner input. Pairing
that convolution with a Schwartz test product gives the Fourier expression
used to estimate the product-difference term.
-/

open MeasureTheory Set Metric PDEResLib
open scoped Convolution ENNReal FourierTransform NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The convolution pairing in He, Lemma 2.1, Step 2. An integrable
cancellation kernel is sufficient for the Fourier representation. -/
theorem integral_cancellation_convolution_mul_eq {d : ℕ}
    {S g : Vel d → ℂ} (hS : Integrable S) (hg : Integrable g) (f : 𝓢(Vel d, ℂ)) :
    (∫ v, (S ⋆[ContinuousLinearMap.mul ℂ ℂ] g) v * f v) =
      ∫ ξ, (𝓕 S ξ * 𝓕 g ξ) * 𝓕⁻ (f : Vel d → ℂ) ξ := by
  let Q := S ⋆[ContinuousLinearMap.mul ℂ ℂ] g
  have hQ : Integrable Q := hS.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg
  let F : 𝓢(Vel d, ℂ) := 𝓕⁻ f
  have hF : (F : Vel d → ℂ) = 𝓕⁻ (f : Vel d → ℂ) := SchwartzMap.fourierInv_coe _
  have hInv : 𝓕 (F : Vel d → ℂ) = f := by
    rw [← SchwartzMap.fourier_coe]
    exact congrArg (fun u : 𝓢(Vel d, ℂ) => (u : Vel d → ℂ))
      (FourierTransform.fourier_fourierInv_eq f)
  calc
    _ = ∫ ξ, 𝓕 Q ξ * F ξ := by
      rw [FourierL2.integral_fourier_mul_eq hQ F.integrable, hInv]
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      change 𝓕 (S ⋆[ContinuousLinearMap.mul ℂ ℂ] g) ξ * F ξ = _
      rw [Real.fourier_mul_convolution_eq hS hg ξ, hF]

/-- The physical cutoff cancellation pairing in terms of the angular
integral of Fourier contraction differences. -/
theorem HasAngularTailBound.integral_cancellationKernel_convolution_mul_eq
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi / 2)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d => (φ ‖z‖ : ℂ)))
    {g : Vel d → ℂ} (hg : Integrable g) (f : 𝓢(Vel d, ℂ)) :
    let S : Vel d → ℂ := fun z => (cancellationKernel d (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)
    let Φ : Vel d → ℂ := fun z => (φ ‖z‖ : ℂ)
    (∫ v, (S ⋆[ContinuousLinearMap.mul ℂ ℂ] g) v * f v) =
      ∫ ξ, ((UnitSphereArea.unitSphereArea (d - 1) : ℂ) * (∫ θ in Ioc ε (Real.pi / 2),
        (Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) •
        (𝓕 Φ (Real.cos (θ / 2) • ξ) - 𝓕 Φ ξ))) * 𝓕 g ξ * 𝓕⁻ (f : Vel d → ℂ) ξ := by
  intro S Φ
  have hS : Integrable S := h.integrable_cancellationKernel hε hεπ φ hφ hΦ
  change (∫ v, (S ⋆[ContinuousLinearMap.mul ℂ ℂ] g) v * f v) = _
  rw [integral_cancellation_convolution_mul_eq hS hg f]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have hsymbol := h.fourier_cancellationKernel_apply hε hεπ φ hφ hΦ ξ
  change 𝓕 S ξ = _ at hsymbol
  dsimp only
  rw [hsymbol]

/-- At a fixed partner velocity, the signed product-difference term is
the pairing with the cutoff cancellation kernel. The factor `p` may be
the product of the lower input block and the test block. -/
theorem integral_cutoff_productDifference_eq_cancellationKernel
    {d : ℕ} (hd : 2 ≤ d) {K : CollisionKernel d} (hK : IsForwardSupported K)
    (hb : Measurable K.ang) {ε : ℝ} (hε : 0 ≤ ε)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (vs : Vel d) {p : Vel d → ℝ} (hp : Measurable p) :
    let μ := (volume : Measure (Vel d)).prod (sphereMeasure d)
    let W := fun x : Vel d × sphere (0 : Vel d) 1 =>
      φ ‖x.1 - vs‖ * (K.angularTruncation ε).ang (⟪x.1 - vs, x.2⟫ / ‖x.1 - vs‖)
    Integrable (fun x => W x * p (postVel x.1 vs x.2)) μ →
    Integrable (fun x => W x * p x.1) μ →
      (∫ v, ∫ σ : sphere (0 : Vel d) 1, W (v, σ) * (p (postVel v vs σ) - p v)
          ∂sphereMeasure d) =
        ∫ v, p v * cancellationKernel d (fun u t => φ u * K.ang t) ε ‖v - vs‖ := by
  intro μ W hgain hloss
  let B (u t : ℝ) := if t < 0 then 0 else φ u * K.ang t
  have hB : Measurable (Function.uncurry B) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
      ((hφ.comp measurable_fst).mul (hb.comp measurable_snd))
  have hforward (u t : ℝ) (ht : t < 0) : B u t = 0 := if_pos ht
  have hW (v : Vel d) (σ : sphere (0 : Vel d) 1) :
      angularTruncation B ε ‖v - vs‖ (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) = W (v, σ) := by
    let t := ⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖
    change angularTruncation B ε ‖v - vs‖ t = φ ‖v - vs‖ * (K.angularTruncation ε).ang t
    have hguard : B ‖v - vs‖ t = φ ‖v - vs‖ * K.ang t := by
      by_cases ht : t < 0
      · have hlo : -1 ≤ t :=
          (abs_le.mp (abs_inner_div_norm_le_one (v - vs) (norm_eq_of_mem_sphere σ))).1
        simp [B, ht, hK.ang_eq_zero ⟨hlo, ht⟩]
      · exact if_neg ht
    simp only [angularTruncation, CollisionKernel.angularTruncation, hguard]
    split_ifs <;> simp
  have he := integral_angularTruncation_postVel_sub_eq hd hB hforward hε hp vs
    (hgain.congr (ae_of_all _ fun x => by dsimp only; rw [hW x.1 x.2]))
    (hloss.congr (ae_of_all _ fun x => by dsimp only; rw [hW x.1 x.2]))
  simp_rw [hW] at he
  refine he.trans ?_
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  congr 1
  unfold cancellationKernel
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hε, hθ.1, Real.pi_pos], hθ.2⟩
  simp [cancellationIntegrand, B, not_lt.mpr hcos]

/-- A bounded velocity factor is integrable against the signed radial
profile and the angularly truncated kernel at fixed partner velocity. -/
theorem HasAngularTailBound.integrable_cutoff_mul_bounded
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d => (φ ‖z‖ : ℂ)))
    (vs : Vel d) {p : Vel d × sphere (0 : Vel d) 1 → ℝ} (hp : Measurable p)
    {M : ℝ} (hM : ∀ x, |p x| ≤ M) :
    Integrable (fun x : Vel d × sphere (0 : Vel d) 1 =>
      φ ‖x.1 - vs‖ * (K.angularTruncation ε).ang (⟪x.1 - vs, x.2⟫ / ‖x.1 - vs‖) * p x)
      ((volume : Measure (Vel d)).prod (sphereMeasure d)) := by
  let X := Vel d × sphere (0 : Vel d) 1
  let B (x : X) := (K.angularTruncation ε).ang (⟪x.1 - vs, x.2⟫ / ‖x.1 - vs‖)
  let A := C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) * ε ^ (-2 * s))
  let Φ (v : Vel d) := φ ‖v - vs‖
  let W (x : X) := Φ x.1 * B x * p x
  have hB : Measurable B :=
    (K.measurable_angularTruncation_ang h.measurable_ang ε).comp (by fun_prop)
  have hΦm : Measurable Φ := hφ.comp (by fun_prop)
  have hΦi : Integrable (fun v => ‖Φ v‖) := by
    simpa only [Φ, Complex.norm_real] using hΦ.norm.comp_sub_right vs
  have hW : Measurable W := ((hΦm.comp measurable_fst).mul hB).mul hp
  refine ⟨hW.aestronglyMeasurable, ?_⟩
  change HasFiniteIntegral W (volume.prod (sphereMeasure d))
  rw [hasFiniteIntegral_iff_norm]
  have hnorm : AEMeasurable (Function.uncurry fun v σ => ENNReal.ofReal ‖W (v, σ)‖)
      (volume.prod (sphereMeasure d)) := hW.norm.ennreal_ofReal.aemeasurable
  rw [← lintegral_lintegral hnorm]
  have hsmall : ∀ᵐ v : Vel d ∂volume, ∫⁻ σ, ENNReal.ofReal (B (v, σ)) ∂sphereMeasure d ≤ A := by
    have hdim : Nontrivial (Vel d) := by
      letI : NeZero d := ⟨by omega⟩
      infer_instance
    filter_upwards [Measure.ae_ne volume vs] with v hv
    let e := ‖v - vs‖⁻¹ • (v - vs)
    have he : ‖e‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hv)
    simpa only [B, e, inner_div_norm_eq_inner_inv_smul] using
      h.lintegral_sphere_angularTruncation_le hd he hε
  have hi : (∫⁻ v, ∫⁻ σ, ENNReal.ofReal ‖W (v, σ)‖ ∂sphereMeasure d) ≤
      ∫⁻ v, ENNReal.ofReal M * A * ENNReal.ofReal ‖Φ v‖ := by
    apply lintegral_mono_ae
    filter_upwards [hsmall] with v hv
    have hpt (σ : sphere (0 : Vel d) 1) :
        ENNReal.ofReal ‖W (v, σ)‖ ≤
          (ENNReal.ofReal M * ENNReal.ofReal ‖Φ v‖) * ENNReal.ofReal (B (v, σ)) := by
      have hK : 0 ≤ B (v, σ) := (K.angularTruncation ε).ang_nonneg _
      have hm : 0 ≤ M := (abs_nonneg _).trans (hM (v, σ))
      simp only [W, norm_mul, Real.norm_of_nonneg hK, Real.norm_eq_abs]
      rw [← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_mul (mul_nonneg hm (abs_nonneg _))]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left (hM _) (mul_nonneg (abs_nonneg _) hK)).trans_eq (by ring))
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ (by finiteness)]
    exact (mul_le_mul_right hv _).trans_eq (by ac_rfl)
  refine hi.trans_lt ?_
  rw [lintegral_const_mul' _ _ (by dsimp [A]; finiteness)]
  apply ENNReal.mul_lt_top (by dsimp [A]; finiteness)
  have hf := hΦi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hf
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hf

/-- Fourier representation of the cutoff product-difference term after
integrating the partner velocity. The gain and loss integrability follow
from the angular tail and the bounded Schwartz test product. -/
theorem HasAngularTailBound.integral_cutoff_productDifference_eq_fourier
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hforward : IsForwardSupported K) (hd : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi / 2)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d => (φ ‖z‖ : ℂ)))
    {g p : Vel d → ℝ} (hg : Integrable g) (hp : Measurable p)
    (P : 𝓢(Vel d, ℂ)) (hP : ∀ v, P v = (p v : ℂ)) :
    let W := fun (vs : Vel d) (x : Vel d × sphere (0 : Vel d) 1) =>
      φ ‖x.1 - vs‖ * (K.angularTruncation ε).ang (⟪x.1 - vs, x.2⟫ / ‖x.1 - vs‖)
    let Φ : Vel d → ℂ := fun z => (φ ‖z‖ : ℂ)
    let G : Vel d → ℂ := fun v => (g v : ℂ)
    (↑(∫ vs, g vs * ∫ v, ∫ σ : sphere (0 : Vel d) 1,
        W vs (v, σ) * (p (postVel v vs σ) - p v) ∂sphereMeasure d) : ℂ) =
      ∫ ξ, ((UnitSphereArea.unitSphereArea (d - 1) : ℂ) * (∫ θ in Ioc ε (Real.pi / 2),
        (Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) •
        (𝓕 Φ (Real.cos (θ / 2) • ξ) - 𝓕 Φ ξ))) * 𝓕 G ξ * 𝓕⁻ (P : Vel d → ℂ) ξ := by
  intro W Φ G
  let M := SchwartzMap.seminorm ℝ 0 0 P
  have hM (v : Vel d) : |p v| ≤ M := by
    have hnorm := SchwartzMap.norm_le_seminorm ℝ P v
    rwa [hP, Complex.norm_real, Real.norm_eq_abs] at hnorm
  let μ := (volume : Measure (Vel d)).prod (sphereMeasure d)
  have hW (vs : Vel d) :
      Integrable (fun x => W vs x * p (postVel x.1 vs x.2)) μ ∧
        Integrable (fun x => W vs x * p x.1) μ := by
    have hpost : Measurable (fun x : Vel d × sphere (0 : Vel d) 1 => postVel x.1 vs x.2) := by
      unfold postVel
      fun_prop
    exact ⟨h.integrable_cutoff_mul_bounded hd hε hφ hΦ vs (hp.comp hpost) (fun _ => hM _),
      h.integrable_cutoff_mul_bounded hd hε hφ hΦ vs (hp.comp measurable_fst) (fun _ => hM _)⟩
  let S₀ (z : Vel d) := cancellationKernel d (fun u t => φ u * K.ang t) ε ‖z‖
  let S (z : Vel d) : ℂ := ↑(S₀ z)
  have hS : Integrable S := h.integrable_cancellationKernel hε hεπ φ hφ hΦ
  have hG : Integrable G := by
    exact Complex.ofRealCLM.integrable_comp hg
  rw [← h.integral_cancellationKernel_convolution_mul_eq hε hεπ φ hφ hΦ hG P]
  change _ = ∫ v, (S ⋆[ContinuousLinearMap.mul ℂ ℂ] G) v * P v
  have hterm : Integrable (fun x : Vel d × Vel d => G x.2 * S (x.1 - x.2) * P x.1)
      (volume.prod volume) := by
    have hi := hG.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hS
    have hb : ∀ᵐ x : Vel d × Vel d ∂(volume.prod volume), ‖P x.1‖ ≤ M :=
      ae_of_all _ fun x => by
        rw [hP, Complex.norm_real, Real.norm_eq_abs]
        exact hM _
    exact hi.mul_bdd (g := fun x : Vel d × Vel d => P x.1)
      (P.continuous.measurable.comp measurable_fst).aestronglyMeasurable hb
  calc
    _ = ∫ vs, ∫ v, G vs * S (v - vs) * P v := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun vs => ?_)
      obtain ⟨hgain, hloss⟩ := hW vs
      have hv := integral_cutoff_productDifference_eq_cancellationKernel hd hforward
        h.measurable_ang hε.le φ hφ vs hp hgain hloss
      dsimp only at hv ⊢
      rw [hv, Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      dsimp only
      rw [hP, Complex.ofReal_mul]
      simp only [G, S, S₀]
      ring
    _ = ∫ v, ∫ vs, G vs * S (v - vs) * P v := by
      exact (integral_integral_swap hterm).symm
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      dsimp only
      rw [integral_mul_const]
      congr 1
      rw [← (volume.measurePreserving_sub_left v).integral_comp
        (MeasurableEquiv.subLeft v).measurableEmbedding (fun z => G z * S (v - z))]
      simp [convolution_def, mul_comm]

end KineticTheory.Boltzmann.NonCutoff
