import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.SignTestTimeApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.NegativePartApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.NonNegativity
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian

/-! # The negative-part time energy in (7.15) -/

open Filter MeasureTheory Set PDEResLib PDEResLib.TimeDependent
open scoped ENNReal Topology Interval InnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Almost-everywhere convergence and the stated growth bounds imply $L^2$ convergence after
applying a continuous map. -/
theorem tendsto_eLpNorm_continuous_of_ae_and_growth
    {X E F : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (P : E → F)
    (hP : Continuous P) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖P x‖ ≤ C * ‖x‖)
    {u : ℕ → X → E} {v : X → E} (hu : ∀ n, MemLp (u n) 2 ν) (hv : MemLp v 2 ν)
    (hae : ∀ᵐ x ∂ν, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (ht : Tendsto (fun n => eLpNorm (u n - v) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => P (u n x) - P (v x)) 2 ν) atTop (𝓝 0) := by
  let a (n : ℕ) (x : X) := ‖P (u n x) - P (v x)‖
  let b (n : ℕ) (x : X) := C * ‖u n x - v x‖
  let c (x : X) := 2 * C * ‖v x‖
  have hA (n : ℕ) : AEStronglyMeasurable (a n) ν :=
    ((hP.comp_aestronglyMeasurable (hu n).1).sub (hP.comp_aestronglyMeasurable hv.1)).norm
  have hAt : ∀ᵐ x ∂ν, Tendsto (fun n => a n x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    simpa only [a, Function.comp_apply, sub_self, norm_zero] using
      (((hP.tendsto _).comp hx).sub_const (P (v x))).norm
  have hb : Tendsto (fun n => eLpNorm (b n) 2 ν) atTop (𝓝 0) := by
    have hbe (n : ℕ) : eLpNorm (b n) 2 ν = ‖C‖ₑ * eLpNorm (u n - v) 2 ν := by
      change eLpNorm (C • (fun x => ‖(u n - v) x‖)) 2 ν = _
      rw [eLpNorm_const_smul, eLpNorm_norm]
    simp_rw [hbe]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ‖C‖ₑ) ht (Or.inr enorm_ne_top)
  have hbound' (n : ℕ) : ∀ᵐ x ∂ν, |a n x| ≤ |c x| + |b n x| := by
    filter_upwards with x
    have h₁ : ‖u n x‖ ≤ ‖u n x - v x‖ + ‖v x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u n x - v x) (v x)
    have h₂ := (norm_sub_le _ _).trans (add_le_add (hbound (u n x)) (hbound (v x)))
    have h₃ := mul_le_mul_of_nonneg_left h₁ hC
    simp only [a, b, c, abs_of_nonneg (by positivity : 0 ≤ 2 * C * ‖v x‖),
      abs_of_nonneg (mul_nonneg hC (norm_nonneg _)), abs_of_nonneg (norm_nonneg _)]
    linarith only [h₂, h₃]
  simpa only [a, eLpNorm_norm] using tendsto_eLpNorm_zero_of_vanishing_error
    (hv.norm.const_mul (2 * C)) hA hAt hb hbound'

/-- An energy with a continuous gradient can be differentiated against
the dual derivative when its gradient lifts to the dissipation space. -/
theorem energy_eq_integral_of_memW_of_gradient {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {G : GelfandTriple V H} {T : ℝ} {u : ℝ → V} {w : ℝ → StrongDual ℝ V}
    (hT : 0 < T) (h : G.MemW 0 T 2 2 u w)
    (energy : H → ℝ) (grad : H → H) (hgrad : Continuous grad)
    (hDeriv : ∀ x, HasFDerivAt energy ((innerSL ℝ) (grad x)) x)
    (P : V → V) (hP : Continuous P) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖P x‖ ≤ C * ‖x‖)
    (hι : ∀ v, G.ι (P v) = grad (G.ι v)) :
    ∀ t ∈ Icc 0 T, energy (G.continuousRep 0 T u t) -
      energy (G.continuousRep 0 T u 0) = ∫ τ in 0..t, w τ (P (u τ)) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  obtain ⟨v, v', z, hdv, hcv, hvt, hzt⟩ := exists_sign_test_time_approximation hT h
  have hv (n : ℕ) : MemLp (v n) 2 ν := memLp_of_continuousOn_Icc (hcv n).1
  have hz (n : ℕ) : MemLp (z n) 2 ν := memLp_of_continuousOn_Icc (hcv n).2.2
  have hVM := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun n => (hv n).1) h.memLp.1 hvt
  obtain ⟨ns, hns, hae⟩ := hVM.exists_seq_tendsto_ae
  let B : V →L[ℝ] StrongDual ℝ V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  let W (t : ℝ) := w t (P (u t))
  let Wₙ (n : ℕ) (t : ℝ) := z (ns n) t (P (v (ns n) t))
  let e (t : ℝ) := energy (G.continuousRep 0 T u t)
  let eₙ (n : ℕ) (t : ℝ) := energy (G.ι (v (ns n) t))
  have hPmem {f : ℝ → V} (hf : MemLp f 2 ν) : MemLp (fun t => P (f t)) 2 ν :=
    (hf.norm.const_mul C).of_le (hP.comp_aestronglyMeasurable hf.1) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
      exact hbound _)
  have hPt := tendsto_eLpNorm_continuous_of_ae_and_growth P hP hC hbound
    (fun n => hv (ns n)) h.memLp hae (hvt.comp hns.tendsto_atTop)
  have hWt : Integrable W ν :=
    (integrable_bilin_of_memLp B (hPmem h.memLp) h.memLp_deriv).1
  have hpart (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun n => ∫ τ in 0..t, Wₙ n τ) atTop (𝓝 (∫ τ in 0..t, W τ)) := by
    let νt := volume.restrict (Ioo (0 : ℝ) t)
    have hle : νt ≤ ν := Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
    have hp : Tendsto (fun n => eLpNorm (fun τ => P (v (ns n) τ) - P (u τ)) 2 νt)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hPt (fun _ => bot_le)
        (fun _ => eLpNorm_mono_measure _ hle)
    have hz' : Tendsto (fun n => eLpNorm (z (ns n) - w) 2 νt) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hzt.comp hns.tendsto_atTop)
        (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hle)
    have hh := tendsto_integral_bilin_of_tendsto_eLpNorm B
      (fun n => (hPmem (hv (ns n))).mono_measure hle) ((hPmem h.memLp).mono_measure hle)
      (fun n => (hz (ns n)).mono_measure hle) (h.memLp_deriv.mono_measure hle) hp hz'
    simpa only [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, νt,
      B, W, Wₙ, ContinuousLinearMap.apply_apply] using hh
  have hident (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      eₙ n t - eₙ n 0 = ∫ τ in 0..t, Wₙ n τ := by
    have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hd τ hτ := G.ι.hasFDerivAt.comp_hasDerivAt τ ((hdv (ns n) τ (hsub hτ)).1)
    have hc := G.ι.continuous.comp_continuousOn ((hcv (ns n)).2.1.mono hsub)
    have heC : ContinuousOn (fun τ => grad (G.ι (v (ns n) τ))) (uIcc 0 t) :=
      (hgrad.comp G.ι.continuous).comp_continuousOn ((hcv (ns n)).1.mono hsub)
    have heD (τ : ℝ) (hτ : τ ∈ uIcc 0 t) :
        HasDerivAt (eₙ n) ⟪grad (G.ι (v (ns n) τ)), G.ι (v' (ns n) τ)⟫_ℝ τ :=
      (hDeriv _).comp_hasDerivAt τ (hd τ hτ)
    have he :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt heD ((heC.inner hc).intervalIntegrable)
    rw [← he]
    apply intervalIntegral.integral_congr
    intro τ hτ
    change ⟪grad (G.ι (v (ns n) τ)), G.ι (v' (ns n) τ)⟫_ℝ =
      z (ns n) τ (P (v (ns n) τ))
    rw [← hι, ← (hdv (ns n) τ (hsub hτ)).2, GelfandTriple.jι_apply, real_inner_comm]
  have hec : Continuous energy :=
    continuous_iff_continuousAt.mpr fun x => (hDeriv x).continuousAt
  have heLim : ∀ᵐ t ∂ν, t ∈ Ioo 0 T ∧ Tendsto (fun n => eₙ n t) atTop (𝓝 (e t)) := by
    filter_upwards [hae, h.continuousRep_ae_eq hT, ae_restrict_mem measurableSet_Ioo]
      with t ht hr ht'
    refine ⟨ht', ?_⟩
    change Tendsto (fun n => eₙ n t) atTop (𝓝 (energy (G.continuousRep 0 T u t)))
    rw [hr]
    exact ((hec.comp G.ι.continuous).tendsto (u t)).comp ht
  have hν : ν ≠ 0 := by
    intro he
    have hh := congrArg (fun m : Measure ℝ => m Set.univ) he
    simp [ν, Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero, not_le.mpr hT] at hh
  letI : NeBot (ae ν) := ae_neBot.mpr hν
  obtain ⟨a, ha, halim⟩ := heLim.exists
  let F (t : ℝ) := ∫ τ in 0..t, W τ
  have hFTC : e =ᵐ[ν] fun t => e a + F t - F a := by
    filter_upwards [heLim] with t ht
    have h₁ := ht.2.sub halim
    have h₂ := (hpart t (Ioo_subset_Icc_self ht.1)).sub (hpart a (Ioo_subset_Icc_self ha))
    have heq := tendsto_nhds_unique h₁ (h₂.congr fun n => by
      rw [← hident n t (Ioo_subset_Icc_self ht.1), ← hident n a (Ioo_subset_Icc_self ha)]
      ring)
    change e t - e a = F t - F a at heq
    linarith only [heq]
  have hFc : ContinuousOn F (Icc 0 T) := by
    have hWi : IntegrableOn W (uIcc (0 : ℝ) T) := by
      rw [uIcc_of_le hT.le, IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
      exact hWt
    simpa only [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval hWi
  have heq := TimeDependent.eqOn_Icc_of_ae_eq hT
    (hec.comp_continuousOn (h.continuousOn_continuousRep hT))
    ((continuousOn_const.add hFc).sub continuousOn_const) hFTC
  intro t ht
  have h₀ := heq (left_mem_Icc.mpr hT.le)
  have h₁ := heq ht
  change e 0 = e a + F 0 - F a at h₀
  change e t = e a + F t - F a at h₁
  have hF₀ : F 0 = 0 := intervalIntegral.integral_same
  change e t - e 0 = F t
  linarith only [h₀, h₁, hF₀]

/-- The signed negative-part energy identity on the real (L²) pivot. -/
theorem negativePartEnergy_eq_integral_of_memW {X V : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {G : GelfandTriple V (Lp ℝ 2 μ)} {T : ℝ} {u : ℝ → V} {w : ℝ → StrongDual ℝ V}
    (hT : 0 < T) (h : G.MemW 0 T 2 2 u w)
    (P : V → V) (hP : Continuous P) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖P x‖ ≤ C * ‖x‖)
    (hι : ∀ v, G.ι (P v) = signedNegativePartL2 (G.ι v)) :
    ∀ t ∈ Icc 0 T, negativePartEnergy (G.continuousRep 0 T u t) -
      negativePartEnergy (G.continuousRep 0 T u 0) = ∫ τ in 0..t, w τ (P (u τ)) :=
  energy_eq_integral_of_memW_of_gradient hT h negativePartEnergy signedNegativePartL2
    lipschitzWith_signedNegativePartL2.continuous hasFDerivAt_negativePartEnergy P hP hC hbound hι

end KineticTheory.Boltzmann.AMSY
