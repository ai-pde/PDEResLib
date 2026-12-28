import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedInput.SeparatedCutoffAssembly
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedInput.TaylorRemainderBound

/-!
# Cutoff bound for the separated input difference with a bounded weight

This is the (L^1) partner pairing in the first step of He, Lemma 2.1.
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The cutoff `D₁` estimate of He, Lemma 2.1, for a kinetic profile with
`|φ(u)| ≤ M u^{-2s}`. The partner velocity is integrated in `L¹`. -/
theorem HasAngularTailBound.enorm_partnerInputDifference_le_of_weighted_bound
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφi : Integrable (fun z : Vel d ↦ (φ ‖z‖ : ℂ)))
    {M : ℝ} (hM : 0 ≤ M) (hΦ : ∀ u > 0, |φ u| ≤ M * u ^ (-2 * s))
    {g : Vel d → ℝ} (hg : AEMeasurable g volume) (H : 𝓢(Vel d, ℝ)) (T : 𝓢(Vel d, ℂ)) :
    ‖partnerInputDifference (K.angularTruncation ε) φ g H T‖ₑ ≤
      ENNReal.ofReal M * displacementConst d s C * (eLpNorm g 1 volume * eLpNorm T 2 volume) *
        (ENNReal.ofReal (2 ^ (1 - s) * r ^ (2 - 2 * s)) *
          eLpNorm (fderiv ℝ (fderiv ℝ H)) 2 volume +
          2 * ENNReal.ofReal (2 ^ s * r ^ (-2 * s)) * eLpNorm H 2 volume) := by
  let X := Vel d × sphere (0 : Vel d) 1
  let w (vs : Vel d) (x : X) := postVel x.1 vs x.2
  let B (vs : Vel d) (x : X) := φ ‖x.1 - vs‖ * (K.angularTruncation ε).ang
    (⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖)
  let μ : Measure X := volume.prod (sphereMeasure d)
  let I (vs : Vel d) (x : X) := (B vs x * (H x.1 - H (w vs x))) • T (w vs x)
  -- The near (Taylor) and far (endpoint) contributions at a fixed partner velocity.
  let A₁ := ENNReal.ofReal M *
    (displacementConst d s C * ENNReal.ofReal (2 ^ (1 - s) * r ^ (2 - 2 * s))) *
    (eLpNorm (fderiv ℝ (fderiv ℝ H)) 2 volume * eLpNorm T 2 volume)
  let A₂ := ENNReal.ofReal M *
    (2 * displacementConst d s C * ENNReal.ofReal (2 ^ s * r ^ (-2 * s))) *
    (eLpNorm H 2 volume * eLpNorm T 2 volume)
  have hpoint (vs : Vel d) : ‖∫ x, I vs x ∂μ‖ₑ ≤ A₁ + A₂ := by
    let E : Set X := {x | ‖w vs x - x.1‖ ≤ r}
    let D := E.indicator (I vs)
    let F := Eᶜ.indicator (I vs)
    have hw : Continuous (w vs) := by
      change Continuous (fun x : Vel d × sphere (0 : Vel d) 1 ↦ postVel x.1 vs x.2)
      unfold postVel
      fun_prop
    have hE : MeasurableSet E :=
      measurableSet_le ((hw.sub continuous_fst).norm.measurable) measurable_const
    have hInt (a : X → ℝ) (ha : Measurable a) {U : ℝ} (hU : ∀ x, |a x| ≤ U) :
        Integrable (fun x ↦ (B vs x * a x) • T (w vs x)) μ := by
      have hI := h.integrable_cutoff_mul_bounded hd hε hφ hφi vs ha hU
      refine ((hI.ofReal (𝕜 := ℂ)).mul_bdd (T.continuous.comp hw).aestronglyMeasurable
        (ae_of_all _ fun x ↦ SchwartzMap.norm_le_seminorm ℝ T (w vs x))).congr ?_
      exact ae_of_all _ fun _ ↦ rfl
    have hi : Integrable (I vs) μ := by
      apply hInt _ ((H.continuous.comp continuous_fst).sub (H.continuous.comp hw)).measurable
        (U := 2 * SchwartzMap.seminorm ℝ 0 0 H)
      intro x
      rw [← Real.norm_eq_abs]
      change ‖H x.1 - H (w vs x)‖ ≤ _
      exact (norm_sub_le _ _).trans (by
        linarith [SchwartzMap.norm_le_seminorm ℝ H x.1,
          SchwartzMap.norm_le_seminorm ℝ H (w vs x)])
    let J (x : X) := if x ∈ E then fderiv ℝ H (w vs x) (x.1 - w vs x) else 0
    let Hd := SchwartzMap.fderivCLM ℝ (Vel d) ℝ H
    have hJ : Measurable J := by
      apply Measurable.ite hE ?_ measurable_const
      change Measurable (fun x ↦ Hd (w vs x) (x.1 - w vs x))
      exact ((Hd.continuous.comp hw).clm_apply (continuous_fst.sub hw)).measurable
    have hj : Integrable (fun x ↦ (B vs x * J x) • T (w vs x)) μ := by
      apply hInt _ hJ (U := SchwartzMap.seminorm ℝ 0 0 Hd * r)
      intro x
      by_cases hx : x ∈ E
      · rw [show J x = Hd (w vs x) (x.1 - w vs x) by
          dsimp only [J]
          rw [ite_eq_left hx]
          rfl, ← Real.norm_eq_abs]
        exact ((Hd (w vs x)).le_opNorm _).trans (mul_le_mul
          (SchwartzMap.norm_le_seminorm ℝ Hd (w vs x))
          (by rw [norm_sub_rev]; exact hx) (norm_nonneg _) (by positivity))
      · simp only [J, ite_eq_right hx, abs_zero]
        exact mul_nonneg (apply_nonneg _ _) hr.le
    have hnear := (h.angularTruncation ε).enorm_integral_small_inputDifference_le
      (hforward.angularTruncation ε) hd hs vs hr hφ hM hΦ (H.smooth 2) T.continuous
    have hnear' : ‖∫ x, D x ∂μ‖ₑ ≤ A₁ := by
      have he (x : X) : D x =
          (B vs x * (if ‖w vs x - x.1‖ ≤ r then 1 else 0) *
            (H x.1 - H (w vs x))) • T (w vs x) := by
        by_cases hx : x ∈ E
        · have he : ‖w vs x - x.1‖ ≤ r := hx
          simp [D, Set.indicator_of_mem hx, I, he]
        · have he : ¬ ‖w vs x - x.1‖ ≤ r := hx
          simp [D, Set.indicator_of_notMem hx, he]
      have hje (x : X) : (B vs x * J x) • T (w vs x) =
          (B vs x * (if ‖w vs x - x.1‖ ≤ r then 1 else 0) *
            fderiv ℝ H (w vs x) (x.1 - w vs x)) • T (w vs x) := by
        by_cases hx : x ∈ E
        · have he : ‖w vs x - x.1‖ ≤ r := hx
          simp [J, hx, he]
        · have he : ¬ ‖w vs x - x.1‖ ≤ r := hx
          simp [J, hx, he]
      have hDi : Integrable D μ := hi.indicator hE
      rw [funext he] at hDi ⊢
      rw [funext hje] at hj
      have hb := hnear hDi hj
      have hm : AEStronglyMeasurable (fderiv ℝ (fderiv ℝ H)) (volume : Measure (Vel d)) :=
        (measurable_fderiv ℝ (fderiv ℝ H)).aestronglyMeasurable
      have hn : eLpNorm (fun v : Vel d ↦ ‖fderiv ℝ (fderiv ℝ H) v‖) 2 volume =
          eLpNorm (fderiv ℝ (fderiv ℝ H)) 2 volume :=
        eLpNorm_norm (μ := (volume : Measure (Vel d))) (p := 2)
          (fderiv ℝ (fderiv ℝ (H : Vel d → ℝ))) hm
      rw [hn] at hb
      dsimp only [X, B, w, μ]
      simpa only [A₁, mul_assoc] using hb
    have hfar : ‖∫ x, F x ∂μ‖ₑ ≤ A₂ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [lintegral_prod _ (hi.indicator hE.compl).aestronglyMeasurable.eNorm]
      have hb := (h.angularTruncation ε).lintegral_large_inputDifference_le
        (hforward.angularTruncation ε) hd hs₀ hs vs hr hM hΦ
        (Complex.continuous_ofReal.comp H.continuous) T.continuous
      have hn : eLpNorm (Complex.ofReal ∘ (H : Vel d → ℝ)) 2 volume = eLpNorm H 2 volume :=
        eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp H.continuous).aestronglyMeasurable
          H.continuous.aestronglyMeasurable (ae_of_all _ fun v ↦ Complex.norm_real (H v))
      rw [hn] at hb
      refine (lintegral_mono fun v ↦ lintegral_mono fun σ ↦ ?_).trans hb
      · change ‖F (v, σ)‖ₑ ≤ _
        dsimp only [F]
        by_cases hx : (v, σ) ∈ E
        · have he : ¬ r < ‖postVel v vs σ - v‖ := not_lt_of_ge hx
          rw [Set.indicator_of_notMem (show (v, σ) ∉ Eᶜ from fun hn ↦ hn hx), ite_eq_right he]
          simp
        · have he : r < ‖postVel v vs σ - v‖ := lt_of_not_ge hx
          rw [Set.indicator_of_mem (show (v, σ) ∈ Eᶜ from hx), ite_eq_left he]
          simp only [I, B, w, Function.comp_apply, ← Complex.ofReal_sub, ← ofReal_norm,
            norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          let c := (K.angularTruncation ε).ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)
          have hc : 0 ≤ c := (K.angularTruncation ε).ang_nonneg _
          change ENNReal.ofReal (|φ ‖v - vs‖| * |c| * _ * _) ≤
            ENNReal.ofReal (c * |φ ‖v - vs‖|) * _
          rw [abs_of_nonneg hc, ENNReal.ofReal_mul hc,
            ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (abs_nonneg _) hc) (abs_nonneg _)),
            ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) hc),
            ENNReal.ofReal_mul (abs_nonneg _)]
          exact le_of_eq (by ac_rfl)
    -- Split into the near part `D` and the far part `F`.
    rw [← Set.indicator_self_add_compl E (I vs), integral_add' (hi.indicator hE)
      (hi.indicator hE.compl)]
    exact (eNorm_add_le _ _).trans (add_le_add hnear' hfar)
  change ‖∫ vs, g vs • ∫ x, I vs x ∂μ‖ₑ ≤ _
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc
    _ ≤ ∫⁻ vs, ‖g vs‖ₑ * (A₁ + A₂) := lintegral_mono fun vs ↦ by
      rw [eNorm_smul]
      exact mul_le_mul_right (hpoint vs) _
    _ = _ := by
      rw [lintegral_mul_const'' _ hg.eNorm, eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
      simp only [A₁, A₂, mul_add]
      congr 1 <;> ac_rfl

end KineticTheory.Boltzmann.NonCutoff
