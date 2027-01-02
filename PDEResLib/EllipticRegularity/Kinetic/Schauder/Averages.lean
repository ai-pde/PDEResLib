import PDEResLib.EllipticRegularity.Kinetic.Schauder.Operator
import PDEResLib.Toolkit.MeasureTheory.Integrals.GaussianIntegrationByParts
import PDEResLib.Toolkit.MeasureTheory.Integrals.MinkowskiIntegralInequality

/-!
# Averages over right translations of the Galilean group

The function `z ↦ ∫ k(τ) g(z ∘ ζ(τ)) dν(τ)` is smooth if `g` is smooth with compact support, and its
derivatives are averages of derivatives of `g`. The right translation by `ζ` is affine, and its
differential maps `(0, 0, a)` to `(0, ζ_t a, a)`.

## Main definitions

* `rightAverage ν ζ k g`: the average.
* `rightDiff ζ`: the differential of the right translation by `ζ`.

## Main results

* `hasFDerivAt_rightAverage`, `contDiff_rightAverage`: differentiation of averages.
* `fderiv_fderiv_rightAverage_apply`: the second-order derivatives.
-/

open MeasureTheory Filter PDEResLib
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Type*}
  [MeasurableSpace Ω] {ν : Measure Ω} {ζ : Ω → Phase d} {k : Ω → ℝ} {g : Phase d → F}

/-- The map `(t, x, v) ↦ (0, v, 0)`, the nilpotent part of the free flow. -/
def flowShift (d : ℕ) : Phase d →L[ℝ] Phase d :=
  (ContinuousLinearMap.inr ℝ ℝ _).comp ((ContinuousLinearMap.inl ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))

/-- The differential of the right translation by `ζ`. -/
def rightDiff (ζ : Phase d) : Phase d →L[ℝ] Phase d :=
  ContinuousLinearMap.id ℝ _ + ζ.1 • flowShift d

/-- The value of the differential of a right translation. -/
@[simp]
theorem rightDiff_apply (ζ a : Phase d) : rightDiff ζ a = (a.1, a.2.1 + ζ.1 • a.2.2, a.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [rightDiff, flowShift]

/-- Right translations are affine. -/
theorem hasFDerivAt_kmul_left (ζ z : Phase d) :
    HasFDerivAt (fun z ↦ kmul z ζ) (rightDiff ζ) z := by
  have h : (fun z ↦ kmul z ζ) = fun z ↦ rightDiff ζ z + ζ := by
    ext1 z
    rw [rightDiff_apply]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [kmul, Prod.snd_add, Prod.fst_add]
    abel
  rw [h]
  exact (rightDiff ζ).hasFDerivAt.add_const ζ

/-- The **average** `∫ k(τ) g(z ∘ ζ(τ)) dν(τ)` over right translations. -/
def rightAverage (ν : Measure Ω) (ζ : Ω → Phase d) (k : Ω → ℝ) (g : Phase d → F) (z : Phase d) :
    F :=
  ∫ τ, k τ • g (kmul z (ζ τ)) ∂ν

/-- The function under the integral is integrable. -/
theorem integrable_rightAverage [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) {K : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K) (hg : Continuous g)
    (hgc : HasCompactSupport g) (z : Phase d) : Integrable (fun τ ↦ k τ • g (kmul z (ζ τ))) ν := by
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  have hm : Continuous fun ζ ↦ g (kmul z ζ) :=
    hg.comp (contDiff_kmul.continuous.comp (by fun_prop : Continuous fun ζ ↦ (z, ζ)))
  refine .of_bound (hk.smul (hm.comp_aestronglyMeasurable hζ)) (K * C) ?_
  filter_upwards [hK] with τ hτ
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hτ (hC _) (norm_nonneg _) ((abs_nonneg _).trans hτ)

/-- The composition of the differential with a linear map has compact support. -/
private theorem hasCompactSupport_fderiv_comp (hgc : HasCompactSupport g)
    (L : Phase d →L[ℝ] Phase d) : HasCompactSupport fun w ↦ (fderiv ℝ g w).comp L :=
  (hgc.fderiv (𝕜 := ℝ)).mono fun w hw h ↦ hw (by simp [h])

/-- A bound of the product of a weight with the time of the translations. -/
private theorem ae_abs_mul_fst_le {K T : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) : ∀ᵐ τ ∂ν, |k τ * (ζ τ).1| ≤ K * T := by
  filter_upwards [hK, hT] with τ h1 h2
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- **Differentiation of averages.** -/
theorem hasFDerivAt_rightAverage [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) {K T : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (z : Phase d) :
    HasFDerivAt (rightAverage ν ζ k g) (rightAverage ν ζ k (fderiv ℝ g) z +
      rightAverage ν ζ (fun τ ↦ k τ * (ζ τ).1)
        (fun w ↦ (fderiv ℝ g w).comp (flowShift d)) z) z := by
  have hD := hg.continuous_fderiv one_ne_zero
  have hDc := hgc.fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := hDc.exists_bound_of_continuous hD
  have hkT := ae_abs_mul_fst_le hK hT
  have i1 := integrable_rightAverage hζ hk hK hD hDc
  have i2 := integrable_rightAverage (k := fun τ ↦ k τ * (ζ τ).1) hζ (hk.mul hζ.fst) hkT
    (hD.clm_comp continuous_const) (hasCompactSupport_fderiv_comp hgc (flowShift d))
  rw [rightAverage, rightAverage, ← integral_add (i1 z) (i2 z)]
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z τ ↦ k τ • fderiv ℝ g (kmul z (ζ τ)) +
      (k τ * (ζ τ).1) • (fderiv ℝ g (kmul z (ζ τ))).comp (flowShift d))
    (bound := fun _ ↦ K * C + K * T * (C * ‖flowShift d‖)) univ_mem
    (.of_forall fun z ↦ (integrable_rightAverage hζ hk hK hg.continuous hgc z).1)
    (integrable_rightAverage hζ hk hK hg.continuous hgc z) ((i1 z).add (i2 z)).1 ?_
    (integrable_const _) (.of_forall fun τ z _ ↦ ?_))
  · filter_upwards [hK, hkT] with τ h1 h2 w _
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    · exact mul_le_mul h1 (hC _) (norm_nonneg _) ((abs_nonneg _).trans h1)
    · exact mul_le_mul h2 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) (norm_nonneg _)
          ((abs_nonneg _).trans h2)
  · refine (((hg.differentiable one_ne_zero _).hasFDerivAt.comp z
      (hasFDerivAt_kmul_left (ζ τ) z)).const_smul (k τ)).congr_fderiv
        (ContinuousLinearMap.ext fun a ↦ ?_)
    simp [rightDiff, mul_smul]

/-- **Averages of smooth functions with compact support are smooth.** -/
theorem contDiff_rightAverage [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) {K T : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ (rightAverage ν ζ k g) := by
  refine contDiff_infty.2 fun n ↦ ?_
  induction n generalizing F k K with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun z ↦ (hasFDerivAt_rightAverage hζ hk hK
      hT (hg.of_le (WithTop.coe_le_coe.2 le_top)) hgc z).continuousAt)
  | succ n ih =>
    have h := hasFDerivAt_rightAverage hζ hk hK hT (hg.of_le (WithTop.coe_le_coe.2 le_top)) hgc
    have hD := hg.fderiv_right (m := ∞) (by simp)
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨_, ?_, h⟩
    exact (ih hk hK hD (hgc.fderiv (𝕜 := ℝ))).add (ih (hk.mul hζ.fst)
      (ae_abs_mul_fst_le hK hT) (hD.clm_comp contDiff_const) (hasCompactSupport_fderiv_comp hgc _))

/-- The differential of an average. -/
theorem fderiv_rightAverage_apply [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) {K T : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (z a : Phase d) : fderiv ℝ (rightAverage ν ζ k g) z a =
      rightAverage ν ζ k (fun w ↦ fderiv ℝ g w a) z +
        rightAverage ν ζ (fun τ ↦ k τ * (ζ τ).1) (fun w ↦ fderiv ℝ g w (0, a.2.2, 0)) z := by
  have hD := hg.continuous_fderiv one_ne_zero
  rw [(hasFDerivAt_rightAverage hζ hk hK hT hg hgc z).fderiv, add_apply, rightAverage, rightAverage,
    ContinuousLinearMap.integral_apply
      (integrable_rightAverage hζ hk hK hD (hgc.fderiv (𝕜 := ℝ)) z),
    ContinuousLinearMap.integral_apply (integrable_rightAverage (k := fun τ ↦ k τ * (ζ τ).1) hζ
      (hk.mul hζ.fst) (ae_abs_mul_fst_le hK hT) (hD.clm_comp continuous_const)
      (hasCompactSupport_fderiv_comp hgc (flowShift d)) z)]
  rfl

/-- The second differential of an average of a smooth function. -/
theorem fderiv_fderiv_rightAverage_apply [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) {K T : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (z a b : Phase d) : fderiv ℝ (fderiv ℝ (rightAverage ν ζ k g)) z a b =
      ∫ τ, k τ •
        fderiv ℝ (fderiv ℝ g) (kmul z (ζ τ)) (rightDiff (ζ τ) a) (rightDiff (ζ τ) b) ∂ν := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have hd : ∀ c, ContDiff ℝ ∞ fun w ↦ fderiv ℝ g w c := fun c ↦
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hc : ∀ c, HasCompactSupport fun w ↦ fderiv ℝ g w c := fun c ↦ hgc.fderiv_apply (𝕜 := ℝ) c
  have hu := contDiff_rightAverage hζ hk hK hT hg hgc
  rw [← fderiv_fderiv_apply (hu.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt]
  simp only [fderiv_rightAverage_apply hζ hk hK hT hg1 hgc _ b]
  have hk' : AEStronglyMeasurable (fun τ ↦ k τ * (ζ τ).1) ν := hk.mul hζ.fst
  have hk2 : AEStronglyMeasurable (fun τ ↦ k τ * (ζ τ).1 * (ζ τ).1) ν := hk'.mul hζ.fst
  have hK' := ae_abs_mul_fst_le hK hT
  have hK2 := ae_abs_mul_fst_le hK' hT
  have h1 : ∀ c, ContDiff ℝ 1 fun w ↦ fderiv ℝ g w c := fun c ↦
    (hd c).of_le (WithTop.coe_le_coe.2 le_top)
  have h2 : ∀ c w e, fderiv ℝ (fun w ↦ fderiv ℝ g w c) w e = fderiv ℝ (fderiv ℝ g) w e c :=
    fun c w e ↦ fderiv_fderiv_apply (hg.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt e c
  have i : ∀ {k : Ω → ℝ} {K : ℝ}, AEStronglyMeasurable k ν → (∀ᵐ τ ∂ν, |k τ| ≤ K) → ∀ c e,
      Integrable (fun τ ↦ k τ • fderiv ℝ (fun w ↦ fderiv ℝ g w c) (kmul z (ζ τ)) e) ν :=
    fun hk hK c e ↦ integrable_rightAverage hζ hk hK
      (((h1 c).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((hc c).fderiv_apply (𝕜 := ℝ) e) z
  rw [fderiv_fun_add ((contDiff_rightAverage hζ hk hK hT (hd _) (hc _)).differentiable (by simp) z)
    ((contDiff_rightAverage hζ hk' hK' hT (hd _) (hc _)).differentiable (by simp) z), add_apply,
    fderiv_rightAverage_apply hζ hk hK hT (h1 _) (hc _),
    fderiv_rightAverage_apply hζ hk' hK' hT (h1 _) (hc _)]
  simp only [rightAverage]
  rw [← integral_add (i hk hK _ _) (i hk' hK' _ _),
    ← integral_add (i hk' hK' _ _) (i hk2 hK2 _ _),
    ← integral_add ((i hk hK _ _).fun_add (i hk' hK' _ _))
      ((i hk' hK' _ _).fun_add (i hk2 hK2 _ _))]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  have e : ∀ c : Phase d, rightDiff (ζ τ) c = c + (ζ τ).1 • (0, c.2.2, 0) := fun c ↦ by
    rw [rightDiff_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  simp only [h2, e, map_add, map_smul, add_apply, smul_apply]
  module

/-- The function under the integral in the second differential is integrable. -/
theorem integrable_fderiv_fderiv_rightAverage [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) {K T : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (z a b : Phase d) : Integrable (fun τ ↦ k τ •
      fderiv ℝ (fderiv ℝ g) (kmul z (ζ τ)) (rightDiff (ζ τ) a) (rightDiff (ζ τ) b)) ν := by
  have hD := (hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hm : Continuous fun ζ ↦ kmul z ζ :=
    contDiff_kmul.continuous.comp (by fun_prop : Continuous fun ζ ↦ (z, ζ))
  have hr : ∀ a : Phase d, Continuous fun ζ ↦ rightDiff ζ a := fun a ↦ by
    simp only [rightDiff_apply]; fun_prop
  obtain ⟨D, hD'⟩ := exists_norm_fderiv_le_of_hasCompactSupport (hg.fderiv_right (by norm_num))
    (hgc.fderiv (𝕜 := ℝ))
  set N := ‖ContinuousLinearMap.id ℝ (Phase d)‖ + T * ‖flowShift d‖
  refine .of_bound (C := K * (D * (N * ‖a‖) * (N * ‖b‖))) (hk.smul
    ((((hD.comp hm).clm_apply (hr a)).clm_apply (hr b)).comp_aestronglyMeasurable hζ)) ?_
  filter_upwards [hK, hT] with τ h1 h2
  have h3 : ‖rightDiff (ζ τ)‖ ≤ N := (norm_add_le _ _).trans <| by
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul h1 (ContinuousLinearMap.le_of_opNorm_le_of_le _
    (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hD' _)
      (ContinuousLinearMap.le_of_opNorm_le _ h3 _))
    (ContinuousLinearMap.le_of_opNorm_le _ h3 _)) (norm_nonneg _) ((abs_nonneg _).trans h1)

/-- **Right translations preserve the measure**, so the average is bounded in `Lᵖ` by the integral
of the weight times the norm of `g`. -/
theorem eLpNorm_rightAverage_le [SFinite ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) (hg : Continuous g) {p : ENNReal} (hp : 1 ≤ p) :
    eLpNorm (rightAverage ν ζ k g) p volume ≤ (∫⁻ τ, ‖k τ‖ₑ ∂ν) * eLpNorm g p volume := by
  have hm : AEStronglyMeasurable (fun q : Phase d × Ω ↦ k q.2 • g (kmul q.1 (ζ q.2)))
      (volume.prod ν) :=
    hk.comp_snd.smul ((hg.comp contDiff_kmul.continuous).comp_aestronglyMeasurable
      (measurable_fst.aestronglyMeasurable.prodMk hζ.comp_snd))
  refine (MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable hm hp).trans_eq ?_
  rw [← lintegral_mul_const'' _ hk.eNorm]
  refine lintegral_congr fun τ ↦ ?_
  exact (eLpNorm_const_smul (k τ) _ p volume).trans (congrArg _
    (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable (measurePreserving_kmul_right (ζ τ))))

end EllipticRegularity.Kinetic
