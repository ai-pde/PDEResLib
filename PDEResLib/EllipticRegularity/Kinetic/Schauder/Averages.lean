import PDEResLib.EllipticRegularity.Kinetic.Schauder.Operator
import PDEResLib.Toolkit.MeasureTheory.Integrals.GaussianIntegrationByParts
import PDEResLib.Toolkit.MeasureTheory.Integrals.MinkowskiIntegralInequality

/-!
# Averages over right translations of the Galilean group

The function `z ↦ ∫ k(τ) g(z ∘ ζ(τ)) dν(τ)` is smooth if `g` is smooth with compact support, and its
derivatives are averages of derivatives of `g`. The right translation by `ζ` is affine, and its
differential maps `(0, 0, a)` to `(0, ζ_t a, a)`. The differential of an average over affine maps is
again such an average, with weights in the linear maps, and this gives the derivatives of all
orders.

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

variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {ζ : Ω → Phase d} {k : Ω → ℝ}
  {g : Phase d → F}

/-- The differential of the right translation by `ζ`. -/
def rightDiff (ζ : Phase d) : Phase d →L[ℝ] Phase d :=
  ContinuousLinearMap.id ℝ _ + ζ.1 • flowShift d

/-- The value of the differential of a right translation. -/
@[simp]
theorem rightDiff_apply (ζ a : Phase d) : rightDiff ζ a = (a.1, a.2.1 + ζ.1 • a.2.2, a.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [rightDiff, flowShift]

/-- Right translations are affine. -/
theorem kmul_eq_rightDiff_add (z ζ : Phase d) : kmul z ζ = rightDiff ζ z + ζ := by
  rw [rightDiff_apply]
  exact Prod.ext rfl (Prod.ext (add_right_comm _ _ _) rfl)

/-- The differential of a right translation. -/
theorem hasFDerivAt_kmul_left (ζ z : Phase d) :
    HasFDerivAt (fun z ↦ kmul z ζ) (rightDiff ζ) z := by
  simp only [kmul_eq_rightDiff_add]
  exact (rightDiff ζ).hasFDerivAt.add_const ζ

/-! ### Averages with weights in the linear maps -/

section OperatorWeight

variable {L : Ω → F →L[ℝ] G} {T : ℝ}

/-- The weight `D ↦ L ∘ D ∘ R` with the differential `R` of the right translation by `ζ`, which
occurs in the differential of an average with the weight `L`. -/
private def diffWeight (ζ : Phase d) (L : F →L[ℝ] G) : (Phase d →L[ℝ] F) →L[ℝ] Phase d →L[ℝ] G :=
  (ContinuousLinearMap.compL ℝ _ F G L).comp
    ((ContinuousLinearMap.compL ℝ _ _ F).flip (rightDiff ζ))

/-- Measurable and bounded weights in the linear maps. -/
private def IsWeight (ν : Measure Ω) (L : Ω → F →L[ℝ] G) : Prop :=
  AEStronglyMeasurable L ν ∧ ∃ K, ∀ᵐ τ ∂ν, ‖L τ‖ ≤ K

/-- The weight of the differential is measurable and bounded. -/
private theorem IsWeight.diffWeight (hL : IsWeight ν L) (hζ : AEStronglyMeasurable ζ ν)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) : IsWeight ν (fun τ ↦ diffWeight (ζ τ) (L τ)) := by
  obtain ⟨hL, K, hK⟩ := hL
  have hc : Continuous fun p : Phase d × (F →L[ℝ] G) ↦ Kinetic.diffWeight p.1 p.2 := by
    unfold Kinetic.diffWeight rightDiff; fun_prop
  refine ⟨hc.comp_aestronglyMeasurable (hζ.prodMk hL),
    K * (‖ContinuousLinearMap.id ℝ (Phase d)‖ + T * ‖flowShift d‖), ?_⟩
  filter_upwards [hT, hK] with τ h1 h2
  have hK0 := (norm_nonneg _).trans h2
  have hT0 := (abs_nonneg _).trans h1
  have hR : ‖rightDiff (ζ τ)‖ ≤ ‖ContinuousLinearMap.id ℝ (Phase d)‖ + T * ‖flowShift d‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; gcongr)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun D ↦ ?_
  calc ‖(L τ).comp (D.comp (rightDiff (ζ τ)))‖ ≤ ‖L τ‖ * (‖D‖ * ‖rightDiff (ζ τ)‖) :=
        ((L τ).opNorm_comp_le _).trans (by gcongr; exact D.opNorm_comp_le _)
    _ ≤ K * (‖D‖ * (‖ContinuousLinearMap.id ℝ (Phase d)‖ + T * ‖flowShift d‖)) := by gcongr
    _ = _ := by ring

/-- The function under the integral is integrable. -/
private theorem integrable_opAverage [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hL : IsWeight ν L) (hg : Continuous g) (hgc : HasCompactSupport g) (z : Phase d) :
    Integrable (fun τ ↦ L τ (g (kmul z (ζ τ)))) ν := by
  obtain ⟨hL, K, hK⟩ := hL
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  have hm : Continuous fun ζ ↦ g (kmul z ζ) :=
    hg.comp (contDiff_kmul.continuous.comp (by fun_prop : Continuous fun ζ ↦ (z, ζ)))
  refine .of_bound ((ContinuousLinearMap.id ℝ _).aestronglyMeasurable_comp₂ hL
    (hm.comp_aestronglyMeasurable hζ)) (K * C) ?_
  filter_upwards [hK] with τ hτ using (L τ).le_of_opNorm_le_of_le hτ (hC _)

/-- The function under the integral in the differential is integrable. -/
private theorem integrable_fderiv_opAverage [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hL : IsWeight ν L) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (z : Phase d) :
    Integrable (fun τ ↦ diffWeight (ζ τ) (L τ) (fderiv ℝ g (kmul z (ζ τ)))) ν :=
  integrable_opAverage hζ (hL.diffWeight hζ hT) (hg.continuous_fderiv one_ne_zero)
    (hgc.fderiv (𝕜 := ℝ)) z

/-- **Differentiation of averages.** The differential is an average of the same kind. -/
private theorem hasFDerivAt_opAverage [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hL : IsWeight ν L) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (z : Phase d) :
    HasFDerivAt (fun z ↦ ∫ τ, L τ (g (kmul z (ζ τ))) ∂ν)
      (∫ τ, diffWeight (ζ τ) (L τ) (fderiv ℝ g (kmul z (ζ τ))) ∂ν) z := by
  obtain ⟨C, hC⟩ := exists_norm_fderiv_le_of_hasCompactSupport hg hgc
  have hi := integrable_opAverage hζ hL hg.continuous hgc
  obtain ⟨K, hK⟩ := (hL.diffWeight hζ hT).2
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ ↦ K * C)
    (F' := fun z τ ↦ diffWeight (ζ τ) (L τ) (fderiv ℝ g (kmul z (ζ τ)))) univ_mem
    (.of_forall fun z ↦ (hi z).1) (hi z)
    (integrable_fderiv_opAverage hζ hT hL hg hgc z).1 ?_ (integrable_const _)
    (.of_forall fun τ z _ ↦ ?_)
  · filter_upwards [hK] with τ hτ z _ using ContinuousLinearMap.le_of_opNorm_le_of_le _ hτ (hC _)
  · exact (L τ).hasFDerivAt.comp z
      ((hg.differentiable one_ne_zero _).hasFDerivAt.comp z (hasFDerivAt_kmul_left (ζ τ) z))

/-- Averages of smooth functions with compact support are smooth. -/
private theorem contDiff_opAverage [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hL : IsWeight ν L) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ fun z ↦ ∫ τ, L τ (g (kmul z (ζ τ))) ∂ν := by
  refine contDiff_infty.2 fun n ↦ ?_
  have h := hasFDerivAt_opAverage hζ hT hL (hg.of_le (WithTop.coe_le_coe.2 le_top)) hgc
  induction n generalizing F G with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun z ↦ (h z).continuousAt)
  | succ n ih =>
    have hD := hg.fderiv_right (m := ∞) (by simp)
    have hL' := hL.diffWeight hζ hT
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, ih hL' hD (hgc.fderiv (𝕜 := ℝ))
      (hasFDerivAt_opAverage hζ hT hL' (hD.of_le (WithTop.coe_le_coe.2 le_top))
        (hgc.fderiv (𝕜 := ℝ))), h⟩

end OperatorWeight

/-! ### Averages with weights in the numbers -/

/-- The **average** `∫ k(τ) g(z ∘ ζ(τ)) dν(τ)` over right translations. -/
def rightAverage (ν : Measure Ω) (ζ : Ω → Phase d) (k : Ω → ℝ) (g : Phase d → F) (z : Phase d) :
    F :=
  ∫ τ, k τ • g (kmul z (ζ τ)) ∂ν

/-- A weight in the numbers as a weight in the linear maps. -/
private theorem isWeight_lsmul (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℝ}
    (hk : AEStronglyMeasurable k ν) (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K) :
    IsWeight ν (fun τ ↦ ContinuousLinearMap.lsmul ℝ ℝ (E := F) (k τ)) :=
  ⟨(ContinuousLinearMap.lsmul ℝ ℝ (E := F)).continuous.comp_aestronglyMeasurable hk, K,
    hK.mono fun _ h ↦ (ContinuousLinearMap.opNorm_lsmul_apply_le _).trans h⟩

/-- The function under the integral is integrable. -/
theorem integrable_rightAverage [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) {K : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K) (hg : Continuous g)
    (hgc : HasCompactSupport g) (z : Phase d) : Integrable (fun τ ↦ k τ • g (kmul z (ζ τ))) ν :=
  integrable_opAverage hζ (isWeight_lsmul F hk hK) hg hgc z

/-- **Averages of smooth functions with compact support are smooth.** -/
theorem contDiff_rightAverage [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) {K T : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ (rightAverage ν ζ k g) :=
  contDiff_opAverage hζ hT (isWeight_lsmul F hk hK) hg hgc

/-- The function under the integral in the part of the differential which comes from `flowShift` is
integrable. -/
private theorem integrable_fderiv_comp_flowShift [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) {K T : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (z : Phase d) :
    Integrable (fun τ ↦ (k τ * (ζ τ).1) • (fderiv ℝ g (kmul z (ζ τ))).comp (flowShift d)) ν := by
  have hc : HasCompactSupport fun w ↦ (fderiv ℝ g w).comp (flowShift d) :=
    (hgc.fderiv (𝕜 := ℝ)).mono fun w hw h ↦ hw (by simp [h])
  simp only [mul_comm (k _), mul_smul]
  exact (integrable_rightAverage hζ hk hK ((hg.continuous_fderiv one_ne_zero).clm_comp
    continuous_const) hc z).bdd_smul T hζ.fst hT

/-- **Differentiation of averages.** -/
theorem hasFDerivAt_rightAverage [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) {K T : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (z : Phase d) :
    HasFDerivAt (rightAverage ν ζ k g) (rightAverage ν ζ k (fderiv ℝ g) z +
      rightAverage ν ζ (fun τ ↦ k τ * (ζ τ).1)
        (fun w ↦ (fderiv ℝ g w).comp (flowShift d)) z) z := by
  refine (hasFDerivAt_opAverage hζ hT (isWeight_lsmul F hk hK) hg hgc z).congr_fderiv ?_
  rw [rightAverage, rightAverage, ← integral_add (integrable_rightAverage hζ hk hK
    (hg.continuous_fderiv one_ne_zero) (hgc.fderiv (𝕜 := ℝ)) z)
      (integrable_fderiv_comp_flowShift hζ hk hK hT hg hgc z)]
  refine integral_congr_ae (.of_forall fun τ ↦ ContinuousLinearMap.ext fun a ↦ ?_)
  simp [diffWeight, rightDiff, mul_smul, smul_comm (k τ)]

/-- The differential of an average. -/
theorem fderiv_rightAverage_apply [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) {K T : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (z a : Phase d) : fderiv ℝ (rightAverage ν ζ k g) z a =
      rightAverage ν ζ k (fun w ↦ fderiv ℝ g w a) z +
        rightAverage ν ζ (fun τ ↦ k τ * (ζ τ).1) (fun w ↦ fderiv ℝ g w (0, a.2.2, 0)) z := by
  rw [(hasFDerivAt_rightAverage hζ hk hK hT hg hgc z).fderiv, add_apply, rightAverage, rightAverage,
    ContinuousLinearMap.integral_apply (integrable_rightAverage hζ hk hK
      (hg.continuous_fderiv one_ne_zero) (hgc.fderiv (𝕜 := ℝ)) z),
    ContinuousLinearMap.integral_apply (integrable_fderiv_comp_flowShift hζ hk hK hT hg hgc z)]
  rfl

/-- The second differential of an average of a smooth function. -/
theorem fderiv_fderiv_rightAverage_apply [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) {K T : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (z a b : Phase d) : fderiv ℝ (fderiv ℝ (rightAverage ν ζ k g)) z a b =
      ∫ τ, k τ •
        fderiv ℝ (fderiv ℝ g) (kmul z (ζ τ)) (rightDiff (ζ τ) a) (rightDiff (ζ τ) b) ∂ν := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have hD : ContDiff ℝ 1 (fderiv ℝ g) := hg2.fderiv_right (by norm_num)
  have hDc := hgc.fderiv (𝕜 := ℝ)
  have hL := isWeight_lsmul F hk hK
  have hL' := hL.diffWeight hζ hT
  have h1 : fderiv ℝ (rightAverage ν ζ k g) = _ := funext fun z ↦
    (hasFDerivAt_opAverage hζ hT hL (hg2.of_le one_le_two) hgc z).fderiv
  have hi := integrable_fderiv_opAverage hζ hT hL' hD hDc z
  rw [h1, (hasFDerivAt_opAverage hζ hT hL' hD hDc z).fderiv,
    ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap a)]
  rfl

/-- The function under the integral in the second differential is integrable. -/
theorem integrable_fderiv_fderiv_rightAverage [IsFiniteMeasure ν] (hζ : AEStronglyMeasurable ζ ν)
    (hk : AEStronglyMeasurable k ν) {K T : ℝ} (hK : ∀ᵐ τ ∂ν, |k τ| ≤ K)
    (hT : ∀ᵐ τ ∂ν, |(ζ τ).1| ≤ T) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (z a b : Phase d) : Integrable (fun τ ↦ k τ •
      fderiv ℝ (fderiv ℝ g) (kmul z (ζ τ)) (rightDiff (ζ τ) a) (rightDiff (ζ τ) b)) ν := by
  have hL := isWeight_lsmul F hk hK
  have hL' := hL.diffWeight hζ hT
  exact ((integrable_fderiv_opAverage hζ hT hL' (hg.fderiv_right (by norm_num))
    (hgc.fderiv (𝕜 := ℝ)) z).apply_continuousLinearMap a).apply_continuousLinearMap b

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
