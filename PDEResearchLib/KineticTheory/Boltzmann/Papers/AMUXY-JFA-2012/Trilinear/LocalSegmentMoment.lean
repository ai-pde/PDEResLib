import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.SegmentIntegralBounds
import PDEResearchLib.Toolkit.Calculus.Differentiation.SegmentFTCConvex
import PDEResearchLib.Toolkit.MeasureTheory.RadialIntegrals
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.WeightCommutator

/-! # The angular second moment at a local collision segment point -/

open AffineMap Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1

/-- The local kernel remaining after the squared Taylor increment has
supplied two powers of the relative speed and of the angular displacement. -/
private def localSecondMoment (K : CollisionKernel 3) (p r t : ℝ) : ℝ≥0∞ :=
  if r ∈ Ioc 0 1 then ENNReal.ofReal (K.ang t * ((1 - t) / 2) * r ^ p) else 0

/-- The local second moment is measurable in collision coordinates. -/
private theorem measurable_localSecondMoment {K : CollisionKernel 3}
    (hb : Measurable K.ang) (p : ℝ) :
    Measurable (Function.uncurry (localSecondMoment K p)) := by
  unfold Function.uncurry localSecondMoment
  exact Measurable.ite (measurable_fst measurableSet_Ioc)
    (((hb.comp measurable_snd).mul (by fun_prop)).mul
      (measurable_fst.pow_const p)).ennreal_ofReal measurable_const

/-- The local second moment vanishes outside the forward relative-speed region. -/
private theorem localSecondMoment_eq_zero {K : CollisionKernel 3}
    (hfwd : IsForwardSupported K) (p r t : ℝ) (ht : t ∈ Ico (-1 : ℝ) 0) :
    localSecondMoment K p r t = 0 := by
  simp [localSecondMoment, hfwd.ang_eq_zero ht]

/-- After the velocity change on the forward hemisphere, the local angular
second moment is bounded by the radial Hardy weight at the segment point. -/
private theorem lintegral_localSecondMoment_at_inverse_le {K : CollisionKernel 3}
    {s a b : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hb : 0 ≤ b) (hba : b < a) (hab : a + b = 1) (p : ℝ) (w : V) :
    (∫⁻ σ : S, (let u := smulAddNormSmulInv a b (σ : V) w
      localSecondMoment K p ‖u‖ (⟪u, (σ : V)⟫ / ‖u‖)) ∂sphereMeasure 3) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s) * ‖w‖ₑ ^ min p 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 (σ : V) : smulAddNormSmulInv a b σ (0 : V) = 0 := by
      simp [smulAddNormSmulInv]
    simp only [h0, norm_zero, localSecondMoment, mem_Ioc, lt_irrefl, false_and, if_false,
      lintegral_zero]
    exact bot_le
  let e : V := ‖w‖⁻¹ • w
  have he : ‖e‖ = 1 := norm_smul_inv_norm hw
  have hW : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hF : Measurable (Function.uncurry fun t r => localSecondMoment K p r t) :=
    (measurable_localSecondMoment hK.measurable_ang p).comp measurable_swap
  have hzero (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 0) (r : ℝ) :
      localSecondMoment K p r t = 0 := localSecondMoment_eq_zero hfwd p r t ⟨ht.1.le, ht.2⟩
  refine (lintegral_toSphere_smulAddNormSmulInv_le (by simp [finrank_euclideanSpace])
    hb hba hw he hF hzero).trans ?_
  let G (σ : S) := ENNReal.ofReal (K.ang ⟪e, (σ : V)⟫ * ((1 - ⟪e, (σ : V)⟫) / 2))
  have hG : Measurable G :=
    ((hK.measurable_ang.comp (by fun_prop)).mul (by fun_prop)).ennreal_ofReal
  have hGle : (∫⁻ σ : S, G σ ∂sphereMeasure 3) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s) := by
    have h := hK.lintegral_sphere_min_le (by decide) hs he one_pos
    simp only [one_pow, Real.one_rpow, mul_one] at h
    refine le_trans (le_of_eq (lintegral_congr fun σ => ?_)) h
    obtain ⟨hl, hu⟩ := abs_le.mp ((abs_real_inner_le_norm e (σ : V)).trans (by
      rw [he, norm_eq_of_mem_sphere σ, one_mul]))
    dsimp only [G]
    rw [min_eq_left (by linarith)]
  refine (lintegral_mono (g := fun σ => G σ * ‖w‖ₑ ^ min p 0) fun σ => ?_).trans ?_
  · let t := ⟪e, (σ : V)⟫
    let r := ‖w‖ / Real.sqrt (a ^ 2 + 2 * a * b * t + b ^ 2)
    change localSecondMoment K p r t ≤ G σ * ‖w‖ₑ ^ min p 0
    by_cases hrt : r ∈ Ioc 0 1
    · rw [localSecondMoment, if_pos hrt]
      have ht : -1 ≤ t ∧ t ≤ 1 :=
        abs_le.mp ((abs_real_inner_le_norm e (σ : V)).trans (by
          rw [he, norm_eq_of_mem_sphere σ, one_mul]))
      rcases lt_or_ge t 0 with ht₀ | ht₀
      · rw [hfwd.ang_eq_zero ⟨ht.1, ht₀⟩, zero_mul, zero_mul, ENNReal.ofReal_zero]
        exact bot_le
      · have hab₀ : 0 ≤ a * b := mul_nonneg (hb.trans hba.le) hb
        have h₀ : 0 < a ^ 2 + 2 * a * b * t + b ^ 2 := by
          nlinarith [mul_nonneg hab₀ ht₀, sq_nonneg (a - b)]
        have h₁ : a ^ 2 + 2 * a * b * t + b ^ 2 ≤ 1 := by
          nlinarith [mul_nonneg hab₀ (sub_nonneg.mpr ht.2)]
        have hrW : ‖w‖ ≤ r := (le_div_iff₀ (Real.sqrt_pos.mpr h₀)).2
          (mul_le_of_le_one_right hW.le (Real.sqrt_le_one.mpr h₁))
        have hp : r ^ p ≤ ‖w‖ ^ min p 0 := by
          by_cases h : 0 ≤ p
          · rw [min_eq_right h, Real.rpow_zero]
            exact Real.rpow_le_one hrt.1.le hrt.2 h
          · rw [min_eq_left (le_of_not_ge h)]
            exact Real.rpow_le_rpow_of_nonpos hW hrW (le_of_not_ge h)
        have hgt : 0 ≤ K.ang t * ((1 - t) / 2) := mul_nonneg (K.ang_nonneg _) (by linarith)
        change _ ≤ ENNReal.ofReal (K.ang t * ((1 - t) / 2)) * ‖w‖ₑ ^ min p 0
        rw [← ofReal_norm w, ENNReal.ofReal_rpow_of_pos hW, ← ENNReal.ofReal_mul hgt]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp hgt)
    · rw [localSecondMoment, if_neg hrt]
      exact bot_le
  · rw [lintegral_mul_const _ hG]
    exact mul_le_mul_left hGle _

/-- Keep the relative-speed support after shifting to a collision segment point. -/
private theorem lintegral_localSecondMoment_segment_restrict_le {K : CollisionKernel 3}
    {s : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (p : ℝ) (u : V) {κ : ℝ} (hκ : κ ∈ Ico 0 1)
    {F : V → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v : V, ∫⁻ σ : S,
      localSecondMoment K p ‖v - u‖ (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
        F (lineMap v (postVel v u σ) κ) ∂sphereMeasure 3) ≤
      2 ^ (3 : ℕ) * ((C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)) *
        ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ min p 0 * F w := by
  let B := localSecondMoment K p
  let ν := sphereMeasure 3
  let U (σ : S) (w : V) := smulAddNormSmulInv (1 - κ / 2) (κ / 2) (σ : V) (w - u)
  let P (v : V) (σ : S) := B ‖v - u‖ (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
    F (lineMap v (postVel v u σ) κ)
  let Q (w : V) (σ : S) := B ‖U σ w‖ (⟪U σ w, (σ : V)⟫ / ‖U σ w‖)
  have hsupport (w : V) (σ : S) (hw : w ∉ closedBall u 1) : Q w σ = 0 := by
    have hkw : 1 < ‖w - u‖ := by simpa only [mem_closedBall, dist_eq_norm, not_le] using hw
    have hκ₀ : 0 ≤ κ / 2 := by linarith [hκ.1]
    have hκ₁ : κ / 2 < 1 - κ / 2 := by linarith [hκ.2]
    have he := smulAddNormSmul_smulAddNormSmulInv hκ₀ hκ₁ (norm_eq_of_mem_sphere σ) (w - u)
    change smulAddNormSmul (1 - κ / 2) (κ / 2) (σ : V) (U σ w) = w - u at he
    have hn : ‖w - u‖ ≤ ‖U σ w‖ := by
      rw [← he]
      unfold smulAddNormSmul
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere σ,
        Real.norm_of_nonneg (hκ₀.trans hκ₁.le), Real.norm_of_nonneg (by positivity)]
      ring
    unfold Q B localSecondMoment
    rw [if_neg (fun hr => (not_le_of_gt hkw) (hn.trans hr.2))]
  have hB := measurable_localSecondMoment hK.measurable_ang p
  have hP : Measurable (Function.uncurry P) := by
    apply (hB.comp (show Measurable (fun x : V × S =>
      (‖x.1 - u‖, ⟪x.1 - u, (x.2 : V)⟫ / ‖x.1 - u‖)) by fun_prop)).mul
    apply hF.comp
    simp only [lineMap_apply_module']
    unfold postVel
    fun_prop
  have hU : Measurable (fun x : V × S => U x.2 x.1) := by unfold U smulAddNormSmulInv; fun_prop
  have hQ : Measurable (Function.uncurry Q) :=
    hB.comp (hU.norm.prodMk ((hU.inner (by fun_prop)).div hU.norm))
  change (∫⁻ v, ∫⁻ σ, P v σ ∂ν) ≤ _
  rw [lintegral_lintegral_swap hP.aemeasurable]
  calc
    _ ≤ ∫⁻ σ : S, 2 ^ (3 : ℕ) * (∫⁻ w, Q w σ * F w) ∂ν := by
      apply lintegral_mono
      intro σ
      let H := {v : V | 0 ≤ ⟪v - u, (σ : V)⟫}
      have hz (v : V) (hv : v ∉ H) : P v σ = 0 := by
        have hi : ⟪v - u, (σ : V)⟫ < 0 := lt_of_not_ge hv
        have hnorm : 0 < ‖v - u‖ := norm_pos_iff.mpr (by
          intro h0
          simp [h0] at hi)
        have hlo := (abs_le.mp (abs_inner_div_norm_le_one (v - u) (norm_eq_of_mem_sphere σ))).1
        simp only [P, B, localSecondMoment_eq_zero hfwd p _ _ ⟨hlo,
          div_neg_of_neg_of_pos hi hnorm⟩, zero_mul]
      dsimp only
      rw [← setLIntegral_eq_of_support_subset (s := H) (fun v hv => by
        by_contra h
        exact hv (hz v h))]
      exact lintegral_kernel_mul_comp_lineMap_postVel_le (norm_eq_of_mem_sphere σ) hκ u B F
    _ = 2 ^ (3 : ℕ) * ∫⁻ w, (∫⁻ σ, Q w σ ∂ν) * F w := by
      rw [lintegral_const_mul' _ _ (by finiteness)]
      congr 1
      rw [← lintegral_lintegral_swap
        ((hQ.mul (hF.comp measurable_fst)).aemeasurable)]
      apply lintegral_congr
      intro w
      exact lintegral_mul_const'' _ ((hQ.comp (measurable_const.prodMk measurable_id)).aemeasurable)
    _ ≤ _ := by
      have hm : Measurable (fun w => ‖w - u‖ₑ ^ min p 0 * F w) :=
        ((measurable_enorm.comp (measurable_id.sub_const u)).pow_const _).mul hF
      rw [mul_assoc, ← lintegral_const_mul _ hm]
      apply mul_le_mul_right
      rw [← lintegral_indicator measurableSet_closedBall]
      apply lintegral_mono
      intro w
      by_cases hw : w ∈ closedBall u 1
      · rw [indicator_of_mem hw]
        dsimp only
        rw [← mul_assoc]
        apply mul_le_mul_left
        exact lintegral_localSecondMoment_at_inverse_le hK hfwd hs
          (by linarith [hκ.1]) (by linarith [hκ.2]) (by ring) p (w - u)
      · rw [indicator_of_notMem hw]
        simp only [hsupport w _ hw, lintegral_zero, zero_mul, le_refl]

/-- Local half-angle second moment at a Taylor point, bounded by the radial Hardy weight. -/
theorem lintegral_localSecondMoment_segment_le {K : CollisionKernel 3}
    {s : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (p : ℝ) (u : V) {κ : ℝ} (hκ : κ ∈ Ico 0 1)
    {F : V → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v : V, ∫⁻ σ : S,
      localSecondMoment K p ‖v - u‖ (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
        F (lineMap v (postVel v u σ) κ) ∂sphereMeasure 3) ≤
      2 ^ (3 : ℕ) * ((C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)) *
        ∫⁻ w, ‖w - u‖ₑ ^ min p 0 * F w :=
  (lintegral_localSecondMoment_segment_restrict_le hK hfwd hs p u hκ hF).trans
    (mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _)

/-- Bound the squared increment by the segment average of squared derivative norms. -/
private theorem enorm_sub_sq_le_segment {f : V → ℝ} (hf : ContDiff ℝ 1 f) (x y : V) :
    ‖f y - f x‖ₑ ^ (2 : ℕ) ≤ ‖y - x‖ₑ ^ (2 : ℕ) *
      ∫⁻ t in Ico (0 : ℝ) 1, ‖fderiv ℝ f (lineMap x y t)‖ₑ ^ (2 : ℕ) := by
  let τ := (volume : Measure ℝ).restrict (Ico 0 1)
  let D (t : ℝ) := ‖fderiv ℝ f (lineMap x y t)‖ₑ
  have hD : Measurable D :=
    (((hf.continuous_fderiv (by norm_num)).comp lineMap_continuous).measurable).enorm
  have hτ : τ univ = 1 := by
    dsimp only [τ]
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
  have hd := SegmentFTC.enorm_sub_le_lintegral_segment_apply_of_convex isOpen_univ
    (convex_univ (𝕜 := ℝ)) hf.contDiffOn (mem_univ x) (mem_univ y)
  simp_rw [add_comm x, ← lineMap_apply_module'] at hd
  rw [← Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := (volume : Measure ℝ)))] at hd
  have hle : ‖f y - f x‖ₑ ≤ ‖y - x‖ₑ * ∫⁻ t, D t ∂τ := by
    refine hd.trans ?_
    rw [← lintegral_const_mul _ hD]
    apply lintegral_mono
    intro t
    simp only [D, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (((fderiv ℝ f (lineMap x y t)).le_opNorm _).trans_eq (mul_comm _ _))
  have hC := ENNReal.lintegral_mul_le_Lp_mul_Lq τ Real.HolderConjugate.two_two
    (f := D) (g := fun _ => 1) hD.aemeasurable aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, hτ] at hC
  refine (pow_le_pow_left' hle 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_right
  refine (pow_le_pow_left' hC 2).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  rfl

/-- The localized square of a collision increment with its radial support retained. -/
theorem lintegral_localCollisionDifference_sq_restrict_le {K : CollisionKernel 3}
    {s : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (γ : ℝ) (u : V) {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫⁻ v : V, ∫⁻ σ : S, if ‖v - u‖ ∈ Ioc 0 1 then
      ENNReal.ofReal (K.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) * ‖v - u‖ ^ γ) *
        ‖f (postVel v u σ) - f v‖ₑ ^ (2 : ℕ) else 0 ∂sphereMeasure 3) ≤
      2 ^ (3 : ℕ) * ((C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)) *
        ∫⁻ w : V in closedBall u 1, ‖w - u‖ₑ ^ min (γ + 2) 0 * ‖fderiv ℝ f w‖ₑ ^ (2 : ℕ) := by
  let ν := sphereMeasure 3
  let τ := (volume : Measure ℝ).restrict (Ico 0 1)
  let F (w : V) := ‖fderiv ℝ f w‖ₑ ^ (2 : ℕ)
  let B (v : V) (σ : S) :=
    localSecondMoment K (γ + 2) ‖v - u‖ (⟪v - u, (σ : V)⟫ / ‖v - u‖)
  let G (κ : ℝ) (v : V) (σ : S) := B v σ * F (lineMap v (postVel v u σ) κ)
  have hF : Measurable F := (hf.continuous_fderiv (by norm_num)).measurable.enorm.pow_const _
  have hB : Measurable (Function.uncurry B) :=
    (measurable_localSecondMoment hK.measurable_ang (γ + 2)).comp
      (show Measurable (fun x : V × S =>
        (‖x.1 - u‖, ⟪x.1 - u, (x.2 : V)⟫ / ‖x.1 - u‖)) by fun_prop)
  have hG : Measurable (fun x : ℝ × V × S => G x.1 x.2.1 x.2.2) := by
    apply (hB.comp measurable_snd).mul
    apply hF.comp
    simp only [lineMap_apply_module']
    unfold postVel
    fun_prop
  refine (lintegral_mono (g := fun v => ∫⁻ σ, (∫⁻ κ, G κ v σ ∂τ) ∂ν) fun v =>
    lintegral_mono fun σ => ?_).trans ?_
  · let r := ‖v - u‖
    let t := ⟪v - u, (σ : V)⟫ / r
    let w := postVel v u σ
    change (if r ∈ Ioc 0 1 then ENNReal.ofReal (K.ang t * r ^ γ) *
      ‖f w - f v‖ₑ ^ (2 : ℕ) else 0) ≤ _
    by_cases hr : r ∈ Ioc 0 1
    · rw [if_pos hr]
      have h := mul_le_mul_right (enorm_sub_sq_le_segment hf v w)
        (ENNReal.ofReal (K.ang t * r ^ γ))
      refine h.trans_eq ?_
      unfold G
      have hm : Measurable (fun κ : ℝ => F (lineMap v w κ)) :=
        hF.comp lineMap_continuous.measurable
      rw [lintegral_const_mul _ hm, ← mul_assoc]
      congr 1
      have hδ : ‖w - v‖ ^ 2 = r ^ 2 * ((1 - t) / 2) := by
        rw [norm_postVel_sub_self_sq v u (norm_eq_of_mem_sphere σ)]
        change (r ^ 2 - r * ⟪v - u, (σ : V)⟫) / 2 = _
        unfold t
        field_simp [hr.1.ne']
      change ENNReal.ofReal (K.ang t * r ^ γ) * ‖w - v‖ₑ ^ 2 = localSecondMoment K (γ + 2) r t
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hδ,
        ← ENNReal.ofReal_mul (mul_nonneg (K.ang_nonneg _) (Real.rpow_nonneg hr.1.le _)),
        localSecondMoment, if_pos hr, ← Real.rpow_natCast, Nat.cast_ofNat]
      congr 1
      rw [mul_assoc, ← mul_assoc (r ^ γ), ← Real.rpow_add hr.1]
      ring
    · rw [if_neg hr]
      exact bot_le
  · let J (t : ℝ) (x : V × S) := G t x.1 x.2
    have hJ (t : ℝ) : Measurable (J t) := by
      change Measurable ((fun x : ℝ × V × S => G x.1 x.2.1 x.2.2) ∘
        (fun x : V × S => (t, x)))
      exact hG.comp (measurable_const.prodMk measurable_id)
    have hswap : (∫⁻ v, ∫⁻ σ, (∫⁻ t, G t v σ ∂τ) ∂ν) =
        ∫⁻ t, (∫⁻ v, ∫⁻ σ, G t v σ ∂ν) ∂τ := by
      have hm : Measurable (Function.uncurry fun (x : V × S) (t : ℝ) => J t x) :=
        measurable_swap_iff.mpr hG
      calc
        _ = ∫⁻ x : V × S, (∫⁻ t, J t x ∂τ) ∂((volume : Measure V).prod ν) :=
          lintegral_lintegral (hm.lintegral_prod_right' (ν := τ)).aemeasurable
        _ = ∫⁻ t, (∫⁻ x : V × S, J t x ∂((volume : Measure V).prod ν)) ∂τ :=
          lintegral_lintegral_swap hm.aemeasurable
        _ = _ := lintegral_congr fun t => lintegral_prod (J t) (hJ t).aemeasurable
    rw [hswap]
    let A := 2 ^ (3 : ℕ) * ((C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)) *
      ∫⁻ w : V in closedBall u 1, ‖w - u‖ₑ ^ min (γ + 2) 0 * F w
    change (∫⁻ t in Ico (0 : ℝ) 1, ∫⁻ v, ∫⁻ σ, G t v σ ∂ν) ≤ A
    calc
      _ ≤ ∫⁻ _ : ℝ in Ico (0 : ℝ) 1, A :=
        setLIntegral_mono' measurableSet_Ico fun t ht =>
          lintegral_localSecondMoment_segment_restrict_le hK hfwd hs (γ + 2) u ht hF
      _ = _ := by simp [Real.volume_Ico]

/-- The localized square of a collision increment, with the exact radial
power of the Hardy term in the proof of Proposition 3.3. -/
theorem lintegral_localCollisionDifference_sq_le {K : CollisionKernel 3}
    {s : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (γ : ℝ) (u : V) {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫⁻ v : V, ∫⁻ σ : S, if ‖v - u‖ ∈ Ioc 0 1 then
      ENNReal.ofReal (K.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) * ‖v - u‖ ^ γ) *
        ‖f (postVel v u σ) - f v‖ₑ ^ (2 : ℕ) else 0 ∂sphereMeasure 3) ≤
      2 ^ (3 : ℕ) * ((C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)) *
        ∫⁻ w : V, ‖w - u‖ₑ ^ min (γ + 2) 0 * ‖fderiv ℝ f w‖ₑ ^ (2 : ℕ) :=
  (lintegral_localCollisionDifference_sq_restrict_le hK hfwd hs γ u hf).trans
    (mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _)

/-- A local radial weight of order greater than `-3/2` pairs with any `L²`
partner uniformly in the position of its center. -/
private theorem lintegral_local_rpow_mul_le {p : ℝ}
    {F : V → ℝ} (hF : Measurable F) (w : V) :
    (∫⁻ u in closedBall w 1, ‖w - u‖ₑ ^ p * ‖F u‖ₑ) ≤
      (∫⁻ z in ball (0 : V) 2, ‖z‖ₑ ^ (2 * p)) ^ (1 / 2 : ℝ) * eLpNorm F 2 volume := by
  let μ := (volume : Measure V).restrict (ball w 2)
  let q (u : V) := ‖w - u‖ₑ ^ p
  have hq : Measurable q := ((measurable_const.sub measurable_id).enorm.pow_const _)
  have hsub : closedBall w 1 ⊆ ball w 2 := fun u hu =>
    mem_ball.mpr ((mem_closedBall.mp hu).trans_lt (by norm_num))
  refine (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans ?_
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := q) (g := fun u => ‖F u‖ₑ) hq.aemeasurable hF.enorm.aemeasurable
  refine hc.trans ?_
  have hq₂ : (∫⁻ u, q u ^ (2 : ℝ) ∂μ) = ∫⁻ z in ball (0 : V) 2, ‖z‖ₑ ^ (2 * p) := by
    unfold μ
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    rw [← lintegral_add_right_eq_self _ w]
    apply lintegral_congr
    intro u
    have he : u + w ∈ ball w 2 ↔ u ∈ ball (0 : V) 2 := by
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
    by_cases hu : u ∈ ball (0 : V) 2
    · rw [indicator_of_mem hu, indicator_of_mem (he.mpr hu)]
      dsimp only [q]
      rw [show w - (u + w) = -u by abel, enorm_neg, ← ENNReal.rpow_mul, mul_comm p]
    · rw [indicator_of_notMem hu, indicator_of_notMem (fun hu' => hu (he.mp hu'))]
  rw [hq₂]
  apply mul_le_mul_right
  have hroot : (∫⁻ u, ‖F u‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm F 2 μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    norm_num
  rw [hroot]
  exact eLpNorm_mono_measure F Measure.restrict_le_self

/-- The local radial weight with both endpoints left as variables. -/
private def localRadial (p : ℝ) (w u : V) : ℝ≥0∞ :=
  if dist w u ≤ 1 then ‖w - u‖ₑ ^ p else 0

/-- Measurability of the supported radial weight. -/
private theorem measurable_localRadial (p : ℝ) : Measurable (Function.uncurry (localRadial p)) :=
  Measurable.ite (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)
    ((measurable_fst.sub measurable_snd).enorm.pow_const _) measurable_const

/-- With the first endpoint fixed, the local radial weight is measurable in the second. -/
private theorem measurable_localRadial_left (p : ℝ) (w : V) : Measurable (localRadial p w) :=
  Measurable.ite (measurableSet_le (measurable_const.dist measurable_id) measurable_const)
    ((measurable_const.sub measurable_id).enorm.pow_const _) measurable_const

/-- This symmetric supported factor realizes the corresponding restricted integral. -/
private theorem lintegral_localRadial_mul_eq (p : ℝ) (u : V) (r : V → ℝ≥0∞) :
    (∫⁻ w, localRadial p w u * r w) = ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ p * r w := by
  rw [← lintegral_indicator measurableSet_closedBall]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ closedBall u 1
  · rw [indicator_of_mem hw, localRadial, if_pos (mem_closedBall.mp hw)]
  · rw [indicator_of_notMem hw, localRadial, if_neg (fun h => hw (mem_closedBall.mpr h)), zero_mul]

/-- Interchanging the two endpoints leaves the local radial weight unchanged. -/
private theorem localRadial_comm (p : ℝ) (u w : V) : localRadial p u w = localRadial p w u := by
  simp only [localRadial, dist_comm u w, ← ofReal_norm, norm_sub_rev u w]

/-- Move the compactly supported radial factor onto the `L²` partner by Tonelli. -/
theorem lintegral_localRadial_mul_partner_le (p : ℝ) {F : V → ℝ}
    (hF : Measurable F) {r : V → ℝ≥0∞} (hr : Measurable r) :
    let D := (∫⁻ z in ball (0 : V) 2, ‖z‖ₑ ^ (2 * p)) ^ (1 / 2 : ℝ)
    (∫⁻ u : V, ‖F u‖ₑ * ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ p * r w) ≤
      (D * eLpNorm F 2 volume) * ∫⁻ w, r w := by
  classical
  intro D
  let q := localRadial p
  have hq := measurable_localRadial p
  calc
    _ = ∫⁻ u, ‖F u‖ₑ * ∫⁻ w, q w u * r w := lintegral_congr fun u => by
      rw [lintegral_localRadial_mul_eq]
    _ = ∫⁻ u, ∫⁻ w, q w u * ‖F u‖ₑ * r w := by
      apply lintegral_congr
      intro u
      exact (lintegral_const_mul' _ _ enorm_ne_top).symm.trans
        (lintegral_congr fun w => by ac_rfl)
    _ = ∫⁻ w, (∫⁻ u, q w u * ‖F u‖ₑ) * r w := by
      have hm : Measurable (fun x : V × V => q x.2 x.1 * ‖F x.1‖ₑ * r x.2) :=
        (((hq.comp measurable_swap).mul (hF.enorm.comp measurable_fst)).mul
          (hr.comp measurable_snd))
      exact (lintegral_lintegral_swap hm.aemeasurable).trans (lintegral_congr fun w =>
        lintegral_mul_const _ ((measurable_localRadial_left p w).mul hF.enorm))
    _ ≤ ∫⁻ w, (D * eLpNorm F 2 volume) * r w := by
      apply lintegral_mono
      intro w
      apply mul_le_mul_left
      have he : (∫⁻ u, q w u * ‖F u‖ₑ) = ∫⁻ u, q u w * ‖F u‖ₑ :=
        lintegral_congr fun u => congrArg (· * ‖F u‖ₑ) (localRadial_comm p w u)
      have hrw := lintegral_localRadial_mul_eq p w (fun u => ‖F u‖ₑ)
      have hr' : (∫⁻ u in closedBall w 1, ‖u - w‖ₑ ^ p * ‖F u‖ₑ) =
          ∫⁻ u in closedBall w 1, ‖w - u‖ₑ ^ p * ‖F u‖ₑ :=
        lintegral_congr fun u => by simp only [← ofReal_norm, norm_sub_rev u w]
      exact he.trans_le (hrw.trans_le (hr'.trans_le (lintegral_local_rpow_mul_le (p := p) hF w)))
    _ = _ := by
      rw [lintegral_const_mul _ hr]

/-- AMUXY JFA 2012, Corollary 3.15, term `K₂,₂`. The supported second
angular moment controls continuous tests at the outgoing endpoint. -/
theorem lintegral_localSecondMoment_postVel_restrict_le {K : CollisionKernel 3}
    {s : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (p : ℝ) (u : V) {F : V → ℝ≥0∞} (hF : Continuous F) :
    (∫⁻ v : V, ∫⁻ σ : S, localSecondMoment K p ‖v - u‖ (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
        F (postVel v u σ) ∂sphereMeasure 3) ≤
      2 ^ (3 : ℕ) * ((C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)) *
        ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ min p 0 * F w := by
  let k (n : ℕ) : ℝ := 1 - ((n : ℝ) + 1)⁻¹
  have hk (n : ℕ) : k n ∈ Ico 0 1 := by
    refine ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ ?_), sub_lt_self _ (inv_pos.mpr (by positivity))⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : Tendsto k atTop (𝓝 1) := by
    have h := tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
    simpa only [k, Function.comp_def, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp h)
  let W (x : V × S) := localSecondMoment K p ‖x.1 - u‖ (⟪x.1 - u, (x.2 : V)⟫ / ‖x.1 - u‖)
  let J (t : ℝ) (x : V × S) := W x * F (lineMap x.1 (postVel x.1 u x.2) t)
  have hW : Measurable W := (measurable_localSecondMoment hK.measurable_ang p).comp
    (show Measurable (fun x : V × S =>
      (‖x.1 - u‖, ⟪x.1 - u, (x.2 : V)⟫ / ‖x.1 - u‖)) by fun_prop)
  have hJ (t : ℝ) : Measurable (J t) := hW.mul (hF.measurable.comp (by
    simp only [lineMap_apply_module']
    unfold postVel
    fun_prop))
  have hlim (x : V × S) : Tendsto (fun n => J (k n) x) atTop (𝓝 (J 1 x)) := by
    have hf : W x ≠ ⊤ := by unfold W localSecondMoment; split_ifs <;> finiteness
    exact (((ENNReal.continuous_const_mul hf).comp (hF.comp lineMap_continuous)).tendsto 1).comp ht
  let μ := (volume : Measure V).prod (sphereMeasure 3)
  let D := 2 ^ (3 : ℕ) * ((C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)) *
    ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ min p 0 * F w
  have hD (n : ℕ) : (∫⁻ x, J (k n) x ∂μ) ≤ D :=
    (lintegral_prod _ (hJ (k n)).aemeasurable).le.trans
      (lintegral_localSecondMoment_segment_restrict_le hK hfwd hs p u (hk n) hF.measurable)
  calc
    _ = ∫⁻ x, J 1 x ∂μ := by
      rw [lintegral_prod _ (hJ 1).aemeasurable]
      simp only [J, W, lineMap_apply_one]
    _ = ∫⁻ x, liminf (fun n => J (k n) x) atTop ∂μ :=
      lintegral_congr fun x => (hlim x).liminf_eq.symm
    _ ≤ D := (lintegral_liminf_le fun n => hJ (k n)).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hD))

/-- AMUXY JFA 2012, Corollary 3.15, the `L² × H¹` local collision-difference bound.
It uses the square integrability of the supported power `min(γ + 2, 0)`. -/
theorem exists_lintegral_localCollisionDifference_sq_mul_partner_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hγ : -3 < γ) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ {F f : V → ℝ}, Measurable F → ContDiff ℝ 1 f →
        (∫⁻ u : V, ‖F u‖ₑ * ∫⁻ v : V, ∫⁻ σ : S, if ‖v - u‖ ∈ Ioc 0 1 then
          ENNReal.ofReal (K.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) * ‖v - u‖ ^ γ) *
            ‖f (postVel v u σ) - f v‖ₑ ^ (2 : ℕ) else 0 ∂sphereMeasure 3) ≤
          A * eLpNorm F 2 volume * (eLpNorm (fderiv ℝ f) 2 volume) ^ (2 : ℕ) := by
  classical
  let p := min (γ + 2) 0
  let D := (∫⁻ z in ball (0 : V) 2, ‖z‖ₑ ^ (2 * p)) ^ (1 / 2 : ℝ)
  let B := 2 ^ (3 : ℕ) * ((C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s))
  have hp : -(3 / 2 : ℝ) < p := lt_min (by linarith) (by norm_num)
  have hdim : Module.finrank ℝ V = 3 := by simp [Vel, finrank_euclideanSpace]
  have hD : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (lintegral_ball_norm_rpow_lt_top (volume : Measure V) (b := 2 * p) (by
      rw [hdim, Nat.cast_ofNat]
      linarith)).ne
  refine ⟨B * D, ENNReal.mul_ne_top (by unfold B; finiteness) hD, fun {F f} hF hf => ?_⟩
  let r (w : V) := ‖fderiv ℝ f w‖ₑ ^ (2 : ℕ)
  have hr : Measurable r := (hf.continuous_fderiv (by norm_num)).measurable.enorm.pow_const _
  have hBfin : B ≠ ⊤ := by unfold B; finiteness
  have h := lintegral_localRadial_mul_partner_le p hF hr
  calc
    _ ≤ ∫⁻ u, ‖F u‖ₑ * (B * ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ p * r w) :=
      lintegral_mono fun u =>
        mul_le_mul_right (lintegral_localCollisionDifference_sq_restrict_le hK hfwd hs γ u hf) _
    _ = B * ∫⁻ u, ‖F u‖ₑ * ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ p * r w := by
      rw [← lintegral_const_mul' _ _ hBfin]
      exact lintegral_congr fun u => by ac_rfl
    _ ≤ B * ((D * eLpNorm F 2 volume) * ∫⁻ w, r w) := mul_le_mul_right h _
    _ = _ := by rw [eLpNorm_two_sq]; simp only [r, mul_assoc]

/-- AMUXY JFA 2012, Corollary 3.15, term `K₂,₂` with the second angular
moment integrated against an `L²` partner at the outgoing test velocity. -/
theorem exists_lintegral_localSecondMoment_postVel_mul_partner_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hγ : -3 < γ) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ {F h : V → ℝ}, Measurable F → Continuous h →
        (∫⁻ u : V, ‖F u‖ₑ * ∫⁻ v : V, ∫⁻ σ : S,
          localSecondMoment K (γ + 2) ‖v - u‖ (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
            ‖h (postVel v u σ)‖ₑ ^ (2 : ℕ) ∂sphereMeasure 3) ≤
          A * eLpNorm F 2 volume * (eLpNorm h 2 volume) ^ (2 : ℕ) := by
  let p := min (γ + 2) 0
  let D := (∫⁻ z in ball (0 : V) 2, ‖z‖ₑ ^ (2 * p)) ^ (1 / 2 : ℝ)
  let B := 2 ^ (3 : ℕ) * ((C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s))
  have hp : -(3 / 2 : ℝ) < p := lt_min (by linarith) (by norm_num)
  have hdim : Module.finrank ℝ V = 3 := by simp [Vel, finrank_euclideanSpace]
  have hD : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (lintegral_ball_norm_rpow_lt_top (volume : Measure V) (b := 2 * p) (by
      rw [hdim, Nat.cast_ofNat]
      linarith)).ne
  have hB : B ≠ ⊤ := by unfold B; finiteness
  refine ⟨B * D, ENNReal.mul_ne_top hB hD, fun {F h} hF hh => ?_⟩
  let r (w : V) := ‖h w‖ₑ ^ (2 : ℕ)
  have hr : Continuous r := by
    simp_rw [r, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact
      ENNReal.continuous_ofReal.comp ((continuous_norm.comp hh).pow 2)
  calc
    _ ≤ ∫⁻ u, ‖F u‖ₑ * (B * ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ p * r w) :=
      lintegral_mono fun u => mul_le_mul_right
        (lintegral_localSecondMoment_postVel_restrict_le hK hfwd hs (γ + 2) u hr) _
    _ = B * ∫⁻ u, ‖F u‖ₑ * ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ p * r w := by
      rw [← lintegral_const_mul' _ _ hB]
      exact lintegral_congr fun u => by ac_rfl
    _ ≤ B * ((D * eLpNorm F 2 volume) * ∫⁻ w, r w) :=
      mul_le_mul_right (lintegral_localRadial_mul_partner_le p hF hr.measurable) _
    _ = _ := by rw [eLpNorm_two_sq]; simp only [r, mul_assoc]

/-- The local collision measure density in partner-first coordinates. -/
def localDensity (K : CollisionKernel 3) (γ : ℝ) (x : V × V × S) : ℝ≥0∞ :=
  if ‖x.2.1 - x.1‖ ∈ Ioc 0 1 then
    ENNReal.ofReal (K.ang (⟪x.2.1 - x.1, (x.2.2 : V)⟫ / ‖x.2.1 - x.1‖) * ‖x.2.1 - x.1‖ ^ γ)
  else 0

/-- The local kinetic-angular density is measurable. -/
theorem measurable_localDensity {K : CollisionKernel 3} (hb : Measurable K.ang) (γ : ℝ) :
    Measurable (localDensity K γ) := by
  have hz : Measurable (fun x : V × V × S => x.2.1 - x.1) := by fun_prop
  exact Measurable.ite (hz.norm measurableSet_Ioc)
    (((hb.comp ((hz.inner (by fun_prop)).div hz.norm)).mul (hz.norm.pow_const _)).ennreal_ofReal)
    measurable_const

/-- A squared displacement supplies the angular second moment of the local kernel. -/
private theorem localDensity_mul_displacement_sq (K : CollisionKernel 3) (γ : ℝ)
    (u v : V) (σ : S) :
    localDensity K γ (u, v, σ) * ‖postVel v u σ - v‖ₑ ^ (2 : ℕ) =
      localSecondMoment K (γ + 2) ‖v - u‖ (⟪v - u, (σ : V)⟫ / ‖v - u‖) := by
  let r := ‖v - u‖
  let t := ⟪v - u, (σ : V)⟫ / r
  change (if r ∈ Ioc 0 1 then ENNReal.ofReal (K.ang t * r ^ γ) else 0) *
    ‖postVel v u σ - v‖ₑ ^ (2 : ℕ) = localSecondMoment K (γ + 2) r t
  by_cases hr : r ∈ Ioc 0 1
  · have hd : ‖postVel v u σ - v‖ ^ 2 = r ^ 2 * ((1 - t) / 2) := by
      rw [norm_postVel_sub_self_sq v u (norm_eq_of_mem_sphere σ)]
      change (r ^ 2 - r * ⟪v - u, (σ : V)⟫) / 2 = _
      unfold t
      field_simp [hr.1.ne']
    rw [if_pos hr, localSecondMoment, if_pos hr, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _),
      hd, ← ENNReal.ofReal_mul (mul_nonneg (K.ang_nonneg _) (Real.rpow_nonneg hr.1.le _))]
    congr 1
    rw [← Real.rpow_natCast, Nat.cast_ofNat, mul_assoc, ← mul_assoc (r ^ γ), ← Real.rpow_add hr.1]
    ring
  · simp only [hr, if_false, zero_mul, localSecondMoment]

/-- AMUXY JFA 2012, Corollary 3.15. A local term with two displacement
factors puts both tested factors at the outgoing endpoint. -/
theorem exists_lintegral_local_second_product_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hγ : -3 < γ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {F : V → ℝ}, Measurable F →
      ∀ {G : V → ℝ≥0∞}, Continuous G →
        (∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : S,
          localDensity K γ (u, v, σ) * ‖postVel v u σ - v‖ₑ ^ 2 *
            ‖F u‖ₑ * G (postVel v u σ) ∂sphereMeasure 3) ≤
          A * eLpNorm F 2 volume * ∫⁻ v, G v := by
  let p := min (γ + 2) 0
  let J := (∫⁻ z in ball (0 : V) 2, ‖z‖ₑ ^ (2 * p)) ^ (1 / 2 : ℝ)
  let D := 2 ^ (3 : ℕ) * ((C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s))
  have hp : -(3 : ℝ) < 2 * p := by
    unfold p
    rcases le_or_gt 0 (γ + 2) with h | h
    · rw [min_eq_right h]
      norm_num
    · rw [min_eq_left h.le]
      linarith
  have hJ : J ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (lintegral_ball_norm_rpow_lt_top (volume : Measure V) (by
      simpa only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] using hp)).ne
  refine ⟨D * J, by unfold D; finiteness, fun {F} hF {G} hG => ?_⟩
  have hMeas (u v : V) : Measurable (fun σ : S =>
      localDensity K γ (u, v, σ) * ‖postVel v u σ - v‖ₑ ^ 2 * G (postVel v u σ)) := by
    refine (((measurable_localDensity hK.measurable_ang γ).comp (by fun_prop)).mul
      ((show Measurable (fun σ : S => postVel v u σ - v) by unfold postVel; fun_prop).enorm.pow_const _)).mul
      (hG.measurable.comp (by unfold postVel; fun_prop))
  have hInner (u v : V) : (∫⁻ σ : S,
      localDensity K γ (u, v, σ) * ‖postVel v u σ - v‖ₑ ^ 2 *
        ‖F u‖ₑ * G (postVel v u σ) ∂sphereMeasure 3) =
      ‖F u‖ₑ * ∫⁻ σ : S, localSecondMoment K (γ + 2)
        ‖v - u‖ (⟪v - u, (σ : V)⟫ / ‖v - u‖) * G (postVel v u σ) ∂sphereMeasure 3 := by
    rw [← lintegral_const_mul _ (by
      simpa only [localDensity_mul_displacement_sq] using hMeas u v)]
    exact lintegral_congr fun σ => by rw [← localDensity_mul_displacement_sq]; ac_rfl
  simp_rw [hInner, lintegral_const_mul' _ _ enorm_ne_top]
  calc
    _ ≤ ∫⁻ u : V, ‖F u‖ₑ * (D *
        ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ p * G w) := by
      exact lintegral_mono fun u => mul_le_mul' le_rfl
        (lintegral_localSecondMoment_postVel_restrict_le hK hfwd hs (γ + 2) u hG)
    _ ≤ _ := by
      simp_rw [mul_left_comm ‖F _‖ₑ D]
      rw [lintegral_const_mul' _ _ (by unfold D; finiteness)]
      exact (mul_le_mul' le_rfl (lintegral_localRadial_mul_partner_le p hF hG.measurable)).trans_eq
        (by unfold J; ac_rfl)

/-- AMUXY JFA 2012, Corollary 3.15, the `L² × H¹` estimate for the
local gain term containing a difference of the second input. -/
theorem exists_lintegral_local_gain_difference_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hγ : -3 < γ) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ {F g h : V → ℝ}, Measurable F → ContDiff ℝ 1 g → Continuous h →
        (∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : S,
          localDensity K γ (u, v, σ) * ‖F u‖ₑ * ‖g (postVel v u σ) - g v‖ₑ *
            ‖postVel v u σ - v‖ₑ * ‖h (postVel v u σ)‖ₑ ∂sphereMeasure 3) ≤
          A * eLpNorm F 2 volume * eLpNorm (fderiv ℝ g) 2 volume * eLpNorm h 2 volume := by
  obtain ⟨D, hD, h₁⟩ := exists_lintegral_localCollisionDifference_sq_mul_partner_le hK hfwd hs hγ
  obtain ⟨E, hE, h₂⟩ := exists_lintegral_localSecondMoment_postVel_mul_partner_le hK hfwd hs hγ
  let p : ℝ := 1 / 2
  have hp : 0 ≤ p := by norm_num [p]
  refine ⟨D ^ p * E ^ p, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp hD)
    (ENNReal.rpow_ne_top_of_nonneg hp hE), fun {F g h} hF hg hh => ?_⟩
  let μ : Measure (V × V × S) := volume.prod (volume.prod (sphereMeasure 3))
  let B (x : V × V × S) := localDensity K γ x * ‖F x.1‖ₑ
  let v' (x : V × V × S) := postVel x.2.1 x.1 x.2.2
  let X (x : V × V × S) := B x ^ p * ‖g (v' x) - g x.2.1‖ₑ
  let Y (x : V × V × S) := B x ^ p * (‖v' x - x.2.1‖ₑ * ‖h (v' x)‖ₑ)
  have hB : Measurable B := (measurable_localDensity hK.measurable_ang γ).mul
    (hF.enorm.comp measurable_fst)
  have hv' : Measurable v' := by unfold v' postVel; fun_prop
  have hX : Measurable X := (hB.pow_const _).mul
    (((hg.continuous.measurable.comp hv').sub
      (hg.continuous.measurable.comp (measurable_fst.comp measurable_snd))).enorm)
  have hY : Measurable Y := (hB.pow_const _).mul
    ((hv'.sub (measurable_fst.comp measurable_snd)).enorm.mul (hh.measurable.comp hv').enorm)
  have hXY (u v : V) (σ : S) : X (u, v, σ) * Y (u, v, σ) =
      localDensity K γ (u, v, σ) * ‖F u‖ₑ * ‖g (postVel v u σ) - g v‖ₑ *
        ‖postVel v u σ - v‖ₑ * ‖h (postVel v u σ)‖ₑ := by
    dsimp only [X, Y, v']
    rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg p p hp hp, show p + p = 1 by norm_num [p],
      ENNReal.rpow_one]
    unfold B
    ac_rfl
  have hX₂ (x : V × V × S) : X x ^ (2 : ℝ) = B x * ‖g (v' x) - g x.2.1‖ₑ ^ (2 : ℕ) := by
    unfold X
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast, mul_pow,
      ← ENNReal.rpow_natCast (B x ^ p), ← ENNReal.rpow_mul, Nat.cast_ofNat,
      show p * 2 = 1 by norm_num [p],
      ENNReal.rpow_one]
  have hY₂ (x : V × V × S) : Y x ^ (2 : ℝ) =
      ‖F x.1‖ₑ * (localSecondMoment K (γ + 2) ‖x.2.1 - x.1‖
        (⟪x.2.1 - x.1, (x.2.2 : V)⟫ / ‖x.2.1 - x.1‖) * ‖h (v' x)‖ₑ ^ (2 : ℕ)) := by
    rcases x with ⟨u, v, σ⟩
    unfold Y
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast, mul_pow, mul_pow,
      ← ENNReal.rpow_natCast (B (u, v, σ) ^ p), ← ENNReal.rpow_mul,
      Nat.cast_ofNat, show p * 2 = 1 by norm_num [p], ENNReal.rpow_one]
    dsimp only [B, v']
    rw [mul_comm (localDensity K γ (u, v, σ)), mul_assoc ‖F u‖ₑ,
      ← mul_assoc (localDensity K γ (u, v, σ)), localDensity_mul_displacement_sq]
  have hprod (U : V × V × S → ℝ≥0∞) (hU : Measurable U) :
      (∫⁻ x, U x ∂μ) = ∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : S, U (u, v, σ) ∂sphereMeasure 3 := by
    rw [lintegral_prod _ hU.aemeasurable]
    exact lintegral_congr fun u => lintegral_prod _
      (hU.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hconst {α : Type} [MeasurableSpace α] (ν : Measure α) (u : V) (U : α → ℝ≥0∞) :
      (∫⁻ x, ‖F u‖ₑ * U x ∂ν) = ‖F u‖ₑ * ∫⁻ x, U x ∂ν :=
    lintegral_const_mul' _ _ enorm_ne_top
  have hA₁ : (∫⁻ x, X x ^ (2 : ℝ) ∂μ) ≤ D * eLpNorm F 2 volume *
      (eLpNorm (fderiv ℝ g) 2 volume) ^ (2 : ℕ) := by
    rw [hprod _ (hX.pow_const _)]
    let T (u v : V) (σ : S) := localDensity K γ (u, v, σ) * ‖g (v' (u, v, σ)) - g v‖ₑ ^ (2 : ℕ)
    refine (show _ = ∫⁻ u, ‖F u‖ₑ * ∫⁻ v, ∫⁻ σ, T u v σ ∂sphereMeasure 3 from ?_).le.trans ?_
    · apply lintegral_congr
      intro u
      rw [← hconst volume u (fun v => ∫⁻ σ, T u v σ ∂sphereMeasure 3)]
      apply lintegral_congr
      intro v
      rw [← hconst (sphereMeasure 3) u (T u v)]
      apply lintegral_congr
      intro σ
      rw [hX₂]
      dsimp only [B, T]
      ac_rfl
    · simpa only [T, localDensity, v', ite_mul, zero_mul] using h₁ hF hg
  have hA₂ : (∫⁻ x, Y x ^ (2 : ℝ) ∂μ) ≤ E * eLpNorm F 2 volume *
      (eLpNorm h 2 volume) ^ (2 : ℕ) := by
    rw [hprod _ (hY.pow_const _)]
    let T (u v : V) (σ : S) := localSecondMoment K (γ + 2) ‖v - u‖
      (⟪v - u, (σ : V)⟫ / ‖v - u‖) * ‖h (v' (u, v, σ))‖ₑ ^ (2 : ℕ)
    refine (show _ = ∫⁻ u, ‖F u‖ₑ * ∫⁻ v, ∫⁻ σ, T u v σ ∂sphereMeasure 3 from ?_).le.trans
      (h₂ hF hh)
    apply lintegral_congr
    intro u
    rw [← hconst volume u (fun v => ∫⁻ σ, T u v σ ∂sphereMeasure 3)]
    apply lintegral_congr
    intro v
    rw [← hconst (sphereMeasure 3) u (T u v)]
    exact lintegral_congr fun σ => hY₂ (u, v, σ)
  simp_rw [← hXY]
  rw [← hprod (fun x => X x * Y x) (hX.mul hY)]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hX.aemeasurable hY.aemeasurable).trans ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hA₁ hp) (ENNReal.rpow_le_rpow hA₂ hp)).trans_eq ?_
  have hsqrt (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ p = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [p]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp, hsqrt]
  let L := eLpNorm F 2 volume
  have hL : L ^ p * L ^ p = L := by
    rw [← ENNReal.rpow_add_of_nonneg p p hp hp, show p + p = 1 by norm_num [p], ENNReal.rpow_one]
  calc
    _ = D ^ p * E ^ p * (L ^ p * L ^ p) * eLpNorm (fderiv ℝ g) 2 volume *
        eLpNorm h 2 volume := by unfold L; ac_rfl
    _ = _ := by rw [hL]

/-- AMUXY JFA 2012, Corollary 3.15, term `K₁`. The odd Taylor term
at the outgoing velocity cancels at fixed incoming partner. This form of
the identity includes the full local radial factor and any angular cutoff. -/
theorem integral_local_gain_sub_eq_taylor_remainder (u : V) (K : CollisionKernel 3)
    (γ ℓ : ℝ) (H : V → ℝ) :
    let μ := (volume : Measure V).prod (sphereMeasure 3)
    let W (v : V) := bracket v ^ ℓ
    let F (v : V) (r t : ℝ) (δ : V) :=
      (if r ∈ Ioc 0 1 then r ^ γ else 0) * K.ang t * H v * fderiv ℝ W v δ
    let T (x : V × S) := F (postVel x.1 u x.2) ‖x.1 - u‖
      (⟪x.1 - u, (x.2 : V)⟫ / ‖x.1 - u‖) (x.1 - postVel x.1 u x.2)
    let O (x : V × S) := (if ‖x.1 - u‖ ∈ Ioc 0 1 then ‖x.1 - u‖ ^ γ else 0) *
      K.ang (⟪x.1 - u, (x.2 : V)⟫ / ‖x.1 - u‖) *
      (H (postVel x.1 u x.2) * (W x.1 - W (postVel x.1 u x.2)))
    Integrable O μ → Integrable T μ → (∫ x, O x ∂μ) = ∫ x, (O x - T x) ∂μ := by
  intro μ W F T O hO hT
  have hzero : (∫ x, T x ∂μ) = 0 := integral_prod_eq_zero_of_odd u
    (F := F) (fun v r t δ => by simp only [F, map_neg, mul_neg]) hT
  calc
    _ = (∫ x, O x ∂μ) - ∫ x, T x ∂μ := by rw [hzero, sub_zero]
    _ = _ := (integral_sub hO hT).symm

/-- AMUXY JFA 2012, Corollary 3.15, term `K₁`. After subtracting the
odd term, the local commutator uses the integrable power `γ + 2`, also
when `γ` is below the range of Proposition 3.13. -/
theorem exists_enorm_integral_local_gain_le_uniform {s : ℝ} (C : ℝ≥0) (hs : s < 1)
    (γ ℓ : ℝ) (hℓ : 0 ≤ ℓ) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {K : CollisionKernel 3},
      HasAngularTailBound K s C → IsForwardSupported K → ∀ (u : V) {H : V → ℝ}, Continuous H →
      let μ := (volume : Measure V).prod (sphereMeasure 3)
      let W (v : V) := bracket v ^ ℓ
      let B (x : V × S) := (if ‖x.1 - u‖ ∈ Ioc 0 1 then ‖x.1 - u‖ ^ γ else 0) *
        K.ang (⟪x.1 - u, (x.2 : V)⟫ / ‖x.1 - u‖)
      let O (x : V × S) := B x * (H (postVel x.1 u x.2) * (W x.1 - W (postVel x.1 u x.2)))
      let T (x : V × S) := B x * H (postVel x.1 u x.2) *
        fderiv ℝ W (postVel x.1 u x.2) (x.1 - postVel x.1 u x.2)
      Integrable O μ → Integrable T μ →
      ‖∫ x, O x ∂μ‖ₑ ≤ D * ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ min (γ + 2) 0 *
        (ENNReal.ofReal (bracket w ^ ℓ) * ‖H w‖ₑ) := by
  obtain ⟨A, hA, hTaylor⟩ := exists_enorm_local_bracketTaylorRemainder_le ℓ hℓ
  let G := 2 ^ (3 : ℕ) * ((C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s))
  have hG : G ≠ ⊤ := by unfold G; finiteness
  refine ⟨A * G, ENNReal.mul_ne_top hA hG, ?_⟩
  intro K hK hfwd u H hH μ W B O T hO hT
  have he := integral_local_gain_sub_eq_taylor_remainder u K γ ℓ H hO hT
  change (∫ x, O x ∂μ) = ∫ x, (O x - T x) ∂μ at he
  rw [he]
  let F (w : V) := ENNReal.ofReal (bracket w ^ ℓ) * ‖H w‖ₑ
  have hF : Continuous F := by
    simp_rw [F, ← ofReal_norm, ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
    exact ENNReal.continuous_ofReal.comp
      ((continuous_bracket_rpow _).mul (continuous_norm.comp hH))
  let Q (x : V × S) := localSecondMoment K (γ + 2) ‖x.1 - u‖
    (⟪x.1 - u, (x.2 : V)⟫ / ‖x.1 - u‖) * F (postVel x.1 u x.2)
  have hbound (v : V) (σ : S) : ‖O (v, σ) - T (v, σ)‖ₑ ≤ A * Q (v, σ) := by
    let w := postVel v u σ
    let r := ‖v - u‖
    let t := ⟪v - u, (σ : V)⟫ / r
    have hd : v - w = postVelStar (v - u) 0 σ := by
      rw [← neg_sub, postVel_sub_self_eq_neg, neg_neg]
    by_cases hr : r ∈ Ioc 0 1
    · have hδ : ‖v - w‖ ≤ 1 := (by
        rw [hd]
        exact norm_postVelStar_zero_le _ (norm_eq_of_mem_sphere σ) : ‖v - w‖ ≤ r).trans hr.2
      have hBR : B (v, σ) = r ^ γ * K.ang t := by
        change (if r ∈ Ioc 0 1 then r ^ γ else 0) * K.ang t = _
        rw [if_pos hr]
      have hB : 0 ≤ B (v, σ) := by
        rw [hBR]
        exact mul_nonneg (Real.rpow_nonneg hr.1.le _) (K.ang_nonneg _)
      have hEq : O (v, σ) - T (v, σ) = B (v, σ) * H w *
          (W v - W w - fderiv ℝ W w (v - w)) := by dsimp only [O, T, w]; ring
      rw [hEq, enorm_mul (B _ * H _), enorm_mul, Real.enorm_of_nonneg hB]
      refine (mul_le_mul_right (hTaylor w v hδ) _).trans_eq ?_
      rw [hBR]
      change ENNReal.ofReal (r ^ γ * K.ang t) * ‖H w‖ₑ *
        (A * ENNReal.ofReal (bracket w ^ ℓ * ‖v - w‖ ^ 2)) = A * Q (v, σ)
      have he : ENNReal.ofReal (r ^ γ * K.ang t) * ‖v - w‖ₑ ^ (2 : ℕ) =
          localSecondMoment K (γ + 2) r t := by
        have he' := localDensity_mul_displacement_sq K γ u v σ
        change (if r ∈ Ioc 0 1 then ENNReal.ofReal (K.ang t * r ^ γ) else 0) *
          ‖w - v‖ₑ ^ (2 : ℕ) = _ at he'
        rw [if_pos hr, mul_comm (K.ang t), ← ofReal_norm (w - v),
          norm_sub_rev w v, ofReal_norm] at he'
        exact he'
      simp only [Q, F, ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      calc
        _ = (ENNReal.ofReal (r ^ γ * K.ang t) * ‖v - w‖ₑ ^ (2 : ℕ)) *
            (A * ENNReal.ofReal (bracket w ^ ℓ) * ‖H w‖ₑ) := by ac_rfl
        _ = _ := by rw [he]; ac_rfl
    · have hz : B (v, σ) = 0 := by
        change (if r ∈ Ioc 0 1 then r ^ γ else 0) * K.ang t = 0
        rw [if_neg hr, zero_mul]
      simp only [O, T, hz, zero_mul, sub_self, enorm_zero]
      exact bot_le
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hmeas : AEMeasurable (fun x => ‖O x - T x‖ₑ) μ :=
    (hO.sub hT).aestronglyMeasurable.aemeasurable.enorm
  rw [lintegral_prod _ hmeas]
  refine (lintegral_mono fun v => lintegral_mono (hbound v)).trans ?_
  have hpull {α : Type} [MeasurableSpace α] (ν : Measure α) (R : α → ℝ≥0∞) :
      (∫⁻ x, A * R x ∂ν) = A * ∫⁻ x, R x ∂ν := lintegral_const_mul' _ _ hA
  simp_rw [hpull]
  refine (mul_le_mul_right (lintegral_localSecondMoment_postVel_restrict_le hK hfwd hs (γ + 2) u hF)
    A).trans_eq ?_
  unfold G F
  ac_rfl

/-- AMUXY JFA 2012, Corollary 3.15, the local gain estimate for a fixed kernel. -/
theorem exists_enorm_integral_local_gain_le {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hs : s < 1)
    (γ ℓ : ℝ) (hℓ : 0 ≤ ℓ) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (u : V) {H : V → ℝ}, Continuous H →
      let μ := (volume : Measure V).prod (sphereMeasure 3)
      let W (v : V) := bracket v ^ ℓ
      let B (x : V × S) := (if ‖x.1 - u‖ ∈ Ioc 0 1 then ‖x.1 - u‖ ^ γ else 0) *
        K.ang (⟪x.1 - u, (x.2 : V)⟫ / ‖x.1 - u‖)
      let O (x : V × S) := B x * (H (postVel x.1 u x.2) * (W x.1 - W (postVel x.1 u x.2)))
      let T (x : V × S) := B x * H (postVel x.1 u x.2) *
        fderiv ℝ W (postVel x.1 u x.2) (x.1 - postVel x.1 u x.2)
      Integrable O μ → Integrable T μ →
      ‖∫ x, O x ∂μ‖ₑ ≤ D * ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ min (γ + 2) 0 *
        (ENNReal.ofReal (bracket w ^ ℓ) * ‖H w‖ₑ) := by
  obtain ⟨D, hD, hb⟩ := exists_enorm_integral_local_gain_le_uniform C hs γ ℓ hℓ
  exact ⟨D, hD, hb hK hfwd⟩

end KineticTheory.Boltzmann.AMUXY.JFA
