import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.WeightGeometry
import PDEResearchLib.Toolkit.MeasureTheory.WeightedLpIntersection

/-! # Weak collision testing on the weighted Lebesgue domain -/

open MeasureTheory Metric PDEResLib
open scoped SchwartzMap ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)
/-- Local notation for `V × V`. -/
local notation "Z" => V × V

/-- The weights in the weak-test remainder satisfy uniform pointwise bounds in the relative
velocity. -/
private theorem weak_test_remainder_le {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (v w : V) :
    let A := (C : ℝ) * angularMomentConst 3 s * (bracket v ^ 3 * bracket w ^ 3)
    remainderWeight K (v - w) ≤ A ∧ ‖v - w‖⁻¹ * remainderWeight K (v - w) ≤ A := by
  intro A
  let r := ‖v - w‖
  let b := bracket v * bracket w
  let c := (C : ℝ) * angularMomentConst 3 s
  have hc : 0 ≤ c := mul_nonneg C.coe_nonneg (angularMomentConst_nonneg hs)
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le (one_le_bracket v) (one_le_bracket w)
  have hr : 0 ≤ r := norm_nonneg _
  have hrb : r ≤ b := norm_sub_le_bracket_mul _ _
  have he : A = c * b ^ 3 := by
    change c * (bracket v ^ 3 * bracket w ^ 3) = _
    rw [mul_pow]
  have h := hK.remainderWeight_le (by decide : 2 ≤ 3) hs (v - w)
  rw [hkin r hr] at h
  change remainderWeight K (v - w) ≤ c * (r ^ γ * min (r ^ 2) (r ^ (2 * s))) at h
  rw [he]
  rcases le_or_gt r 1 with hsmall | hlarge
  · have h₀ : r ^ γ ≤ 1 :=
      (Real.rpow_le_rpow hr hsmall hγ).trans_eq (Real.one_rpow _)
    have h₁ : remainderWeight K (v - w) ≤ c * r ^ 2 :=
      h.trans (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg hr _)).trans
          (mul_le_of_le_one_left (sq_nonneg _) h₀)) hc)
    have hb₃ : 1 ≤ b ^ 3 := one_le_pow₀ hb
    refine ⟨h₁.trans (mul_le_mul_of_nonneg_left ((pow_le_one₀ hr hsmall).trans hb₃) hc), ?_⟩
    change r⁻¹ * _ ≤ _
    refine (mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hr)).trans ?_
    rcases hr.eq_or_lt with hzero | hpos
    · simp [← hzero, mul_nonneg hc (pow_nonneg (le_trans zero_le_one hb) _)]
    have hrw : r⁻¹ * (c * r ^ 2) = c * r := by field_simp
    rw [hrw]
    exact mul_le_mul_of_nonneg_left (hsmall.trans hb₃) hc
  · have h₀ : r ^ γ ≤ r :=
      (Real.rpow_le_rpow_of_exponent_le hlarge.le hγ₁).trans_eq (Real.rpow_one _)
    have h₁ : r ^ (2 * s) ≤ r ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hlarge.le (by linarith)
    have h₂ : r ^ γ * min (r ^ 2) (r ^ (2 * s)) ≤ r ^ 3 := by
      calc
        _ ≤ r * r ^ 2 := mul_le_mul h₀ ((min_le_right _ _).trans h₁)
          (le_min (sq_nonneg _) (Real.rpow_nonneg hr _)) hr
        _ = _ := by ring
    have h₃ := h.trans (mul_le_mul_of_nonneg_left
      (h₂.trans (pow_le_pow_left₀ hr hrb 3)) hc)
    exact ⟨h₃, (mul_le_of_le_one_left (remainderWeight_nonneg _ _)
      (inv_le_one_of_one_le₀ hlarge.le)).trans h₃⟩

/-- The weak collision test kernel including the integrated angular remainder. -/
private def weakTestKernel (K : CollisionKernel 3) (T : 𝓢(V, ℂ)) (z : Z) : ℂ :=
  (∫ σ, angularRemainder K T z.1 z.2 σ ∂sphereMeasure 3) +
    fderiv ℝ T z.1 (momentumTransfer K (z.1 - z.2))

/-- The weak collision test kernel admits a polynomial bound of degree three in each velocity
variable. -/
private theorem weak_test_kernel_properties {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (T : 𝓢(V, ℂ)) :
    Measurable (weakTestKernel K T) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ v w, ‖weakTestKernel K T (v, w)‖ ≤
        D * (bracket v ^ 3 * bracket w ^ 3) := by
  let A := weakTestKernel K T
  let D := SchwartzMap.fderivCLM ℝ V ℂ T
  let D₂ := SchwartzMap.fderivCLM ℝ V (V →L[ℝ] ℂ) D
  let C₀ := SchwartzMap.seminorm ℝ 0 0 T
  let C₁ := SchwartzMap.seminorm ℝ 0 0 D
  let B : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 D₂, apply_nonneg _ _⟩
  have hD : Continuous (fderiv ℝ T) := D.continuous
  have hB : LipschitzWith B (fderiv ℝ T) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) D.differentiable
    intro v
    exact SchwartzMap.norm_le_seminorm ℝ D₂ v
  have hRₑ := stronglyMeasurable_angularRemainder K hk hK.measurable_ang T.continuous hD
  have hAm : Measurable A :=
    (hRₑ.integral_prod_right' (ν := sphereMeasure 3)).measurable.add
      ((continuous_fst.clm_apply continuous_snd).measurable.comp
        ((hD.measurable.comp measurable_fst).prodMk
          ((measurable_momentumTransfer K hk hK.measurable_ang).comp
            (measurable_fst.sub measurable_snd))))
  let c := (C : ℝ) * angularMomentConst 3 s
  have hc : 0 ≤ c := mul_nonneg C.coe_nonneg (angularMomentConst_nonneg hs)
  refine ⟨hAm, (max (B : ℝ) (2 * C₀) + C₁) * c, ?_, fun v w => ?_⟩
  · have h₀ : 0 ≤ C₀ := apply_nonneg _ _
    have h₁ : 0 ≤ C₁ := apply_nonneg _ _
    positivity
  have hF := hK.hasFiniteMomentumTransfer (by decide : 2 ≤ 3) hs
  have h₁ : ‖fderiv ℝ T v‖ ≤ C₁ := SchwartzMap.norm_le_seminorm ℝ D v
  have h₂ := norm_integral_angularRemainder_le hF (fun _ _ => le_rfl)
    T.differentiable (SchwartzMap.norm_le_seminorm ℝ T) hB v w
  have h₃ := ((fderiv ℝ T v).le_opNorm _).trans
    (mul_le_mul h₁ (norm_momentumTransfer_le hF hF (fun _ _ => le_rfl) (v - w))
      (norm_nonneg _) (apply_nonneg _ _))
  obtain ⟨h₄, h₅⟩ := weak_test_remainder_le hK hs hγ hγ₁ hkin v w
  refine (norm_add_le _ _).trans ((add_le_add h₂ h₃).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left h₄ (le_trans B.coe_nonneg (le_max_left _ _)))
    (mul_le_mul_of_nonneg_left h₅ (apply_nonneg _ _))).trans_eq ?_
  change max (B : ℝ) (2 * C₀) * (c * (bracket v ^ 3 * bracket w ^ 3)) +
    C₁ * (c * (bracket v ^ 3 * bracket w ^ 3)) =
      (max (B : ℝ) (2 * C₀) + C₁) * c * (bracket v ^ 3 * bracket w ^ 3)
  ring

/-- The weak collision test kernel admits a polynomial bound of degree three in each velocity
variable. -/
private theorem exists_weak_test_kernel {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (T : 𝓢(V, ℂ)) :
    ∃ A : Z → ℂ, Measurable A ∧
      (∀ g H : V → ℝ, weakCollision K g H T = ∫ v, ∫ w, (g w * H v) • A (v, w)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ v w, ‖A (v, w)‖ ≤ D * (bracket v ^ 3 * bracket w ^ 3) := by
  obtain ⟨hm, hD⟩ := weak_test_kernel_properties hK hk hs hγ hγ₁ hkin T
  exact ⟨weakTestKernel K T, hm, fun _ _ => rfl, hD⟩

/-- If `HasAngularTailBound K s C` and `s < 1`, then `fun σ => angularRemainder K T v w σ` is
integrable with respect to `sphereMeasure 3`. -/
private theorem integrable_angularRemainder_schwartz {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hs : s < 1) (T : 𝓢(V, ℂ)) (v w : V) :
    Integrable (fun σ => angularRemainder K T v w σ) (sphereMeasure 3) := by
  let D := SchwartzMap.fderivCLM ℝ V ℂ T
  let D₂ := SchwartzMap.fderivCLM ℝ V (V →L[ℝ] ℂ) D
  let B : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 D₂, apply_nonneg _ _⟩
  have hB : LipschitzWith B (fderiv ℝ T) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) D.differentiable
    intro v
    exact SchwartzMap.norm_le_seminorm ℝ D₂ v
  exact (hK.hasFiniteMomentumTransfer (by decide : 2 ≤ 3) hs).integrable_angularRemainder
    T.differentiable (SchwartzMap.norm_le_seminorm ℝ T) hB v w

/-- If `HasAngularTailBound K s C` and `s < 1`, then `weakTestKernel K (T + U) z` equals
`weakTestKernel K T z + weakTestKernel K U z`. -/
private theorem weakTestKernel_add {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hs : s < 1) (T U : 𝓢(V, ℂ)) (z : Z) :
    weakTestKernel K (T + U) z = weakTestKernel K T z + weakTestKernel K U z := by
  have hcoe : ((T + U : 𝓢(V, ℂ)) : V → ℂ) = (T : V → ℂ) + (U : V → ℂ) := rfl
  have h (σ : _) : angularRemainder K (T + U : 𝓢(V, ℂ)) z.1 z.2 σ =
      angularRemainder K T z.1 z.2 σ + angularRemainder K U z.1 z.2 σ := by
    simp only [angularRemainder, hcoe,
      fderiv_add (T.differentiable z.1) (U.differentiable z.1), add_apply]
    split_ifs <;> simp only [← smul_add] <;> abel
  unfold weakTestKernel
  simp_rw [h, integral_add (integrable_angularRemainder_schwartz hK hs T _ _)
    (integrable_angularRemainder_schwartz hK hs U _ _), hcoe,
    fderiv_add (T.differentiable z.1) (U.differentiable z.1), add_apply]
  abel

/-- `weakTestKernel K (c • T) z` equals `c • weakTestKernel K T z`. -/
private theorem weakTestKernel_smul (K : CollisionKernel 3) (c : ℂ) (T : 𝓢(V, ℂ)) (z : Z) :
    weakTestKernel K (c • T) z = c • weakTestKernel K T z := by
  have hcoe : ((c • T : 𝓢(V, ℂ)) : V → ℂ) = c • (T : V → ℂ) := rfl
  have h (σ : _) :
      angularRemainder K (c • T : 𝓢(V, ℂ)) z.1 z.2 σ =
      c • angularRemainder K T z.1 z.2 σ := by
    simp only [angularRemainder, hcoe,
      fderiv_const_smul (T.differentiable z.1) c, smul_apply]
    split_ifs <;> simp only [smul_sub, smul_zero, smul_comm (K.B _ _) c]
  unfold weakTestKernel
  simp_rw [h, integral_smul, hcoe, fderiv_const_smul (T.differentiable z.1) c,
    smul_apply, smul_add]

/-- If the map `fun v => bracket v ^ (3 : ℕ) * f v` belongs to $L^1$ with respect to `volume`,
then `f` is almost everywhere measurable. -/
private theorem aemeasurable_of_bracket_cube {f : V → ℝ}
    (hf : MemLp (fun v => bracket v ^ (3 : ℕ) * f v) 1 volume) : AEMeasurable f := by
  have hh := hf.aestronglyMeasurable.aemeasurable.div
    (continuous_bracket.pow 3).measurable.aemeasurable
  refine hh.congr (ae_of_all _ fun v => ?_)
  exact mul_div_cancel_left₀ (f v) (pow_ne_zero _ (bracket_pos v).ne')

/-- The product of the two velocity inputs and the weak test kernel is integrable against product
velocity measure. -/
private theorem integrable_weighted_weakTestKernel {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (T : 𝓢(V, ℂ))
    {F f : V → ℝ} (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume)
    (hf : MemLp (fun v => bracket v ^ (3 : ℕ) * f v) 1 volume) :
    Integrable (fun z : Z => (F z.2 * f z.1) • weakTestKernel K T z)
      (volume.prod volume) := by
  obtain ⟨hm, D, hD, hKern⟩ := weak_test_kernel_properties hK hk hs hγ hγ₁ hkin T
  have h₀ := (memLp_one_iff_integrable.mp hf).norm.mul_prod (memLp_one_iff_integrable.mp hF).norm
  refine (h₀.const_mul D).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (((aemeasurable_of_bracket_cube hF).comp_snd.mul
      (aemeasurable_of_bracket_cube hf).comp_fst).aestronglyMeasurable.smul hm.aestronglyMeasurable)
  · rw [norm_smul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (hKern z.1 z.2) (by positivity)).trans_eq ?_
    simp only [norm_mul, Real.norm_of_nonneg (pow_nonneg (bracket_pos _).le 3)]
    ring

/-- With the two cube-weighted integrable inputs, the cancellation
pairing is complex linear in the Schwartz test. -/
def weakCollisionSchwartzTestₗ {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {F f : V → ℝ} (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume)
    (hf : MemLp (fun v => bracket v ^ (3 : ℕ) * f v) 1 volume) : 𝓢(V, ℂ) →ₗ[ℂ] ℂ := by
  let I (T : 𝓢(V, ℂ)) (z : Z) := (F z.2 * f z.1) • weakTestKernel K T z
  have hi (T : 𝓢(V, ℂ)) : Integrable (I T) (volume.prod volume) :=
    integrable_weighted_weakTestKernel hK hk hs hγ hγ₁ hkin T hF hf
  have he (T : 𝓢(V, ℂ)) : weakCollision K F f T = ∫ z, I T z ∂volume.prod volume := by
    rw [integral_prod _ (hi T)]
    rfl
  refine { toFun := fun T => weakCollision K F f T
           map_add' := fun T U => ?_
           map_smul' := fun c T => ?_ }
  · rw [he, he, he, ← integral_add (hi T) (hi U)]
    exact integral_congr_ae (ae_of_all _ fun z => by
      simp only [I, weakTestKernel_add hK hs, smul_add])
  · rw [RingHom.id_apply, he, he, ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun z => by
      simp only [I, weakTestKernel_smul, smul_comm (F z.2 * f z.1) c])

/-- The continuous Schwartz test functional agrees with the weak collision pairing on each test.
-/
@[simp]
theorem weakCollisionSchwartzTestₗ_apply {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {F f : V → ℝ} (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume)
    (hf : MemLp (fun v => bracket v ^ (3 : ℕ) * f v) 1 volume) (T : 𝓢(V, ℂ)) :
    weakCollisionSchwartzTestₗ hK hk hs hγ hγ₁ hkin hF hf T = weakCollision K F f T := rfl

/-- A fixed Schwartz velocity test gives a continuous bilinear form on
the two weighted velocity moment spaces used in the weak frozen equation. -/
theorem exists_bilinear_weakCollision_fixed_test {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (T : 𝓢(V, ℂ)) :
    let L₁ := Lp ℝ 1 (volume : Measure V)
    ∃ Q : L₁ →L[ℝ] L₁ →L[ℝ] ℂ, ∀ {F f : V → ℝ}
      (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume)
      (hf : MemLp (fun v => bracket v ^ (3 : ℕ) * f v) 1 volume),
      Q (hF.toLp _) (hf.toLp _) = weakCollision K F f T := by
  intro L₁
  obtain ⟨A, hAm, he, D, hD, hA⟩ := exists_weak_test_kernel hK hk hs hγ hγ₁ hkin T
  let J (v : V) := bracket v ^ (3 : ℕ)
  have hJ (v : V) : 0 < J v := pow_pos (bracket_pos v) _
  have hJm : Measurable J := continuous_bracket.measurable.pow_const _
  let R (z : Z) := (J z.1 * J z.2)⁻¹ • A z
  have hRm : Measurable R :=
    (((hJm.comp measurable_fst).mul (hJm.comp measurable_snd)).inv).smul hAm
  have hR (z : Z) : ‖R z‖ ≤ D := by
    unfold R
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos (hJ _) (hJ _)).le)]
    apply (mul_le_mul_of_nonneg_left (hA z.1 z.2)
      (inv_nonneg.mpr (mul_pos (hJ _) (hJ _)).le)).trans_eq
    change (J z.1 * J z.2)⁻¹ * (D * (J z.1 * J z.2)) = D
    field_simp [(hJ z.1).ne', (hJ z.2).ne']
  let I (a b : L₁) (z : Z) := (a z.2 * b z.1) • R z
  have hina (a : L₁) : Integrable (a : V → ℝ) :=
    memLp_one_iff_integrable.mp (Lp.memLp a)
  have hind (a b : L₁) : Integrable (fun z : Z => ‖b z.1‖ * ‖a z.2‖)
      (volume.prod volume) := (hina b).norm.mul_prod (hina a).norm
  have hi (a b : L₁) : Integrable (I a b) (volume.prod volume) := by
    refine ((hind a b).const_mul D).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((Lp.stronglyMeasurable a).measurable.comp measurable_snd).mul
        ((Lp.stronglyMeasurable b).measurable.comp measurable_fst) |>.smul hRm).aestronglyMeasurable
    · change ‖(a z.2 * b z.1) • R z‖ ≤ D * (‖b z.1‖ * ‖a z.2‖)
      rw [norm_smul, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hR z) (by positivity)).trans_eq (by ring)
  let Q₀ := LinearMap.mk₂ ℝ (fun (a b : L₁) => ∫ z, I a b z ∂volume.prod volume)
    (fun a a' b => by
      rw [← integral_add (hi a b) (hi a' b)]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add a a')]
        with z hz
      simp only [I, hz, Pi.add_apply, add_mul, add_smul])
    (fun r a b => by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul r a)]
        with z hz
      simp only [I, hz, Pi.smul_apply, smul_eq_mul, mul_smul])
    (fun a b b' => by
      rw [← integral_add (hi a b) (hi a b')]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add b b')]
        with z hz
      simp only [I, hz, Pi.add_apply, mul_add, add_smul])
    (fun r a b => by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul r b)]
        with z hz
      simp only [I, hz, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm, mul_smul])
  have hQ (a b : L₁) : ‖Q₀ a b‖ ≤ D * ‖a‖ * ‖b‖ := by
    refine (norm_integral_le_of_norm_le ((hind a b).const_mul D)
      (ae_of_all _ fun z => ?_)).trans_eq ?_
    · change ‖(a z.2 * b z.1) • R z‖ ≤ D * (‖b z.1‖ * ‖a z.2‖)
      rw [norm_smul, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hR z) (by positivity)).trans_eq (by ring)
    · rw [integral_const_mul, integral_prod_mul (fun v : V => ‖b v‖) (fun v : V => ‖a v‖),
        integral_norm_eq_lintegral_enorm
        (hina b).aestronglyMeasurable,
        integral_norm_eq_lintegral_enorm (hina a).aestronglyMeasurable]
      rw [← eLpNorm_one_eq_lintegral_enorm, ← eLpNorm_one_eq_lintegral_enorm,
        ← Lp.norm_def b, ← Lp.norm_def a]
      ring
  refine ⟨Q₀.mkContinuous₂ D hQ, fun {F f} hF hf => ?_⟩
  change (∫ z, I (hF.toLp _) (hf.toLp _) z ∂volume.prod volume) = _
  rw [he, integral_prod _ (hi _ _)]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with v hv
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with w hw
  simp only [I, R, hv, hw, smul_smul]
  congr 1
  change (J w * F w * (J v * f v)) * (J v * J w)⁻¹ = F w * f v
  field_simp [(hJ v).ne', (hJ w).ne']

set_option maxHeartbeats 1000000 in
/-- The weak pairing with a Schwartz test depends only on the two
almost-everywhere classes in the cube-weighted moment space. -/
theorem weakCollision_congr_weighted_moments {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {F G f g : V → ℝ} (hFG : F =ᵐ[volume] G) (hfg : f =ᵐ[volume] g)
    (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume)
    (hf : MemLp (fun v => bracket v ^ (3 : ℕ) * f v) 1 volume) (T : 𝓢(V, ℂ)) :
    weakCollision K F f T = weakCollision K G g T := by
  obtain ⟨Q, hQ⟩ := exists_bilinear_weakCollision_fixed_test hK hk hs hγ hγ₁ hkin T
  have hFG' : (fun v => bracket v ^ (3 : ℕ) * F v) =ᵐ[volume]
      (fun v => bracket v ^ (3 : ℕ) * G v) :=
    hFG.mono fun v hv => congrArg (bracket v ^ (3 : ℕ) * ·) hv
  have hfg' : (fun v => bracket v ^ (3 : ℕ) * f v) =ᵐ[volume]
      (fun v => bracket v ^ (3 : ℕ) * g v) :=
    hfg.mono fun v hv => congrArg (bracket v ^ (3 : ℕ) * ·) hv
  have hG := hF.ae_eq hFG'
  have hg := hf.ae_eq hfg'
  have h₁ : hF.toLp _ = hG.toLp _ :=
    Lp.ext (hF.coeFn_toLp.trans (hFG'.trans hG.coeFn_toLp.symm))
  have h₂ : hf.toLp _ = hg.toLp _ :=
    Lp.ext (hf.coeFn_toLp.trans (hfg'.trans hg.coeFn_toLp.symm))
  rw [← hQ hF hf, ← hQ hG hg, h₁, h₂]

/-- For a fixed Schwartz second input and a fixed Schwartz test, the
cancellation-form weak collision is continuous in the weighted square norm
of its first input. This identifies the extension in Proposition 3.3. -/
theorem exists_weakCollision_fixed_schwartz_test_of_weightedL2 {K : CollisionKernel 3}
    {s γ b : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hb : 9 / 2 < b)
    (H : 𝓢(V, ℝ)) (T : 𝓢(V, ℂ)) :
    ∃ R : L →L[ℝ] ℂ, ∀ {g : V → ℝ}
      (hg : MemLp (fun w => bracket w ^ b * g w) 2 volume),
      R (hg.toLp _) = weakCollision K g H T := by
  obtain ⟨A, hAm, he, D, hD, hA⟩ := exists_weak_test_kernel hK hk hs hγ hγ₁ hkin T
  let J (w : V) := ∫ v, H v • A (v, w)
  have hJm : Measurable J := by
    have hJ' : StronglyMeasurable (fun z : Z => H z.2 • A (z.2, z.1)) :=
      (H.continuous.measurable.comp measurable_snd).stronglyMeasurable.smul
        (hAm.comp measurable_swap).stronglyMeasurable
    exact hJ'.integral_prod_right'.measurable
  let U (v : V) := bracket v ^ 3 * ‖H v‖
  have hUi : Integrable U := by
    have hint : Integrable (weightedSchwartzCLM 3 H : V → ℝ) :=
      (weightedSchwartzCLM 3 H).integrable
    simpa only [U, weightedSchwartzCLM_apply, norm_mul,
      Real.norm_of_nonneg (bracket_rpow_nonneg _ _),
      show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (bracket_pos _).le 3)] using hint.norm
  let B := D * ∫ v, U v
  have hB : 0 ≤ B := mul_nonneg hD (integral_nonneg fun _ => by
    exact mul_nonneg (pow_nonneg (bracket_pos _).le _) (norm_nonneg _))
  have hJ (w : V) : ‖J w‖ ≤ B * bracket w ^ 3 := by
    refine (norm_integral_le_of_norm_le (hUi.const_mul (D * bracket w ^ 3))
      (ae_of_all _ fun v => ?_)).trans_eq ?_
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hA v w) (norm_nonneg _)).trans_eq (by unfold U; ring)
    · rw [integral_const_mul]
      unfold B
      ring
  let W (w : V) := bracket w ^ (-b) • J w
  have hWm : Measurable W := (continuous_bracket_rpow _).measurable.smul hJm
  have hW (w : V) : ‖W w‖ ≤ B * bracket w ^ (3 - b) := by
    unfold W
    rw [norm_smul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    refine (mul_le_mul_of_nonneg_left (hJ w) (bracket_rpow_nonneg _ _)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_natCast (bracket w) 3, ← Real.rpow_add (bracket_pos w)]
    congr 2
    ring
  have hWb : MemLp (fun w : V => bracket w ^ (3 - b)) 2 volume := by
    apply (memLp_two_iff_integrable_sq (continuous_bracket_rpow _).aestronglyMeasurable).mpr
    have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure V))
      (r := 2 * (b - 3)) (by norm_num [Vel, finrank_euclideanSpace_fin]; linarith)
    refine h.congr (ae_of_all _ fun v => ?_)
    change _ = (bracket v ^ (3 - b)) ^ 2
    rw [bracket_rpow_eq, ← Real.rpow_natCast ((1 + ‖v‖ ^ 2) ^ ((3 - b) / 2)) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖v‖ ^ 2)]
    push_cast
    ring_nf
  have hWL : MemLp W 2 volume := (hWb.const_smul B).of_le hWm.aestronglyMeasurable
    (ae_of_all _ fun w => by
      simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg hB,
        Real.norm_of_nonneg (bracket_rpow_nonneg _ _)] using hW w)
  have hi (a : L) : Integrable (fun w => a w • W w) := by
    have hm : Integrable (fun w => ‖a w‖ * ‖W w‖) := (Lp.memLp a).norm.integrable_mul hWL.norm
    exact hm.mono' ((Lp.memLp a).aestronglyMeasurable.smul hWL.aestronglyMeasurable)
      (ae_of_all _ fun w => le_of_eq (norm_smul _ _))
  let R₀ : L →ₗ[ℝ] ℂ :=
    { toFun := fun a => ∫ w, a w • W w
      map_add' := fun a z => by
        rw [← integral_add (hi a) (hi z)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add a z] with w hw
        rw [hw, Pi.add_apply, add_smul]
      map_smul' := fun t a => by
        rw [RingHom.id_apply, ← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul t a] with w hw
        rw [hw, Pi.smul_apply, smul_assoc] }
  have hR (a : L) : ‖R₀ a‖ ≤ (eLpNorm W 2 volume).toReal * ‖a‖ := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1)
      (Lp.memLp a).aestronglyMeasurable hWL.aestronglyMeasurable (· • ·) 1
      (ae_of_all _ fun w => by rw [nnnorm_smul, one_mul])
    simp only [ENNReal.coe_one, one_mul] at h
    have h' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (Lp.memLp a).eLpNorm_ne_top hWL.eLpNorm_ne_top) h
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm
      (hi a).aestronglyMeasurable, ENNReal.toReal_mul, ← Lp.norm_def, mul_comm] at h'
    exact (norm_integral_le_integral_norm _).trans h'
  refine ⟨R₀.mkContinuous _ hR, fun {g} hg => ?_⟩
  let q := hg.toLp _
  let g₀ (w : V) := bracket w ^ (-b) * q w
  have hg₀ : g₀ =ᵐ[volume] g := by
    filter_upwards [hg.coeFn_toLp] with w hw
    change bracket w ^ (-b) * q w = g w
    rw [hw, ← mul_assoc, ← Real.rpow_add (bracket_pos w), neg_add_cancel,
      Real.rpow_zero, one_mul]
  rw [he]
  have hcongr : (∫ v, ∫ w, (g w * H v) • A (v, w)) =
      ∫ v, ∫ w, (g₀ w * H v) • A (v, w) := by
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae ?_)
    filter_upwards [hg₀] with w hw
    rw [hw]
  rw [hcongr]
  have hdom : Integrable (fun z : Z => D * (U z.1 * (bracket z.2 ^ (3 - b) * ‖q z.2‖)))
      (volume.prod volume) := (hUi.mul_prod (hWb.integrable_mul (Lp.memLp q).norm)).const_mul _
  have hInt : Integrable (Function.uncurry (fun v w : V => (g₀ w * H v) • A (v, w)))
      (volume.prod volume) := by
    refine hdom.mono' ?_ (ae_of_all _ fun z => ?_)
    · have hgm : Measurable g₀ :=
        (continuous_bracket_rpow _).measurable.mul (Lp.stronglyMeasurable q).measurable
      exact (((hgm.comp measurable_snd).mul (H.continuous.measurable.comp measurable_fst)).smul
        hAm).aestronglyMeasurable
    · change ‖(g₀ z.2 * H z.1) • A z‖ ≤ _
      rw [norm_smul, norm_mul]
      refine (mul_le_mul_of_nonneg_left (hA z.1 z.2) (by positivity)).trans_eq ?_
      rw [show ‖g₀ z.2‖ = bracket z.2 ^ (-b) * ‖q z.2‖ from by
        rw [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]]
      have hpow : bracket z.2 ^ (-b) * bracket z.2 ^ (3 : ℕ) = bracket z.2 ^ (3 - b) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (bracket_pos _)]
        congr 1
        push_cast
        ring
      unfold U
      rw [← hpow]
      ring
  rw [integral_integral_swap hInt]
  change (∫ w, q w • W w) = _
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change q w • (bracket w ^ (-b) • (∫ v, H v • A (v, w))) =
    (∫ v, (g₀ w * H v) • A (v, w))
  rw [← smul_assoc, smul_eq_mul, mul_comm (q w), ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  change (bracket w ^ (-b) * q w) • (H v • A (v, w)) = (g₀ w * H v) • A (v, w)
  rw [smul_smul]

end KineticTheory.Boltzmann.AMSY
