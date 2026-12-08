import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.GaussianIntegration
import Mathlib.MeasureTheory.Integral.MeanInequalities
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.SegmentIntegralBounds
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.PowerGaussian
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Kernel

/-! # Integrable angular moments used for the modified weight commutator -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1

/-- A finite angular moment controls the integral at an incoming velocity
and along its segment to the outgoing velocity. -/
theorem exists_lintegral_angular_moment_segment_le
    {K : CollisionKernel 3} {s ν : ℝ} {C : ℝ≥0} (hB : HasAngularTailBound K s C)
    (hfw : IsForwardSupported K) (hν : 0 < ν) (hνs : 2 * s < ν) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ u : V, ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ {F : V → ℝ≥0∞}, Continuous F →
      (∫⁻ v : V, ∫⁻ σ : S, ENNReal.ofReal
        (K.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
          Real.arccos (⟪v - u, (σ : V)⟫ / ‖v - u‖) ^ ν) *
        F (AffineMap.lineMap v (postVel v u σ) τ) ∂sphereMeasure 3) ≤ A * ∫⁻ v, F v := by
  let b (c : ℝ) := ENNReal.ofReal (K.ang c * Real.arccos c ^ ν)
  let D : ℝ≥0∞ := C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1) *
    (ν / (ν - 2 * s) * Real.pi ^ (ν - 2 * s))) +
    b 0 * sphereMeasure 3 univ
  refine ⟨2 ^ (3 : ℕ) * D, by dsimp only [D, b]; finiteness, fun u τ hτ {F} hF => ?_⟩
  have hb : Measurable b :=
    (hB.measurable_ang.mul (Real.continuous_arccos.measurable.pow_const _)).ennreal_ofReal
  have hz (c : ℝ) (hc : -1 ≤ c) (hc' : c < 0) : b c = 0 := by
    simp only [b, hfw.ang_eq_zero ⟨hc, hc'⟩, zero_mul, ENNReal.ofReal_zero]
  have hA (a l : ℝ) (hl : 0 ≤ l) (hla : l < a) (_ : a + l = 1) (w : V) :
      (∫⁻ σ : S, b (⟪smulAddNormSmulInv a l (σ : V) w, (σ : V)⟫ /
        ‖smulAddNormSmulInv a l (σ : V) w‖) ∂sphereMeasure 3) ≤ D := by
    by_cases hw : w = 0
    · subst w
      have hzσ (σ : S) : smulAddNormSmulInv a l (σ : V) (0 : V) = 0 := by
        simp [smulAddNormSmulInv]
      simp only [hzσ, inner_zero_left, zero_div, lintegral_const, D]
      exact le_add_self (a := b 0 * sphereMeasure 3 univ)
    let e := ‖w‖⁻¹ • w
    have he : ‖e‖ = 1 := norm_smul_inv_norm hw
    have hF (t : ℝ) (_ : t ∈ Ioo (-1 : ℝ) 0) (r : ℝ) : b t = 0 :=
      hz t (le_of_lt ‹t ∈ Ioo (-1 : ℝ) 0›.1) ‹t ∈ Ioo (-1 : ℝ) 0›.2
    refine (PDEResLib.lintegral_toSphere_smulAddNormSmulInv_le
      (by simp [Vel]) hl hla hw he (f := fun t _ => b t)
      (hb.comp measurable_fst) hF).trans ?_
    exact (hB.lintegral_sphere_arccos_rpow_le (by decide) he hν hνs).trans le_self_add
  exact lintegral_lintegral_mul_comp_lineMap_postVel_le
    (B := fun _ c => b c) (hb.comp measurable_snd) (fun _ _ => ENNReal.ofReal_ne_top)
    (fun _ => hz) hA u hF hτ

/-- A finite angular moment with a Gaussian at either endpoint bounds
the slice of an unweighted L² input by the relative kinetic weight. -/
theorem exists_lintegral_angular_gaussian_l2_slice_le
    {K : CollisionKernel 3} {s ν p : ℝ} {C : ℝ≥0} (hB : HasAngularTailBound K s C)
    (hfw : IsForwardSupported K) (hν : 0 < ν) (hνs : 2 * s < ν)
    (hp : -(3 / 2 : ℝ) < p) {a : ℝ} (ha : 0 < a) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ u : V, ∀ o : Bool, ∀ {f : V → ℝ}, Continuous f →
      (∫⁻ v : V, ∫⁻ σ : S, ENNReal.ofReal
        (K.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
          Real.arccos (⟪v - u, (σ : V)⟫ / ‖v - u‖) ^ ν * ‖v - u‖ ^ p *
          Real.exp (-(a * ‖if o then postVel v u σ else v‖ ^ 2)) * |f v|)
        ∂sphereMeasure 3) ≤
      A * ENNReal.ofReal (bracket u ^ p) * eLpNorm f 2 (volume : Measure V) := by
  obtain ⟨D, hD, hangle⟩ := exists_lintegral_angular_moment_segment_le hB hfw hν hνs
  obtain ⟨B, hB', hGaussian⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := V) (2 * p) 0 0 (by simp [Vel]; linarith) (ρ := 2 * a) (by positivity)
  let L := ENNReal.ofReal ((2 : ℝ) ^ |2 * p|)
  let q : ℝ := 1 / 2
  have hq : 0 ≤ q := by norm_num [q]
  refine ⟨(L * D * B) ^ q * D ^ q, by dsimp only [L]; finiteness,
    fun u o {f} hf => ?_⟩
  let μ : Measure (V × S) := volume.prod (sphereMeasure 3)
  let w (x : V × S) := postVel x.1 u x.2
  let y (x : V × S) := if o then w x else x.1
  let r (x : V × S) := ‖x.1 - u‖
  let c (x : V × S) := ⟪x.1 - u, (x.2 : V)⟫ / r x
  let b (x : V × S) := K.ang (c x) * Real.arccos (c x) ^ ν
  let G (v : V) := Real.exp (-(a * ‖v‖ ^ 2))
  let X (x : V × S) := Real.sqrt (b x) * r x ^ p * G (y x)
  let Y (x : V × S) := Real.sqrt (b x) * |f x.1|
  have hr (x : V × S) : 0 ≤ r x := norm_nonneg _
  have hb (x : V × S) : 0 ≤ b x :=
    mul_nonneg (K.ang_nonneg _) (Real.rpow_nonneg (Real.arccos_nonneg _) _)
  have hc : Measurable c := by unfold c r; fun_prop
  have hbm : Measurable b :=
    (hB.measurable_ang.comp hc).mul ((Real.continuous_arccos.measurable.comp hc).pow_const _)
  have hy : Continuous y := by
    cases o <;> simp only [y, w, Bool.false_eq_true, if_false, if_true, postVel] <;> fun_prop
  have hX : Measurable X := by unfold X; fun_prop
  have hY : Measurable Y := by unfold Y; fun_prop
  let F (v : V) := ‖v - u‖ₑ ^ (2 * p) * ENNReal.ofReal (Real.exp (-((2 * a) * ‖v‖ ^ 2)))
  have hF : Continuous F := by
    apply Continuous.ennreal_mul
    · exact ENNReal.continuous_rpow_const.comp (continuous_enorm.comp
        (continuous_id.sub continuous_const))
    · exact ENNReal.continuous_ofReal.comp (by fun_prop)
    · exact fun _ => Or.inr ENNReal.ofReal_ne_top
    · exact fun _ => Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
  have hrad : (∫⁻ v, F v) ≤ B * ENNReal.ofReal (bracket u ^ (2 * p)) := by
    rw [← lintegral_add_right_eq_self F u]
    let J (z : V) := ENNReal.ofReal (‖z‖ ^ (2 * p) *
      Real.exp (-((2 * a) * ‖z + u‖ ^ 2)))
    calc
      (∫⁻ z, F (z + u)) = ∫⁻ z, J z := ?_
      _ ≤ _ := by simpa only [J, Real.rpow_zero, mul_one, add_zero] using hGaussian u
    apply lintegral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure V) 0] with z hz
    simp only [F, J, add_sub_cancel_right]
    rw [← ofReal_norm z, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hz),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  have hXX (x : V × S) : ‖X x‖ₑ ^ (2 : ℝ) ≤ L * (ENNReal.ofReal (b x) * F (y x)) := by
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs]
    have hXX' : X x ^ 2 = b x * r x ^ (2 * p) * Real.exp (-((2 * a) * ‖y x‖ ^ 2)) := by
      rw [show X x = Real.sqrt (b x) * r x ^ p * G (y x) from rfl, mul_pow, mul_pow,
        Real.sq_sqrt (hb x), ← Real.rpow_two (r x ^ p), ← Real.rpow_mul (hr x)]
      unfold G
      rw [pow_two (Real.exp _), ← Real.exp_add]
      congr 2 <;> ring
    rw [hXX']
    by_cases hfw' : 0 ≤ ⟪x.1 - u, (x.2 : V)⟫
    · have hj : ENNReal.ofReal (r x ^ (2 * p)) ≤ L * ‖y x - u‖ₑ ^ (2 * p) := by
        have h₁ : ‖y x - u‖ ≤ r x := by
          cases o
          · exact le_rfl
          · change ‖w x - u‖ ≤ r x
            rw [show w x - u = postVel (x.1 - u) 0 x.2 by rw [← postVel_sub]]
            exact norm_postVel_zero_le (norm_eq_of_mem_sphere x.2)
        have h₂ : r x / 2 ≤ ‖y x - u‖ := by
          cases o
          · exact div_le_self (hr x) (by norm_num)
          · change r x / 2 ≤ ‖w x - u‖
            rw [show w x - u = postVel (x.1 - u) 0 x.2 by rw [← postVel_sub]]
            exact half_norm_le_norm_postVel_zero (norm_eq_of_mem_sphere x.2) hfw'
        rcases (hr x).eq_or_lt with hzero | hpos
        · have hz : ‖y x - u‖ = 0 := le_antisymm (h₁.trans hzero.ge) (norm_nonneg _)
          rw [← hzero, ← ofReal_norm (y x - u), hz]
          by_cases hp₀ : 2 * p = 0
          · simp only [hp₀, Real.rpow_zero, ENNReal.rpow_zero, ENNReal.ofReal_one, mul_one, L,
              abs_zero, Real.rpow_zero, le_rfl]
          · simp only [Real.zero_rpow hp₀, ENNReal.ofReal_zero, zero_le]
        · have hypos := (half_pos hpos).trans_le h₂
          rw [← ofReal_norm (y x - u), ENNReal.ofReal_rpow_of_pos hypos,
            show L = ENNReal.ofReal ((2 : ℝ) ^ |2 * p|) from rfl,
            ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rcases le_or_gt 0 (2 * p) with hp₀ | hp₀
          · rw [abs_of_nonneg hp₀, ← Real.mul_rpow (by norm_num) hypos.le]
            exact Real.rpow_le_rpow hpos.le (by linarith) hp₀
          · exact (Real.rpow_le_rpow_of_nonpos hypos h₁ hp₀.le).trans
              (le_mul_of_one_le_left (Real.rpow_nonneg hypos.le _)
                (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
      rw [ENNReal.ofReal_mul (mul_nonneg (hb x) (Real.rpow_nonneg (hr x) _)),
        ENNReal.ofReal_mul (hb x)]
      unfold F
      refine (mul_le_mul_left (mul_le_mul_right hj _) _).trans_eq ?_
      ac_rfl
    · have hz : K.ang (c x) = 0 := hfw.ang_div_norm_eq_zero_of_inner_neg
        (norm_eq_of_mem_sphere x.2) (lt_of_not_ge hfw')
      simp only [b, hz, zero_mul, ENNReal.ofReal_zero, zero_le]
  have hFm : Measurable (fun x => ENNReal.ofReal (b x) * F (y x)) :=
    hbm.ennreal_ofReal.mul (hF.measurable.comp hy.measurable)
  have hF' : (∫⁻ x, ENNReal.ofReal (b x) * F (y x) ∂μ) ≤ D * ∫⁻ v, F v := by
    rw [lintegral_prod (fun x => ENNReal.ofReal (b x) * F (y x)) hFm.aemeasurable]
    cases o
    · simpa only [b, c, r, y, Bool.false_eq_true, if_false, AffineMap.lineMap_apply_zero] using
        hangle u 0 (left_mem_Icc.mpr zero_le_one) hF
    · simpa only [b, c, r, y, w, if_true, AffineMap.lineMap_apply_one] using
        hangle u 1 (right_mem_Icc.mpr zero_le_one) hF
  have hX₂ : (∫⁻ x, ‖X x‖ₑ ^ (2 : ℝ) ∂μ) ≤
      L * D * B * ENNReal.ofReal (bracket u ^ (2 * p)) := by
    refine (lintegral_mono hXX).trans ?_
    rw [lintegral_const_mul _ hFm]
    exact (mul_le_mul_right (hF'.trans (mul_le_mul_right hrad D)) L).trans_eq (by ac_rfl)
  have hY₂ : (∫⁻ x, ‖Y x‖ₑ ^ (2 : ℝ) ∂μ)
    ≤ D * (eLpNorm f 2 (volume : Measure V)) ^ 2 := by
    have he (x : V × S) : ‖Y x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (b x) * ENNReal.ofReal (f x.1 ^ 2) := by
      rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.norm_eq_abs, sq_abs]
      dsimp only [Y]
      rw [mul_pow, Real.sq_sqrt (hb x), sq_abs, ENNReal.ofReal_mul (hb x)]
    simp_rw [he]
    have hm : Measurable (fun x => ENNReal.ofReal (b x) * ENNReal.ofReal (f x.1 ^ 2)) :=
      hbm.ennreal_ofReal.mul
        ((hf.measurable.comp measurable_fst).pow_const (2 : ℕ)).ennreal_ofReal
    rw [lintegral_prod _ hm.aemeasurable, eLpNorm_two_sq]
    simpa only [b, r, c, AffineMap.lineMap_apply_zero, ← ofReal_norm, Real.norm_eq_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, Function.comp_apply, Pi.pow_apply] using
        hangle u 0 (left_mem_Icc.mpr zero_le_one) (ENNReal.continuous_ofReal.comp (hf.pow 2))
  have hXY (x : V × S) : ENNReal.ofReal (b x * r x ^ p * G (y x) * |f x.1|) =
      ‖X x‖ₑ * ‖Y x‖ₑ := by
    rw [← enorm_mul, ← ofReal_norm]
    have hnonneg : 0 ≤ X x * Y x := by
      dsimp only [X, Y, G]
      positivity
    rw [Real.norm_of_nonneg hnonneg]
    congr 1
    dsimp only [X, Y]
    calc
      _ = (Real.sqrt (b x)) ^ 2 * r x ^ p * G (y x) * |f x.1| := by
        rw [Real.sq_sqrt (hb x)]
      _ = _ := by ring
  have hf₀ : Measurable (fun x => ENNReal.ofReal (b x * r x ^ p * G (y x) * |f x.1|)) := by
    have hr' : Continuous r := by unfold r; fun_prop
    have hG : Continuous G := by unfold G; fun_prop
    fun_prop
  change (∫⁻ v : V, ∫⁻ σ : S, ENNReal.ofReal
    (b (v, σ) * r (v, σ) ^ p * G (y (v, σ)) * |f v|) ∂sphereMeasure 3) ≤ _
  rw [← lintegral_prod _ hf₀.aemeasurable]
  simp_rw [hXY]
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hX.enorm.aemeasurable hY.enorm.aemeasurable
  change (∫⁻ x, ‖X x‖ₑ * ‖Y x‖ₑ ∂μ) ≤ _ at hc
  refine hc.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hX₂ hq)
    (ENNReal.rpow_le_rpow hY₂ hq)).trans_eq ?_)
  have hroot (N : ℝ≥0∞) : (N ^ (2 : ℕ)) ^ q = N := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * q = 1 by norm_num [q],
      ENNReal.rpow_one]
  have he : ENNReal.ofReal (bracket u ^ (2 * p)) = ENNReal.ofReal (bracket u ^ p) ^ (2 : ℕ) := by
    rw [← ENNReal.ofReal_pow (bracket_rpow_nonneg _ _), ← Real.rpow_two,
      ← Real.rpow_mul (bracket_pos _).le, mul_comm p 2]
  simp only [he, ENNReal.mul_rpow_of_nonneg _ _ hq, hroot]
  ac_rfl

/-- A displacement power against a Gaussian at either partner endpoint
has the expected weighted L² bound on the incoming test. -/
theorem exists_lintegral_angular_gaussian_test_le
    {K : CollisionKernel 3} {s γ ν : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hν : 0 < ν) (hνs : 2 * s < ν) (hp : -(3 / 2 : ℝ) < γ + ν)
    {a : ℝ} (ha : 0 < a) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (o : Bool) {f g : V → ℝ}, Continuous f → Measurable g →
      (∫⁻ x : (V × V) × S, ENNReal.ofReal (
        ‖x.1.1 - x.1.2‖ ^ ν * deviationAngle (x.1.1 - x.1.2) x.2 ^ ν *
        Real.exp (-(a * ‖if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2‖ ^ 2)) *
        |f x.1.2| * g x.1.1 ^ 2) ∂K.collisionMeasure) ≤
        A * eLpNorm f 2 (volume : Measure V) * weightedVelocityEnergy (γ + ν) g := by
  obtain ⟨R, hR, hk, hkin, he, _⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨B, hB⟩ := hR.exists_angular_tail_bound
  obtain ⟨A, hA, hslice⟩ :=
    exists_lintegral_angular_gaussian_l2_slice_le hB hR.forward_supported hν hνs hp ha
  refine ⟨A, hA, fun o {f g} hf hg => ?_⟩
  rw [he]
  let J : CollisionKernel 3 :=
    ⟨fun r => R.kin r * |r| ^ ν, fun c => R.ang c * Real.arccos c ^ ν,
      fun r => mul_nonneg (R.kin_nonneg _) (Real.rpow_nonneg (abs_nonneg r) _),
      fun c => mul_nonneg (R.ang_nonneg _) (Real.rpow_nonneg (Real.arccos_nonneg _) _)⟩
  let Z := (V × V) × S
  have hkJ : Measurable J.kin := hk.mul (continuous_abs.measurable.pow_const _)
  have hbJ : Measurable J.ang :=
    hR.measurable_angular.mul (Real.continuous_arccos.measurable.pow_const _)
  let F (p : (V × V) × (V × V)) :=
    ENNReal.ofReal (Real.exp (-(a * ‖if o then p.2.2 else p.1.2‖ ^ 2)) *
      |f p.1.2| * g p.1.1 ^ 2)
  have hF : Measurable F := by
    cases o <;> simp only [F, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  let b (x : Z) := ‖x.1.1 - x.1.2‖ ^ ν * deviationAngle (x.1.1 - x.1.2) x.2 ^ ν
  have hb : Measurable b := by unfold b deviationAngle; fun_prop
  have hb₀ (x : Z) : 0 ≤ b x := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (Real.arccos_nonneg _) _)
  have hR' : Measurable (fun x : Z => R.B (x.1.1 - x.1.2) x.2) :=
    R.measurable_B_comp hk hR.measurable_angular (by fun_prop) (by fun_prop)
  have hJ' : Measurable (fun x : Z => J.B (x.1.1 - x.1.2) x.2) :=
    J.measurable_B_comp hkJ hbJ (by fun_prop) (by fun_prop)
  have hmove : (∫⁻ x : Z, ENNReal.ofReal (b x *
      Real.exp (-(a * ‖if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2‖ ^ 2)) *
      |f x.1.2| * g x.1.1 ^ 2) ∂ R.collisionMeasure) =
        ∫⁻ x : Z, F (collisionPair x) ∂J.collisionMeasure := by
    have hLeft : Measurable (fun x : Z => ENNReal.ofReal
        (b x * Real.exp (-(a * ‖if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2‖ ^ 2)) *
          |f x.1.2| * g x.1.1 ^ 2)) := by
      cases o <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
    have hRight : Measurable (fun x : Z => F (collisionPair x)) :=
      hF.comp continuous_collisionPair.measurable
    rw [CollisionKernel.collisionMeasure, CollisionKernel.collisionMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hR'.ennreal_ofReal hLeft,
      lintegral_withDensity_eq_lintegral_mul _ hJ'.ennreal_ofReal hRight]
    apply lintegral_congr
    intro x
    simp only [Pi.mul_apply, F, collisionPair]
    rw [← ENNReal.ofReal_mul (R.B_nonneg _ _), ← ENNReal.ofReal_mul (J.B_nonneg _ _)]
    congr 1
    simp only [b, J, CollisionKernel.B, abs_of_nonneg (norm_nonneg _), deviationAngle]
    ring
  rw [hmove, lintegral_collisionPair_swap_labels J hkJ hbJ hF]
  let c (x : Z) := Real.exp (-(a * ‖if o then postVel x.1.1 x.1.2 x.2 else x.1.1‖ ^ 2)) *
    |f x.1.1|
  have hc : Measurable c := by
    cases o <;> simp only [c, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have hc₀ (x : Z) : 0 ≤ c x := mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  change (∫⁻ x : Z, ENNReal.ofReal (c x * g x.1.2 ^ 2) ∂J.collisionMeasure) ≤ _
  apply JFA.lintegral_mul_partner_sq_le_of_slice_le J hkJ hbJ hc hc₀ _ hg
  intro u
  refine (lintegral_mono fun v => lintegral_mono fun σ => ?_).trans
    ((hslice u o hf).trans_eq (mul_right_comm _ _ _))
  apply ENNReal.ofReal_le_ofReal
  have hr : ‖v - u‖ ^ γ * ‖v - u‖ ^ ν ≤ ‖v - u‖ ^ (γ + ν) := by
    rcases (norm_nonneg (v - u)).eq_or_lt with hzero | hpos
    · rw [← hzero, Real.zero_rpow hν.ne', mul_zero]
      exact Real.rpow_nonneg (by norm_num) _
    · rw [Real.rpow_add hpos]
  simp only [CollisionKernel.B, J, hkin _ (norm_nonneg _), abs_of_nonneg (norm_nonneg _), c]
  calc
    _ ≤ (‖v - u‖ ^ (γ + ν) * _) * _ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr
        (mul_nonneg (R.ang_nonneg _) (Real.rpow_nonneg (Real.arccos_nonneg _) _)))
        (hc₀ ((v, u), σ))
    _ = _ := by ring

end KineticTheory.Boltzmann.AMUXY.ARMA
