import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.CutoffCommutator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.LinearizedGap
import Mathlib.Analysis.Complex.OperatorNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedGap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator

/-!
# An `H¹` upper bound for the form of `L(µ)` on functions of bounded support

The repair of AMSY Lemma 4.1 (Bouchut's Theorem 1.3 instead of Proposition 1.1) writes the
transport source `χ Λ h` as `g₀ + ∑ⱼ ∂_{vⱼ} gⱼ` with `g₀, gⱼ ∈ L²`, by a Riesz representation in
the dual of `H¹_v`. This needs the form of `Λ` against test functions of bounded velocity
support to be bounded in `H¹`:

  `‖T ψ‖² = ¼ ∫ |Δψ|² dµ_B ≤ D (‖ψ‖² + ‖∇ψ‖²)` for `ψ ∈ C¹` vanishing outside a ball

(`exists_complexDirichletForm_le_of_support`), `D` depending on the radius. This is the upper
half of the comparison of the form with weighted `H^s` (AMUXY JFA (2012), Proposition 2.2), in
the cheap version with one full derivative; AMSY use it without proof.

**Proof.** As in `DMS/CutoffCommutator`, the kernel is replaced by its forward symmetrization
`J` (the form changes by a factor `2`), and the linearized form is bounded by twice the
non-isotropic energy `∫ µ⋆ (g′ - g)² + ∫ g⋆² (µ′^{1/2} - µ^{1/2})²` (AMUXY Proposition 2.1). The
second term is a weighted `L²` norm (AMUXY Lemma 2.6). In the first,
`(g′ - g)² ≤ |v′ - v|² ∫₀¹ |∇g(v + κ(v′ - v))|² dκ` (`ofReal_sub_sq_le_lintegral_fderiv`), and
at fixed `v⋆`, `κ` the change of variables `v ↦ v + κ(v′ - v)` of He's Lemma 2.1
(`lintegral_lintegral_mul_comp_lineMap_postVel_le`) with the angular moment (2.9)
(`HasAngularTailBound.lintegral_sphere_smulAddNormSmulInv_le`) gives `∫ |∇g|²`. The relative
speed is bounded on the support: for forward collisions `|v - v⋆| ≤ √2 |z - v⋆|` at every point
`z` of the segment, and `z` lies in the ball where `∇g ≠ 0`; the moment `∫ µ⋆ ⟨v⋆⟩^{γ+2}` is
finite.

Only the angular tail bound, the power kinetic factor and `γ + 2s ≥ 0` are used; no forward
support, no lower bound on the kernel.

## Main results

* `ofReal_sub_sq_le_lintegral_fderiv`: Taylor's formula along a segment, squared.
* `exists_collisionDifferenceEnergy_le_lintegral_fderiv`: `∫ µ⋆ (g′ - g)² ≤ D ∫ |∇g|²`.
* `exists_complexDirichletForm_le_of_support`: the `H¹` bound of the form.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-! ### Taylor's formula along a segment -/

/-- **Taylor's formula along a segment, squared**: for a `C¹` function,
`(g b - g a)² ≤ ∫₀¹ ‖b - a‖² ‖Dg(a + t (b - a))‖² dt`. -/
theorem ofReal_sub_sq_le_lintegral_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (a b : E) :
    ENNReal.ofReal ((g b - g a) ^ 2) ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (‖b - a‖ ^ 2 * ‖fderiv ℝ g (AffineMap.lineMap a b t)‖ ^ 2) := by
  set z : ℝ → E := fun t => AffineMap.lineMap a b t
  have hz : Continuous z := AffineMap.lineMap_continuous
  have hcont : Continuous fun t => fderiv ℝ g (z t) :=
    (hg.continuous_fderiv one_ne_zero).comp hz
  have hderiv (t : ℝ) : HasDerivAt (fun t => g (z t)) (fderiv ℝ g (z t) (b - a)) t := by
    have h1 : HasDerivAt z (b - a) t := by
      have := ((hasDerivAt_id t).smul_const (b - a)).add_const a
      simpa [z, AffineMap.lineMap_apply_module'] using this
    exact ((hg.differentiable one_ne_zero) (z t)).hasFDerivAt.comp_hasDerivAt t h1
  have hint : IntervalIntegrable (fun t => fderiv ℝ g (z t) (b - a)) volume 0 1 :=
    (hcont.clm_apply continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint
  simp only [z, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at hftc
  rw [intervalIntegral.integral_of_le zero_le_one] at hftc
  set F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (‖b - a‖ * ‖fderiv ℝ g (z t)‖)
  have hF : Measurable F := by
    unfold F; exact (continuous_const.mul (hcont.norm)).measurable.ennreal_ofReal
  have h1 : ‖g b - g a‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, F t := by
    rw [← hftc]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (((fderiv ℝ g (z t)).le_opNorm _).trans_eq (mul_comm _ _))
  have h2 : (∫⁻ t in Ioc (0 : ℝ) 1, F t) ^ 2 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, F t ^ 2 := by
    have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) 1))
      Real.HolderConjugate.two_two hF.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply,
      MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
      ENNReal.one_rpow, mul_one] at hCS
    have := ENNReal.rpow_le_rpow (z := 2) hCS (by norm_num)
    rw [← ENNReal.rpow_mul] at this
    norm_num at this
    simpa only [← ENNReal.rpow_natCast, ENNReal.rpow_two] using this
  calc ENNReal.ofReal ((g b - g a) ^ 2) = ‖g b - g a‖ₑ ^ 2 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    _ ≤ (∫⁻ t in Ioc (0 : ℝ) 1, F t) ^ 2 := by gcongr
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, F t ^ 2 := h2
    _ = _ := by
        refine lintegral_congr fun t => ?_
        simp only [F, ← ENNReal.ofReal_pow (by positivity : 0 ≤ ‖b - a‖ * ‖fderiv ℝ g (z t)‖)]
        congr 1
        ring

/-! ### The first part of the non-isotropic energy -/

section FirstEnergy

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-- The angular kernel at a fixed partner velocity: `Λ^{γ+2s} b(t) (1 - t)/2 1_{ρ sin ≤ Λ}
ρ^{2-2s}`, in the form of He's angular moment (2.9). -/
private def segmentKernel (K : CollisionKernel d) (s γ Λ ρ t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Λ ^ (γ + 2 * s)) * ENNReal.ofReal (K.ang t * ((1 - t) / 2) *
    |(Iic Λ).indicator (fun _ => (1 : ℝ)) (1 * (ρ * √((1 - t) / 2)))| * ρ ^ (2 - 2 * s))

/-- If `K.ang` is measurable, then the uncurried form of `segmentKernel K s γ Λ` is measurable. -/
private theorem measurable_segmentKernel {K : CollisionKernel d} (hb : Measurable K.ang)
    (s γ Λ : ℝ) : Measurable (Function.uncurry (segmentKernel K s γ Λ)) := by
  unfold segmentKernel
  have hi : Measurable fun p : ℝ × ℝ =>
      (Iic Λ).indicator (fun _ => (1 : ℝ)) (1 * (p.1 * √((1 - p.2) / 2))) :=
    (measurable_const.indicator measurableSet_Iic).comp (by fun_prop)
  exact measurable_const.mul ((((hb.comp measurable_snd).mul (by fun_prop)).mul
    (continuous_abs.measurable.comp hi)).mul
    (measurable_fst.pow_const _)).ennreal_ofReal

/-- The pointwise kernel bound: for a forward collision whose segment point `z` lies in the
ball of radius `ρ₀`, `B |v′ - v|² ≤ segmentKernel` with `Λ = √2 (ρ₀ + 1) ⟨v⋆⟩`. -/
private theorem ofReal_B_mul_le_segmentKernel {K : CollisionKernel d} {s γ ρ₀ : ℝ}
    (hfwd : IsForwardSupported K) (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hρ₀ : 0 ≤ ρ₀) (v w : Vel d) (σ : sphere (0 : Vel d) 1) {κ : ℝ}
    (hz : ‖AffineMap.lineMap v (postVel v w σ) κ‖ ≤ ρ₀) :
    ENNReal.ofReal (K.B (v - w) σ) * ENNReal.ofReal (‖postVel v w σ - v‖ ^ 2) ≤
      segmentKernel K s γ (√2 * ((ρ₀ + 1) * bracket w)) ‖v - w‖
        (⟪v - w, (σ : Vel d)⟫ / ‖v - w‖) := by
  set u := v - w
  set c := ⟪u, (σ : Vel d)⟫ / ‖u‖
  set Λ := √2 * ((ρ₀ + 1) * bracket w)
  have hσ : ‖(σ : Vel d)‖ = 1 := norm_eq_of_mem_sphere σ
  have hc1 : |c| ≤ 1 := abs_inner_div_norm_le_one u hσ
  have hB : K.B u σ = ‖u‖ ^ γ * K.ang c := by
    simp only [CollisionKernel.B, hk _ (norm_nonneg u), c]
  have hpost : ‖postVel v w σ - v‖ ^ 2 = ‖u‖ ^ 2 * (1 - c) / 2 := by
    rw [postVel_sub_self_eq_neg, norm_neg, norm_postVelStar_zero_sq_eq u hσ]
  rcases eq_or_ne (K.ang c) 0 with hb0 | hb0
  · rw [hB, hb0, mul_zero, ENNReal.ofReal_zero, zero_mul]
    exact bot_le
  -- forward support: the angle is at most `π / 2`
  have hc0 : 0 ≤ c := by
    by_contra hneg
    refine hb0 ?_
    have hθ : Real.arccos c ∈ Ioc (Real.pi / 2) Real.pi :=
      ⟨not_le.1 (mt Real.arccos_le_pi_div_two.1 hneg), Real.arccos_le_pi c⟩
    have := hfwd _ hθ
    rwa [Real.cos_arccos (by linarith [(abs_le.1 hc1).1]) (abs_le.1 hc1).2] at this
  have hinner : 0 ≤ ⟪u, (σ : Vel d)⟫ := by
    rcases eq_or_ne u 0 with hu | hu
    · rw [hu, inner_zero_left]
    · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
      have : ⟪u, (σ : Vel d)⟫ = c * ‖u‖ := by simp only [c]; field_simp
      rw [this]; positivity
  -- the relative speed is bounded on the support
  have hzw : ‖u‖ ^ 2 ≤ 2 * ‖AffineMap.lineMap v (postVel v w σ) κ - w‖ ^ 2 := by
    rw [lineMap_postVel_sub]
    exact norm_sq_le_two_mul_norm_smulAddNormSmul_sq hσ (by ring) hinner
  have hzw' : ‖AffineMap.lineMap v (postVel v w σ) κ - w‖ ≤ (ρ₀ + 1) * bracket w := by
    refine (norm_sub_le _ _).trans ?_
    nlinarith [one_le_bracket w, norm_le_bracket w]
  have hΛ : 0 ≤ Λ := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (bracket_pos w).le)
  have hρΛ : ‖u‖ ≤ Λ := by
    have h2 : ‖u‖ ^ 2 ≤ (√2 * ((ρ₀ + 1) * bracket w)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      exact hzw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzw' 2)
        zero_le_two)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hΛ two_ne_zero).1 h2
  have hsq : √((1 - c) / 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hind : |(Iic Λ).indicator (fun _ => (1 : ℝ)) (1 * (‖u‖ * √((1 - c) / 2)))| = 1 := by
    rw [indicator_of_mem]
    · simp
    · rw [mem_Iic, one_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hsq).trans hρΛ
  unfold segmentKernel
  rw [hind, mul_one, hB, hpost, ← ENNReal.ofReal_mul (by positivity [K.ang_nonneg c]),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hΛ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb := K.ang_nonneg c
  have h1c : 0 ≤ 1 - c := by linarith [(abs_le.1 hc1).2]
  rcases (norm_nonneg u).eq_or_lt with hu | hu
  · rw [← hu]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_zero, zero_div]
    exact mul_nonneg (Real.rpow_nonneg hΛ _) (mul_nonneg (mul_nonneg hb (by linarith))
      (Real.rpow_nonneg le_rfl _))
  have hsplit : ‖u‖ ^ γ * ‖u‖ ^ 2 = ‖u‖ ^ (γ + 2 * s) * ‖u‖ ^ (2 - 2 * s) := by
    rw [← Real.rpow_add hu, ← Real.rpow_natCast, ← Real.rpow_add hu]
    norm_num
  have hle : ‖u‖ ^ (γ + 2 * s) ≤ Λ ^ (γ + 2 * s) := Real.rpow_le_rpow hu.le hρΛ hγ
  calc ‖u‖ ^ γ * K.ang c * (‖u‖ ^ 2 * (1 - c) / 2)
      = ‖u‖ ^ (γ + 2 * s) * (K.ang c * ((1 - c) / 2) * ‖u‖ ^ (2 - 2 * s)) := by
        rw [← mul_assoc, show ‖u‖ ^ (γ + 2 * s) * (K.ang c * ((1 - c) / 2)) * ‖u‖ ^ (2 - 2 * s) =
          (‖u‖ ^ (γ + 2 * s) * ‖u‖ ^ (2 - 2 * s)) * (K.ang c * ((1 - c) / 2)) by ring,
          ← hsplit]
        ring
    _ ≤ Λ ^ (γ + 2 * s) * (K.ang c * ((1 - c) / 2) * ‖u‖ ^ (2 - 2 * s)) := by
        gcongr

/-- **The first non-isotropic energy of a function with bounded gradient support**: for a
forward-supported kernel with the angular tail bound, `Φ(r) = r^γ`, `γ + 2s ≥ 0`, and `g ∈ C¹`
with `∇g = 0` outside the ball of radius `ρ₀`, `∫ µ⋆ (g′ - g)² dµ_B ≤ D ∫ |∇g|²`. -/
theorem exists_collisionDifferenceEnergy_le_lintegral_fderiv (hd : 2 ≤ d) {K : CollisionKernel d}
    {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hγ : 0 ≤ γ + 2 * s) (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel d → ℝ, ContDiff ℝ 1 g → (∀ v, ρ₀ < ‖v‖ → fderiv ℝ g v = 0) →
      collisionDifferenceEnergy K g ≤ D * ∫⁻ v, ENNReal.ofReal (‖fderiv ℝ g v‖ ^ 2) := by
  haveI : SFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure; set_option synthInstance.maxSize 512 in infer_instance
  set Λ : Vel d → ℝ := fun w => √2 * ((ρ₀ + 1) * bracket w)
  have hΛ (w : Vel d) : 0 < Λ w := mul_pos (by positivity) (mul_pos (by linarith) (bracket_pos w))
  set A : Vel d → ℝ≥0∞ := fun w => ENNReal.ofReal (Λ w ^ (γ + 2 * s)) *
    (C * ENNReal.ofReal (2 ^ (1 - s) * angularMomentConst d s * 1 * (Λ w / 1) ^ (2 - 2 * s)))
  have hA (w : Vel d) (a b : ℝ) (hb : 0 ≤ b) (hba : b < a) (hab : a + b = 1) (w' : Vel d) :
      ∫⁻ σ : sphere (0 : Vel d) 1, (let u := smulAddNormSmulInv a b (σ : Vel d) w'
        segmentKernel K s γ (Λ w) ‖u‖ (⟪u, (σ : Vel d)⟫ / ‖u‖)) ∂sphereMeasure d ≤ A w := by
    simp only [segmentKernel]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hψ (x : ℝ) : |(Iic (Λ w)).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
      by_cases hx : x ∈ Iic (Λ w) <;> simp [indicator, hx]
    have hψ0 (x : ℝ) (hx : Λ w < x) : (Iic (Λ w)).indicator (fun _ => (1 : ℝ)) x = 0 := by
      rw [indicator_of_notMem]; simpa using hx
    exact mul_le_mul_right (h.lintegral_sphere_smulAddNormSmulInv_le hfwd hd hs hb hba hab w'
      hψ hψ0 (hΛ w) one_pos) _
  have hzero (w : Vel d) (ρ t : ℝ) (ht1 : -1 ≤ t) (ht : t < 0) :
      segmentKernel K s γ (Λ w) ρ t = 0 := by
    have hθ : Real.arccos t ∈ Ioc (Real.pi / 2) Real.pi :=
      ⟨not_le.1 (mt Real.arccos_le_pi_div_two.1 (not_le.2 ht)), Real.arccos_le_pi t⟩
    have := hfwd _ hθ
    rw [Real.cos_arccos ht1 (by linarith)] at this
    simp [segmentKernel, this]
  have hfin (w : Vel d) (ρ t : ℝ) : segmentKernel K s γ (Λ w) ρ t ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- the Gaussian moment
  set D : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (stdMaxwellian d w) * (2 ^ d * A w)
  have hD : D ≠ ⊤ := by
    obtain ⟨Cm, hCm, hm⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le (E := Vel d)
      0 (γ + 2) 0 (by simp; omega) (ρ := 1 / 2) (by norm_num)
    set k : ℝ := 2 ^ (1 - s) * angularMomentConst d s * (√2 * (ρ₀ + 1)) ^ (γ + 2) *
      (2 * Real.pi) ^ (-(d : ℝ) / 2)
    have hk0 : 0 ≤ k := by
      have := angularMomentConst_nonneg (d := d) hs
      positivity
    have hpt (w : Vel d) : ENNReal.ofReal (stdMaxwellian d w) * (2 ^ d * A w) =
        (2 ^ d * C * ENNReal.ofReal k) * ENNReal.ofReal (‖w‖ ^ (0 : ℝ) * bracket w ^ (γ + 2) *
          bracket (w + 0) ^ (0 : ℝ) * Real.exp (-(1 / 2 * ‖w + 0‖ ^ 2))) := by
      have hΛs : Λ w ^ (γ + 2 * s) * (Λ w / 1) ^ (2 - 2 * s) =
          (√2 * (ρ₀ + 1)) ^ (γ + 2) * bracket w ^ (γ + 2) := by
        rw [div_one, ← Real.rpow_add (hΛ w), show γ + 2 * s + (2 - 2 * s) = γ + 2 by ring,
          show Λ w = (√2 * (ρ₀ + 1)) * bracket w by simp only [Λ]; ring,
          Real.mul_rpow (by positivity) (bracket_pos w).le]
      have e1 : stdMaxwellian d w = (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          Real.exp (-(1 / 2 * ‖w + 0‖ ^ 2)) := by
        rw [stdMaxwellian_def, add_zero]; congr 2; ring
      simp only [A]
      rw [e1, Real.rpow_zero, Real.rpow_zero, one_mul, mul_one, mul_one]
      rw [show ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2 * ‖w + 0‖ ^ 2))) *
          (2 ^ d * (ENNReal.ofReal (Λ w ^ (γ + 2 * s)) *
            (C * ENNReal.ofReal (2 ^ (1 - s) * angularMomentConst d s *
              (Λ w / 1) ^ (2 - 2 * s))))) =
          2 ^ d * C * (ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
            Real.exp (-(1 / 2 * ‖w + 0‖ ^ 2))) * ENNReal.ofReal (Λ w ^ (γ + 2 * s)) *
            ENNReal.ofReal (2 ^ (1 - s) * angularMomentConst d s * (Λ w / 1) ^ (2 - 2 * s))) by
          ring]
      have hm0 : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2 * ‖w + 0‖ ^ 2)) := by
        positivity
      rw [mul_assoc (2 ^ d * (C : ℝ≥0∞)), ← ENNReal.ofReal_mul hm0,
        ← ENNReal.ofReal_mul (mul_nonneg hm0 (Real.rpow_nonneg (hΛ w).le _)),
        ← ENNReal.ofReal_mul hk0]
      congr 2
      have := angularMomentConst_nonneg (d := d) hs
      calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2 * ‖w + 0‖ ^ 2)) *
            Λ w ^ (γ + 2 * s) * (2 ^ (1 - s) * angularMomentConst d s * (Λ w / 1) ^ (2 - 2 * s))
          = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2 * ‖w + 0‖ ^ 2)) *
              (2 ^ (1 - s) * angularMomentConst d s) *
                (Λ w ^ (γ + 2 * s) * (Λ w / 1) ^ (2 - 2 * s)) := by ring
        _ = _ := by rw [hΛs]; simp only [k]; ring
    simp only [D]
    rw [lintegral_congr hpt, lintegral_const_mul' _ _ (by finiteness)]
    exact ENNReal.mul_ne_top (by finiteness) (ne_top_of_le_ne_top (by finiteness) (hm 0))
  refine ⟨D, hD, fun g hg hsupp => ?_⟩
  set F : Vel d → ℝ≥0∞ := fun z => ENNReal.ofReal (‖fderiv ℝ g z‖ ^ 2)
  have hFc : Continuous F :=
    ENNReal.continuous_ofReal.comp ((hg.continuous_fderiv one_ne_zero).norm.pow 2)
  set G : Z → ℝ → ℝ≥0∞ := fun x t => ENNReal.ofReal (stdMaxwellian d x.1.2) *
    (ENNReal.ofReal (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) *
      F (AffineMap.lineMap x.1.1 (postVel x.1.1 x.1.2 x.2) t))
  have hpost : Continuous fun x : Z => postVel x.1.1 x.1.2 x.2 :=
    Continuous.postVel (by fun_prop) (by fun_prop) (by fun_prop)
  have hGm : Measurable (Function.uncurry G) := by
    have hline : Continuous fun p : Z × ℝ =>
        AffineMap.lineMap p.1.1.1 (postVel p.1.1.1 p.1.1.2 p.1.2) p.2 := by
      simp only [AffineMap.lineMap_apply_module']
      exact ((continuous_snd.smul ((hpost.comp continuous_fst).sub
        (continuous_fst.comp (continuous_fst.comp continuous_fst))))).add
          (continuous_fst.comp (continuous_fst.comp continuous_fst))
    refine (Measurable.ennreal_ofReal ?_).mul (Measurable.mul ?_ (hFc.comp hline).measurable)
    · exact (continuous_maxwellian.comp (continuous_snd.comp
        (continuous_fst.comp continuous_fst))).measurable
    · exact (((hpost.comp continuous_fst).sub (continuous_fst.comp
        (continuous_fst.comp continuous_fst))).norm.pow 2).measurable.ennreal_ofReal
  -- Taylor's formula at every collision
  have h1 : collisionDifferenceEnergy K g ≤
      ∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, G x t) ∂K.collisionMeasure := by
    unfold collisionDifferenceEnergy collisionDifferenceEnergyOn
    rw [Measure.restrict_univ]
    refine lintegral_mono fun x => ?_
    rw [ENNReal.ofReal_mul (stdMaxwellian_pos _).le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ((ofReal_sub_sq_le_lintegral_fderiv hg _ _).trans_eq
      (lintegral_congr fun t => ?_)) _
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_lintegral_swap hGm.aemeasurable] at h1
  refine h1.trans ?_
  -- the change of variables at every `t`
  have h2 (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ∫⁻ x, G x t ∂K.collisionMeasure ≤ D * ∫⁻ z, F z := by
    have hGt : Measurable fun x => G x t := hGm.of_uncurry_right
    rw [lintegral_collisionMeasure_eq_iterated hkm h.measurable_ang hGt]
    have hm3 : Measurable fun p : Vel d × Vel d => ∫⁻ σ, ENNReal.ofReal (K.B (p.1 - p.2) σ) *
        G ((p.1, p.2), σ) t ∂sphereMeasure d :=
      ((measurable_collisionDensity hkm h.measurable_ang).mul hGt).lintegral_prod_right'
    rw [lintegral_lintegral_swap hm3.aemeasurable]
    calc ∫⁻ w, ∫⁻ v, ∫⁻ σ, ENNReal.ofReal (K.B (v - w) σ) * G ((v, w), σ) t ∂sphereMeasure d
        ≤ ∫⁻ w, ENNReal.ofReal (stdMaxwellian d w) * ∫⁻ v, ∫⁻ σ,
            segmentKernel K s γ (Λ w) ‖v - w‖ (⟪v - w, (σ : Vel d)⟫ / ‖v - w‖) *
              F (AffineMap.lineMap v (postVel v w σ) t) ∂sphereMeasure d := by
          refine lintegral_mono fun w => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun v => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun σ => ?_
          simp only [G]
          by_cases hF0 : F (AffineMap.lineMap v (postVel v w σ) t) = 0
          · simp [hF0]
          have hz : ‖AffineMap.lineMap v (postVel v w σ) t‖ ≤ ρ₀ := by
            by_contra hz
            refine hF0 ?_
            change ENNReal.ofReal (‖fderiv ℝ g _‖ ^ 2) = 0
            rw [hsupp _ (not_le.1 hz), norm_zero]
            simp
          calc ENNReal.ofReal (K.B (v - w) σ) * (ENNReal.ofReal (stdMaxwellian d w) *
                (ENNReal.ofReal (‖postVel v w σ - v‖ ^ 2) *
                  F (AffineMap.lineMap v (postVel v w σ) t)))
              = ENNReal.ofReal (stdMaxwellian d w) * ((ENNReal.ofReal (K.B (v - w) σ) *
                  ENNReal.ofReal (‖postVel v w σ - v‖ ^ 2)) *
                    F (AffineMap.lineMap v (postVel v w σ) t)) := by ring
            _ ≤ _ := mul_le_mul_right (mul_le_mul_left
                (ofReal_B_mul_le_segmentKernel hfwd hγ hk hρ₀ v w σ hz) _) _
      _ ≤ ∫⁻ w, ENNReal.ofReal (stdMaxwellian d w) * (2 ^ d * A w * ∫⁻ z, F z) :=
          lintegral_mono fun w => mul_le_mul_right (lintegral_lintegral_mul_comp_lineMap_postVel_le
            (measurable_segmentKernel h.measurable_ang s γ (Λ w)) (hfin w) (hzero w)
            (hA w) w hFc ⟨ht.1.le, ht.2⟩) _
      _ = D * ∫⁻ z, F z := by
          have hΛm : Measurable Λ :=
            (continuous_const.mul (continuous_const.mul continuous_bracket)).measurable
          have hAm : Measurable A := ((hΛm.pow_const _).ennreal_ofReal).mul
            (measurable_const.mul ((measurable_const.mul ((hΛm.div_const 1).pow_const
              _)).ennreal_ofReal))
          have hm : Measurable fun w => ENNReal.ofReal (stdMaxwellian d w) * (2 ^ d * A w) :=
            continuous_maxwellian.measurable.ennreal_ofReal.mul (measurable_const.mul hAm)
          rw [← lintegral_mul_const _ hm]
          refine lintegral_congr fun w => ?_
          ring
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, G x t ∂K.collisionMeasure
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, D * ∫⁻ z, F z := setLIntegral_mono' measurableSet_Ioc h2
    _ = D * ∫⁻ z, F z := by simp

end FirstEnergy

/-! ### The `H¹` bound of the form -/

section FormBound

/-- A real `C¹` function vanishing outside a ball has vanishing derivative outside it. -/
private theorem fderiv_eq_zero_of_norm_gt {g : Vel 3 → ℝ} {ρ₀ : ℝ}
    (hg : ∀ v, ρ₀ < ‖v‖ → g v = 0) {v : Vel 3} (hv : ρ₀ < ‖v‖) : fderiv ℝ g v = 0 := by
  have hev : g =ᶠ[nhds v] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hv] with w hw
    exact hg w hw
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- The `H¹`-type bound for one real part: `D_K(g) ≤ 4 (D₁ ∫ |∇g|² + B (1 + ρ₀)^{γ+2s} ∫ g²)`. -/
private theorem exists_linearizedDirichletForm_le_of_support {K : CollisionKernel 3} {s γ : ℝ}
    {C : ℝ≥0} (h : HasAngularTailBound K s C) (hs : 0 ≤ s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (hk : ∀ r > 0, K.kin r = r ^ γ) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) :
    ∃ D₁ B : ℝ≥0∞, D₁ ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, ContDiff ℝ 1 g →
      (∀ v, ρ₀ < ‖v‖ → g v = 0) →
      linearizedDirichletForm K g ≤ 4 * ((D₁ * ∫⁻ v, ENNReal.ofReal (‖fderiv ℝ g v‖ ^ 2)) +
        B * ∫⁻ v, ENNReal.ofReal (g v ^ 2)) := by
  set J := forwardPowerKernel K γ
  have hJ : HasAngularTailBound J s (5 * C) := hasAngularTailBound_forwardPowerKernel h hs'
  have hJf : IsForwardSupported J := isForwardSupported_forwardPowerKernel K γ
  have hJk : ∀ r ≥ 0, J.kin r = r ^ γ := fun r hr => by
    simp only [J, forwardPowerKernel, abs_of_nonneg hr]
  obtain ⟨D₁, hD₁, h₁⟩ := exists_collisionDifferenceEnergy_le_lintegral_fderiv (d := 3)
    (by norm_num) hJ hJf hs' hγ (measurable_forwardPowerKernel_kin K γ) hJk hρ₀
  obtain ⟨B₂, hB₂, h₂⟩ := hJ.exists_lintegral_maxwellianDifferenceEnergy_le hJf (by norm_num) hs
    hs' (by push_cast; linarith) hJk
  set W : ℝ := (1 + ρ₀) ^ (γ + 2 * s)
  refine ⟨D₁, B₂ * ENNReal.ofReal W, hD₁, by finiteness, fun g hg hsupp => ?_⟩
  have hgm : Measurable g := hg.continuous.measurable
  have hJ2 : ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2) ≤
      ENNReal.ofReal W * ∫⁻ v, ENNReal.ofReal (g v ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hv : ρ₀ < ‖v‖
    · rw [hsupp v hv]; simp
    · refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (bracket_pos v).le
        ((bracket_le_one_add v).trans (by linarith [not_lt.1 hv])) hγ) (sq_nonneg _)
  have hnon : nonIsotropicEnergy J g = collisionDifferenceEnergy J g +
      ∫⁻ x : (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1, ENNReal.ofReal (g x.1.2 ^ 2 *
        (Real.sqrt (stdMaxwellian 3 (postVel x.1.1 x.1.2 x.2)) -
          Real.sqrt (stdMaxwellian 3 x.1.1)) ^ 2) ∂J.collisionMeasure := by
    simp only [nonIsotropicEnergy, collisionDifferenceEnergy, collisionDifferenceEnergyOn,
      Measure.restrict_univ]
  have hfd : ∀ v, ρ₀ < ‖v‖ → fderiv ℝ g v = 0 := fun v hv => fderiv_eq_zero_of_norm_gt hsupp hv
  calc linearizedDirichletForm K g
      ≤ 2 * linearizedDirichletForm J g :=
        (linearizedDirichletForm_le_two_mul_forwardPowerKernel h.measurable_ang hk hgm).1
    _ ≤ 2 * (2 * nonIsotropicEnergy J g) := mul_le_mul_right
        (linearizedDirichletForm_le_two_mul_nonIsotropicEnergy J
          (measurable_forwardPowerKernel_kin K γ) hJ.measurable_ang hgm) _
    _ ≤ 2 * (2 * ((D₁ * ∫⁻ v, ENNReal.ofReal (‖fderiv ℝ g v‖ ^ 2)) +
          B₂ * (ENNReal.ofReal W * ∫⁻ v, ENNReal.ofReal (g v ^ 2)))) := by
        rw [hnon]
        exact mul_le_mul_right (mul_le_mul_right (add_le_add (h₁ g hg hfd)
          ((h₂ g hgm).trans (mul_le_mul_right hJ2 _))) _) _
    _ = _ := by ring

/-- **The `H¹` bound of the form of `L(µ)` on functions of bounded support**: under the angular
tail bound, `Φ(r) = r^γ` (`r > 0`) and `γ + 2s ≥ 0`, for every radius `ρ₀` there is `D` with
`‖T ψ‖² = ¼ ∫ |Δψ|² dµ_B ≤ D (‖ψ‖² + ‖∇ψ‖²)` for `ψ ∈ C¹` vanishing outside the ball of
radius `ρ₀`. -/
theorem exists_complexDirichletForm_le_of_support {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs : 0 ≤ s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (hk : ∀ r > 0, K.kin r = r ^ γ) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ψ : Vel 3 → ℂ, ContDiff ℝ 1 ψ → (∀ v, ρ₀ < ‖v‖ → ψ v = 0) →
      complexDirichletForm K ψ ≤
        D * ((∫⁻ v, ‖ψ v‖ₑ ^ 2) + ∫⁻ v, ENNReal.ofReal (‖fderiv ℝ ψ v‖ ^ 2)) := by
  obtain ⟨D₁, B, hD₁, hB, hbd⟩ := exists_linearizedDirichletForm_le_of_support h hs hs' hγ hk hρ₀
  refine ⟨8 * (D₁ + B), by finiteness, fun ψ hψ hsupp => ?_⟩
  have hre : ContDiff ℝ 1 fun v => (ψ v).re := Complex.reCLM.contDiff.comp hψ
  have him : ContDiff ℝ 1 fun v => (ψ v).im := Complex.imCLM.contDiff.comp hψ
  have hdre (v : Vel 3) : ‖fderiv ℝ (fun v => (ψ v).re) v‖ ≤ ‖fderiv ℝ ψ v‖ := by
    have hd := (hψ.differentiable one_ne_zero v).hasFDerivAt
    have he : (fun v => (ψ v).re) = Complex.reCLM ∘ ψ := by ext; simp
    rw [he, (Complex.reCLM.hasFDerivAt.comp v hd).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.reCLM_norm, one_mul]
  have hdim (v : Vel 3) : ‖fderiv ℝ (fun v => (ψ v).im) v‖ ≤ ‖fderiv ℝ ψ v‖ := by
    have hd := (hψ.differentiable one_ne_zero v).hasFDerivAt
    have he : (fun v => (ψ v).im) = Complex.imCLM ∘ ψ := by ext; simp
    rw [he, (Complex.imCLM.hasFDerivAt.comp v hd).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.imCLM_norm, one_mul]
  have hD (f : Vel 3 → ℝ) (hf : ∀ v, ‖fderiv ℝ f v‖ ≤ ‖fderiv ℝ ψ v‖) :
      ∫⁻ v, ENNReal.ofReal (‖fderiv ℝ f v‖ ^ 2) ≤
        ∫⁻ v, ENNReal.ofReal (‖fderiv ℝ ψ v‖ ^ 2) :=
    lintegral_mono fun v => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hf v) 2)
  have hL2 : (∫⁻ v, ENNReal.ofReal ((ψ v).re ^ 2)) + ∫⁻ v, ENNReal.ofReal ((ψ v).im ^ 2) =
      ∫⁻ v, ‖ψ v‖ₑ ^ 2 := by
    have hm : Measurable fun v => ENNReal.ofReal ((ψ v).re ^ 2) :=
      ((Complex.continuous_re.comp hψ.continuous).pow 2).measurable.ennreal_ofReal
    rw [← lintegral_add_left hm]
    refine lintegral_congr fun v => ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    ring_nf
  have h1 := hbd _ hre (fun v hv => by simp [hsupp v hv])
  have h2 := hbd _ him (fun v hv => by simp [hsupp v hv])
  rw [complexDirichletForm_eq K hψ.continuous.measurable]
  set I := ∫⁻ v, ENNReal.ofReal (‖fderiv ℝ ψ v‖ ^ 2)
  calc linearizedDirichletForm K (fun v => (ψ v).re) + linearizedDirichletForm K (fun v => (ψ v).im)
      ≤ 4 * (D₁ * I + B * ∫⁻ v, ENNReal.ofReal ((ψ v).re ^ 2)) +
          4 * (D₁ * I + B * ∫⁻ v, ENNReal.ofReal ((ψ v).im ^ 2)) := by
        gcongr
        · exact h1.trans (by gcongr; exact hD _ hdre)
        · exact h2.trans (by gcongr; exact hD _ hdim)
    _ = 8 * (D₁ * I) + 4 * B * ∫⁻ v, ‖ψ v‖ₑ ^ 2 := by rw [← hL2]; ring
    _ ≤ 8 * (D₁ + B) * ((∫⁻ v, ‖ψ v‖ₑ ^ 2) + I) := by
        have : 8 * (D₁ + B) * ((∫⁻ v, ‖ψ v‖ₑ ^ 2) + I) = 8 * (D₁ * I) +
            8 * B * (∫⁻ v, ‖ψ v‖ₑ ^ 2) + (8 * D₁ * (∫⁻ v, ‖ψ v‖ₑ ^ 2) + 8 * B * I) := by ring
        rw [this]
        refine le_add_right (add_le_add le_rfl (mul_le_mul_left (mul_le_mul_left ?_ _) _))
        norm_num

end FormBound

end KineticTheory.Boltzmann.AMSY
