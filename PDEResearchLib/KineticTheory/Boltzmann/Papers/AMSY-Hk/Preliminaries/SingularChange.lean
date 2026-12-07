import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.Geometry
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.AxialWeights

/-! # The velocity changes of variables in AMSY Proposition 2.3 -/

open MeasureTheory Set PDEResLib Metric
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- If `‖σ‖ = 1`, then `(fun u => postVel u 0 σ) '' {u : Vel d | 0 < ‖u‖ + ⟪u, σ⟫}` equals `{z :
Vel d | 0 < ⟪z, σ⟫}`. -/
private theorem image_postVel_zero_nondegenerate {σ : Vel d} (hσ : ‖σ‖ = 1) :
    (fun u => postVel u 0 σ) '' {u : Vel d | 0 < ‖u‖ + ⟪u, σ⟫} =
      {z : Vel d | 0 < ⟪z, σ⟫} := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    change 0 < ‖u‖ + ⟪u, σ⟫ at hu
    change 0 < ⟪postVel u 0 σ, σ⟫
    rw [inner_postVel_zero_left _ hσ]
    linarith
  · intro hz
    change 0 < ⟪z, σ⟫ at hz
    let r := ‖z‖ ^ 2 / ⟪z, σ⟫
    let u := (2 : ℝ) • z - r • σ
    have hr : r * ⟪z, σ⟫ = ‖z‖ ^ 2 := div_mul_cancel₀ _ hz.ne'
    have hr₀ : 0 ≤ r := div_nonneg (sq_nonneg _) hz.le
    have hσσ : ⟪σ, σ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hσ, one_pow]
    have hnorm : ‖u‖ = r := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hr₀, show u = (2 : ℝ) • z - r • σ from rfl,
        norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hσ, Real.norm_eq_abs, Real.norm_eq_abs, abs_two, abs_of_nonneg hr₀]
      linear_combination (-4 : ℝ) * hr
    refine ⟨u, ?_, ?_⟩
    · change 0 < ‖u‖ + ⟪u, σ⟫
      rw [hnorm, show u = (2 : ℝ) • z - r • σ from rfl, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, hσσ, mul_one]
      linarith
    · change postVel u 0 σ = z
      rw [postVel_zero, hnorm]
      unfold u
      module

/-- The half-angle Jacobian on the full nondegenerate domain. This includes
incoming directions on the backward hemisphere, as needed when the roles
of the incoming velocities are exchanged in the singular substitution. -/
private theorem setLIntegral_comp_postVel_zero_nondegenerate {σ : Vel d} (hσ : ‖σ‖ = 1)
    (F : Vel d → ℝ≥0∞) :
    ∫⁻ u in {u : Vel d | 0 < ‖u‖ + ⟪u, σ⟫}, F (postVel u 0 σ) =
      ∫⁻ z in {z : Vel d | 0 < ⟪z, σ⟫},
        ENNReal.ofReal (2 ^ (d - 1) / (⟪z, σ⟫ / ‖z‖) ^ 2) * F z := by
  have hd : d ≠ 0 := by
    rintro rfl
    have h0 : σ = 0 := Subsingleton.elim _ _
    simp [h0] at hσ
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  let U : Set (Vel (n + 1)) := {u | 0 < ‖u‖ + ⟪u, σ⟫}
  have hU : MeasurableSet U := measurableSet_lt measurable_const
    (continuous_norm.add (continuous_id.inner continuous_const)).measurable
  have hu₀ (u : Vel (n + 1)) (hu : u ∈ U) : u ≠ 0 := by
    rintro rfl
    simp [U] at hu
  have hU' (u : Vel (n + 1)) (hu : u ∈ U) : 0 < ‖u‖ + ⟪u, σ⟫ := hu
  change (∫⁻ u in U, _) = _
  rw [← image_postVel_zero_nondegenerate hσ, lintegral_image_eq_lintegral_abs_det_fderiv_mul
    volume hU
    (fun u hu => (hasFDerivAt_postVel_zero σ (hu₀ u hu)).differentiableAt.hasFDerivAt
      |>.hasFDerivWithinAt)
    ((injOn_postVel_zero hσ).mono (fun u hu => (hU' u hu).ne'))]
  refine setLIntegral_congr_fun hU fun u hu => ?_
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr (hu₀ u hu)
  have harg : 0 < 1 + ⟪u, σ⟫ / ‖u‖ := by
    rw [show 1 + ⟪u, σ⟫ / ‖u‖ = (‖u‖ + ⟪u, σ⟫) / ‖u‖ by
      field_simp [hnorm.ne']]
    exact div_pos (hU' u hu) hnorm
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), det_fderiv_postVel_zero σ (hu₀ u hu),
    inner_div_norm_postVel_zero_sq hσ (hu₀ u hu), abs_of_pos (by positivity)]
  convert (one_mul _).symm
  rw [ENNReal.ofReal_eq_one, Nat.add_sub_cancel, pow_succ]
  field_simp
  calc
    _ = (1 / 2 : ℝ) ^ n * 2 ^ n := by field_simp [(hU' u hu).ne']
    _ = _ := by rw [← mul_pow]; norm_num

/-- If `‖σ‖ = 1`, then `∫⁻ u in {u : Vel d | 0 < ‖u‖ + ⟪u, σ⟫}, B ‖u‖ (⟪u, σ⟫ / ‖u‖) * F (postVel
u 0 σ)` is the integral `∫⁻ z in {z : Vel d | 0 < ⟪z, σ⟫}, ENNReal.ofReal (2 ^ (d - 1) / (⟪z, σ⟫ /
‖z‖) ^ 2) * (B (‖z‖ / (⟪z, σ⟫ / ‖z‖)) (2 * (⟪z, σ⟫ / ‖z‖) ^ 2 - 1) * F z)`. -/
private theorem setLIntegral_kernel_mul_comp_postVel_zero_nondegenerate {σ : Vel d}
    (hσ : ‖σ‖ = 1) (B : ℝ → ℝ → ℝ≥0∞) (F : Vel d → ℝ≥0∞) :
    ∫⁻ u in {u : Vel d | 0 < ‖u‖ + ⟪u, σ⟫},
        B ‖u‖ (⟪u, σ⟫ / ‖u‖) * F (postVel u 0 σ) =
      ∫⁻ z in {z : Vel d | 0 < ⟪z, σ⟫},
        ENNReal.ofReal (2 ^ (d - 1) / (⟪z, σ⟫ / ‖z‖) ^ 2) *
          (B (‖z‖ / (⟪z, σ⟫ / ‖z‖)) (2 * (⟪z, σ⟫ / ‖z‖) ^ 2 - 1) * F z) := by
  let U : Set (Vel d) := {u | 0 < ‖u‖ + ⟪u, σ⟫}
  have hU : MeasurableSet U := measurableSet_lt measurable_const
    (continuous_norm.add (continuous_id.inner continuous_const)).measurable
  refine Eq.trans ?_ (setLIntegral_comp_postVel_zero_nondegenerate hσ
    (fun z => B (‖z‖ / (⟪z, σ⟫ / ‖z‖)) (2 * (⟪z, σ⟫ / ‖z‖) ^ 2 - 1) * F z))
  refine setLIntegral_congr_fun hU fun u hu => ?_
  change 0 < ‖u‖ + ⟪u, σ⟫ at hu
  have hu₀ : u ≠ 0 := by rintro rfl; simp at hu
  rw [norm_postVel_zero_div_inner_div_norm hσ hu.ne',
    two_mul_inner_div_norm_postVel_zero_sq_sub_one hσ hu₀]

/-- At fixed incoming velocity and scattering direction, replace the partner
velocity by the first outgoing velocity. The cutoff eliminates the degenerate
ray. The new angular argument is expressed in the outgoing coordinates. -/
theorem lintegral_kernel_mul_comp_postVel_partner [NeZero d] {σ : Vel d}
    (hσ : ‖σ‖ = 1) (v : Vel d) (B : ℝ → ℝ → ℝ≥0∞) (hB₀ : ∀ r, B r 1 = 0)
    (F : Vel d → ℝ≥0∞) :
    (∫⁻ w : Vel d, B ‖v - w‖ (⟪v - w, σ⟫ / ‖v - w‖) * F (postVel v w σ)) =
      ∫⁻ w in {w : Vel d | 0 < ⟪v - w, -σ⟫},
        let c := ⟪v - w, -σ⟫ / ‖v - w‖
        ENNReal.ofReal (2 ^ (d - 1) / c ^ 2) * (B (‖v - w‖ / c) (1 - 2 * c ^ 2) * F w) := by
  let U : Set (Vel d) := {u | 0 < ‖u‖ + ⟪u, -σ⟫}
  have hU : MeasurableSet U := measurableSet_lt measurable_const
    (continuous_norm.add (continuous_id.inner continuous_const)).measurable
  let A (r t : ℝ) := B r (-t)
  let H (u : Vel d) := A ‖u‖ (⟪u, -σ⟫ / ‖u‖) * F (v - postVel u 0 (-σ))
  have hσ' : ‖-σ‖ = 1 := by rwa [norm_neg]
  have hp (w : Vel d) : v - postVel (v - w) 0 (-σ) = postVel v w σ := by
    rw [postVel_zero, postVel]
    module
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Vel d)) v
  have hL : (∫⁻ w : Vel d, B ‖v - w‖ (⟪v - w, σ⟫ / ‖v - w‖) * F (postVel v w σ)) =
      ∫⁻ u : Vel d, H u := by
    rw [← hmp.lintegral_comp_emb (measurableEmbedding_subLeft v) H]
    refine lintegral_congr fun w => ?_
    simp only [H, A, hp, inner_neg_right, neg_div, neg_neg]
  rw [hL]
  have hrestrict : (∫⁻ u, H u) = ∫⁻ u in U, H u := by
    rw [← lintegral_indicator hU]
    apply lintegral_congr_ae
    filter_upwards [Measure.ae_ne volume (0 : Vel d)] with u hu
    by_cases hm : u ∈ U
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm]
      have hu₀ : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hi := real_inner_le_norm (-u) (-σ)
      simp only [inner_neg_left, norm_neg, hσ', mul_one] at hi
      have he : ‖u‖ + ⟪u, -σ⟫ = 0 :=
        le_antisymm (not_lt.mp hm) (by linarith)
      have hratio : -(⟪u, -σ⟫ / ‖u‖) = 1 := by
        rw [← neg_div, div_eq_iff hu₀.ne', one_mul]
        linarith
      simp only [H, A, hratio, hB₀, zero_mul]
  rw [hrestrict]
  change (∫⁻ u in {u : Vel d | 0 < ‖u‖ + ⟪u, -σ⟫},
    A ‖u‖ (⟪u, -σ⟫ / ‖u‖) * F (v - postVel u 0 (-σ))) = _
  rw [setLIntegral_kernel_mul_comp_postVel_zero_nondegenerate hσ' A (fun z => F (v - z))]
  let G (z : Vel d) :=
    let c := ⟪z, -σ⟫ / ‖z‖
    ENNReal.ofReal (2 ^ (d - 1) / c ^ 2) * (A (‖z‖ / c) (2 * c ^ 2 - 1) * F (v - z))
  change (∫⁻ z in {z : Vel d | 0 < ⟪z, -σ⟫}, G z) = _
  rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subLeft v)]
  apply lintegral_congr
  intro w
  simp only [G, A, sub_sub_cancel]
  rw [show -(2 * (⟪v - w, -σ⟫ / ‖v - w‖) ^ 2 - 1) =
    1 - 2 * (⟪v - w, -σ⟫ / ‖v - w‖) ^ 2 by ring]

/-- The transformed angular density as a nonnegative extended real function. -/
private def transformedAngular (b : ℝ → ℝ≥0∞) (γ r c : ℝ) : ℝ≥0∞ :=
  if 0 < c then
    ENNReal.ofReal (4 / c ^ 2) * (ENNReal.ofReal ((r / c) ^ γ) * b (1 - 2 * c ^ 2))
  else 0

/-- If `b` is measurable, then `(fun p : ℝ × ℝ => transformedAngular b γ p.1 p.2)` is measurable.
-/
private theorem measurable_transformedAngular {b : ℝ → ℝ≥0∞} (hb : Measurable b) (γ : ℝ) :
    Measurable (fun p : ℝ × ℝ => transformedAngular b γ p.1 p.2) := by
  unfold transformedAngular
  apply Measurable.ite (measurableSet_lt measurable_const measurable_snd)
  · apply Measurable.mul (by fun_prop)
    exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 / p.2) ^ γ)).mul
      (hb.comp (by fun_prop))
  · exact measurable_const

/-- If `0 < r`, then `(∫⁻ c in Ioo (-1 : ℝ) 1, transformedAngular b γ r c)` equals `ENNReal.ofReal
(r ^ γ) * ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((Real.sqrt ((1 - t) / 2)) ^ (-γ - 3)) * b t`. -/
private theorem lintegral_transformedAngular {b : ℝ → ℝ≥0∞} {γ r : ℝ} (hr : 0 < r) :
    (∫⁻ c in Ioo (-1 : ℝ) 1, transformedAngular b γ r c) =
      ENNReal.ofReal (r ^ γ) *
        ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((Real.sqrt ((1 - t) / 2)) ^ (-γ - 3)) * b t := by
  let J (c : ℝ) := 1 - 2 * c ^ 2
  let D (t : ℝ) := ENNReal.ofReal ((Real.sqrt ((1 - t) / 2)) ^ (-γ - 3)) * b t
  let G (c : ℝ) :=
    ENNReal.ofReal (4 / c ^ 2) * (ENNReal.ofReal ((r / c) ^ γ) * b (1 - 2 * c ^ 2))
  have hinter : Ioi (0 : ℝ) ∩ Ioo (-1 : ℝ) 1 = Ioo 0 1 := by
    ext c
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩
  have hrewrite : (∫⁻ c in Ioo (-1 : ℝ) 1, transformedAngular b γ r c) = ∫⁻ c in Ioo 0 1, G c := by
    change (∫⁻ c in Ioo (-1 : ℝ) 1, (Ioi (0 : ℝ)).indicator G c) = _
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hinter]
  have hJimage : J '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hsq : c ^ 2 < 1 := by nlinarith [hc.1, hc.2, mul_pos hc.1 (sub_pos.mpr hc.2)]
      change -1 < 1 - 2 * c ^ 2 ∧ 1 - 2 * c ^ 2 < 1
      exact ⟨by linarith, by nlinarith [hc.1]⟩
    · intro ht
      have ht₀ : 0 < (1 - t) / 2 := by linarith [ht.2]
      have hsq := Real.sq_sqrt ht₀.le
      refine ⟨Real.sqrt ((1 - t) / 2), ⟨Real.sqrt_pos.mpr ht₀, ?_⟩, ?_⟩
      · by_contra! hh
        nlinarith [ht.1, (sq_nonneg (Real.sqrt ((1 - t) / 2) - 1))]
      · unfold J
        linarith
  have hJinj : InjOn J (Ioo (0 : ℝ) 1) := by
    intro c hc c' hc' he
    exact (sq_eq_sq₀ hc.1.le hc'.1.le).mp (by dsimp [J] at he; linarith)
  have hJderiv (c : ℝ) : HasDerivAt J (-4 * c) c := by
    have h := (((hasDerivAt_id c).pow 2).const_mul 2).const_sub 1
    change HasDerivAt J (-(2 * ((2 : ℝ) * c ^ ((2 : ℕ) - 1) * 1))) c at h
    have he : -(2 * ((2 : ℝ) * c ^ ((2 : ℕ) - 1) * 1)) = -4 * c := by
      norm_num
      ring
    rw [he] at h
    exact h
  have hJac := lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Ioo (0 : ℝ) 1) (f := J) (f' := fun c => -4 * c) measurableSet_Ioo
    (fun c _ => (hJderiv c).hasDerivWithinAt) hJinj D
  rw [hJimage] at hJac
  rw [hrewrite, hJac, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun c hc => ?_
  have hc₀ : 0 < c := hc.1
  have hsqrt : Real.sqrt ((1 - J c) / 2) = c := by
    rw [show (1 - J c) / 2 = c ^ 2 by unfold J; ring, Real.sqrt_sq hc₀.le]
  have hpow : (4 * c) * c ^ (-γ - 3) = (4 / c ^ 2) * c ^ (-γ) := by
    have he : c * c ^ (-γ - 3) = c ^ (-γ) / c ^ 2 := by
      apply (eq_div_iff (sq_pos_of_pos hc₀).ne').mpr
      calc
        _ = c ^ (3 : ℝ) * c ^ (-γ - 3) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        _ = _ := by rw [← Real.rpow_add hc₀]; congr 1; ring
    rw [mul_assoc, he]
    field_simp
  unfold G D
  rw [hsqrt, abs_of_nonpos (by linarith : -4 * c ≤ 0), show -(-4 * c) = 4 * c by ring,
    Real.div_rpow hr.le hc₀.le, div_eq_mul_inv (r ^ γ) (c ^ γ), ← Real.rpow_neg hc₀.le,
    ← mul_assoc (ENNReal.ofReal (4 * c)),
    ← ENNReal.ofReal_mul (show 0 ≤ 4 * c by positivity), hpow]
  simp only [J, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 4 / c ^ 2)]
  ac_rfl

/-- AMSY Proposition 2.3(b) for nonnegative integrands in dimension three.
The singular substitution costs precisely three angular powers plus the
kinetic power. The hypothesis at the grazing endpoint holds for every
positive angular cutoff. -/
theorem lintegral_lintegral_power_mul_comp_postVel_partner
    (v : Vel 3) {b : ℝ → ℝ≥0∞} (hb : Measurable b) (hb₀ : b 1 = 0) (γ : ℝ)
    {F : Vel 3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w : Vel 3, ∫⁻ σ : sphere (0 : Vel 3) 1,
      ENNReal.ofReal (‖v - w‖ ^ γ) * b (⟪v - w, (σ : Vel 3)⟫ / ‖v - w‖) *
        F (postVel v w σ) ∂sphereMeasure 3) =
      (ENNReal.ofReal (2 * Real.pi) *
        (∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((Real.sqrt ((1 - t) / 2)) ^ (-γ - 3)) * b t)) *
      ∫⁻ w : Vel 3, ENNReal.ofReal (‖v - w‖ ^ γ) * F w := by
  let V := Vel 3
  let S := sphere (0 : V) 1
  let B (r t : ℝ) := ENNReal.ofReal (r ^ γ) * b t
  let c (w : V) (σ : S) := ⟪v - w, -(σ : V)⟫ / ‖v - w‖
  let G (w : V) (σ : S) := transformedAngular b γ ‖v - w‖ (c w σ)
  have hm : Measurable (Function.uncurry fun (w : V) (σ : S) =>
      B ‖v - w‖ (⟪v - w, (σ : V)⟫ / ‖v - w‖) * F (postVel v w σ)) := by
    apply Measurable.mul
    · refine Measurable.mul (by fun_prop) (hb.comp ?_)
      fun_prop
    · exact hF.comp (by fun_prop)
  have hparam : Measurable (fun p : V × S => (‖v - p.1‖, c p.1 p.2)) := by
    unfold c
    fun_prop
  have hmG : Measurable (Function.uncurry G) :=
    (measurable_transformedAngular hb γ).comp hparam
  have hmGF : Measurable (Function.uncurry fun w σ => G w σ * F w) :=
    hmG.mul (hF.comp measurable_fst)
  have hJac (σ : S) :
      (∫⁻ w : V, B ‖v - w‖ (⟪v - w, (σ : V)⟫ / ‖v - w‖) * F (postVel v w σ)) =
        ∫⁻ w : V, G w σ * F w := by
    rw [lintegral_kernel_mul_comp_postVel_partner (norm_eq_of_mem_sphere σ)
      v B (by simp [B, hb₀]) F]
    have hJ : MeasurableSet {w : V | 0 < ⟪v - w, -(σ : V)⟫} := measurableSet_lt
      measurable_const (by fun_prop)
    rw [← lintegral_indicator hJ]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume v] with w hw
    have hr : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw))
    have hpos : 0 < c w σ ↔ w ∈ {w : V | 0 < ⟪v - w, -(σ : V)⟫} :=
      div_pos_iff_of_pos_right hr
    by_cases h : 0 < c w σ
    · rw [indicator_of_mem (hpos.mp h)]
      norm_num only [G, transformedAngular, if_pos h, B, c, mul_assoc, Nat.reduceSub,
        show (2 : ℝ) ^ 2 = 4 by norm_num]
    · rw [indicator_of_notMem (mt hpos.mpr h)]
      simp only [G, transformedAngular, if_neg h, zero_mul]
  change (∫⁻ w : V, ∫⁻ σ : S,
    B ‖v - w‖ (⟪v - w, (σ : V)⟫ / ‖v - w‖) * F (postVel v w σ) ∂sphereMeasure 3) = _
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [hJac]
  rw [← lintegral_lintegral_swap hmGF.aemeasurable]
  let C := ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((Real.sqrt ((1 - t) / 2)) ^ (-γ - 3)) * b t
  have hC (w : V) (hw : w ≠ v) :
      (∫⁻ σ : S, G w σ * F w ∂sphereMeasure 3) =
        (ENNReal.ofReal (2 * Real.pi) * C) * (ENNReal.ofReal (‖v - w‖ ^ γ) * F w) := by
    have hr : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw))
    let e := ‖v - w‖⁻¹ • (w - v)
    have he : ‖e‖ = 1 := by
      unfold e
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), norm_sub_rev w v,
        inv_mul_cancel₀ hr.ne']
    have haxis (σ : S) : c w σ = ⟪e, (σ : V)⟫ := by
      simp only [e, c, inner_neg_right, real_inner_smul_left,
        show w - v = -(v - w) by abel, inner_neg_left, div_eq_inv_mul, mul_neg]
    have hmJ : Measurable (transformedAngular b γ ‖v - w‖) :=
      (measurable_transformedAngular hb γ).comp (measurable_const.prodMk measurable_id)
    have hGw : Measurable (G w) := by
      exact hmJ.comp (show Measurable (c w) from by unfold c; fun_prop)
    rw [lintegral_mul_const _ hGw]
    simp_rw [G, haxis]
    rw [sphereMeasure, lintegral_toSphere_comp_inner_eq_lintegral_Ioo (by simp [V, Vel]) he hmJ,
      lintegral_transformedAngular hr]
    unfold C
    ac_rfl
  refine (lintegral_congr_ae ?_).trans (lintegral_const_mul _ (by fun_prop))
  filter_upwards [Measure.ae_ne volume v] with w hw
  exact hC w hw

/-- AMSY Proposition 2.3(a) for nonnegative integrands in dimension three.
Exchanging the incoming labels reflects the angular cosine and converts the
singular change of variables into the regular one. Forward angular support
in particular gives the vanishing condition at the backward endpoint. -/
theorem lintegral_lintegral_power_mul_comp_postVel_incoming
    (w : Vel 3) {b : ℝ → ℝ≥0∞} (hb : Measurable b) (hb₀ : b (-1) = 0) (γ : ℝ)
    {F : Vel 3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v : Vel 3, ∫⁻ σ : sphere (0 : Vel 3) 1,
      ENNReal.ofReal (‖v - w‖ ^ γ) * b (⟪v - w, (σ : Vel 3)⟫ / ‖v - w‖) *
        F (postVel v w σ) ∂sphereMeasure 3) =
      (ENNReal.ofReal (2 * Real.pi) *
        (∫⁻ t in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal ((Real.sqrt ((1 + t) / 2)) ^ (-γ - 3)) * b t)) *
      ∫⁻ v : Vel 3, ENNReal.ofReal (‖v - w‖ ^ γ) * F v := by
  classical
  let b' (t : ℝ) := b (-t)
  have hb' : Measurable b' := hb.comp measurable_neg
  have hb'₁ : b' 1 = 0 := hb₀
  have hflip (v : Vel 3) (σ : sphere (0 : Vel 3) 1) :
      ENNReal.ofReal (‖v - w‖ ^ γ) * b (⟪v - w, (σ : Vel 3)⟫ / ‖v - w‖) *
        F (postVel v w σ) =
      ENNReal.ofReal (‖w - v‖ ^ γ) * b' (⟪w - v, (σ : Vel 3)⟫ / ‖w - v‖) *
        F (postVel w v σ) := by
    have hv : postVel v w σ = postVel w v σ := by
      simp only [postVel, norm_sub_rev v w, add_comm v w]
    rw [hv]
    have ht : ⟪v - w, (σ : Vel 3)⟫ / ‖v - w‖ =
        -(⟪w - v, (σ : Vel 3)⟫ / ‖w - v‖) := by
      rw [← neg_sub w v, norm_neg, inner_neg_left, neg_div]
    rw [ht, norm_sub_rev v w]
  simp_rw [hflip]
  rw [lintegral_lintegral_power_mul_comp_postVel_partner w hb' hb'₁ γ hF]
  simp_rw [norm_sub_rev w]
  congr 2
  let G (t : ℝ) := ENNReal.ofReal ((Real.sqrt ((1 + t) / 2)) ^ (-γ - 3)) * b t
  have hG : Measurable G := by
    unfold G
    exact (by fun_prop : Measurable fun t : ℝ =>
      ENNReal.ofReal ((Real.sqrt ((1 + t) / 2)) ^ (-γ - 3))).mul hb
  have hneg : ((fun t : ℝ => -t) ⁻¹' Ioo (-1 : ℝ) 1) = Ioo (-1 : ℝ) 1 := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  have hsym := (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
    (hG.indicator (s := Ioo (-1 : ℝ) 1) measurableSet_Ioo)
  rw [lintegral_indicator measurableSet_Ioo] at hsym
  rw [← lintegral_indicator measurableSet_Ioo]
  refine (lintegral_congr fun t => ?_).trans hsym
  have hmem : -t ∈ Ioo (-1 : ℝ) 1 ↔ t ∈ Ioo (-1 : ℝ) 1 := by
    change t ∈ ((fun t : ℝ => -t) ⁻¹' Ioo (-1 : ℝ) 1) ↔ _
    rw [hneg]
  by_cases ht : -t ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem (hmem.mp ht), indicator_of_mem ht]
    rfl
  · rw [indicator_of_notMem (mt hmem.mpr ht), indicator_of_notMem ht]

end KineticTheory.Boltzmann.AMSY
