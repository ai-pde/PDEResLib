import PDEResLib.Toolkit.MeasureTheory.Integrals.SphereIntegrals

/-!
# Slicing a sphere along a one-dimensional factor

Polar coordinates on the perpendicular factor retain its angular variable.
This gives the full surface integral with latitude and azimuth.
-/

open MeasureTheory Measure Metric Set Function Real
open scoped ENNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The unit sphere centered at the origin of `X`. -/
local notation "S(" X ")" => sphere (0 : X) 1
/-- Local notation for `WithLp 2 (ℝ × X)`. -/
local notation "L(" X ")" => WithLp 2 (ℝ × X)

/-- The nonnegative integral on the Euclidean product splits into radial, polar-angle, and
spherical integrals. -/
private theorem lintegral_withLp_prod_eq_polar [Nontrivial E]
    {F : L(E) → ℝ≥0∞} (hF : Measurable F) :
    let m := Module.finrank ℝ E
    ∫⁻ x : L(E), F x =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo 0 π,
        ENNReal.ofReal (r ^ m) * ENNReal.ofReal (sin θ ^ (m - 1)) *
          ∫⁻ ω : S(E), F (WithLp.toLp 2 (r * cos θ, (r * sin θ) • (ω : E)))
            ∂(volume : Measure E).toSphere := by
  let m := Module.finrank ℝ E
  have hm : 1 ≤ m := Module.finrank_pos
  let H (p : ℝ × ℝ) := ENNReal.ofReal (p.2 ^ (m - 1)) *
    ∫⁻ ω : S(E), F (WithLp.toLp 2 (p.1, p.2 • (ω : E))) ∂(volume : Measure E).toSphere
  have hmF : Measurable fun q : (ℝ × ℝ) × S(E) =>
      F (WithLp.toLp 2 (q.1.1, q.1.2 • (q.2 : E))) :=
    hF.comp (by fun_prop)
  have hH : Measurable H :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ (m - 1))).mul
      hmF.lintegral_prod_right'
  have hv : (volume : Measure ℝ).prod (volume.restrict (Ioi 0)) =
      (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioi 0) := by
    rw [volume_eq_prod, ← prod_restrict, restrict_univ]
  have hsplit (t : ℝ) :
      (∫⁻ x : E, F (WithLp.toLp 2 (t, x))) = ∫⁻ s in Ioi (0 : ℝ), H (t, s) := by
    exact lintegral_eq_lintegral_Ioi_lintegral_toSphere volume
      (f := fun x : E => F (WithLp.toLp 2 (t, x))) (hF.comp (by fun_prop))
  have hT : MeasurePreserving (@WithLp.toLp 2 (ℝ × E)) volume volume :=
    WithLp.volume_preserving_toLp ℝ E
  rw [← hT.lintegral_comp hF]
  change (∫⁻ p : ℝ × E, F (WithLp.toLp 2 p)) = _
  have hF' : Measurable (fun p : ℝ × E => F (WithLp.toLp 2 p)) := hF.comp hT.measurable
  rw [volume_eq_prod, lintegral_prod _ hF'.aemeasurable,
    lintegral_congr hsplit, ← lintegral_prod _ hH.aemeasurable, hv,
    ← lintegral_indicator (MeasurableSet.univ.prod measurableSet_Ioi),
    ← lintegral_comp_polarCoord_symm]
  let G (q : ℝ × ℝ) := ENNReal.ofReal (q.1 ^ m) * ENNReal.ofReal (sin q.2 ^ (m - 1)) *
    ∫⁻ ω : S(E), F (WithLp.toLp 2 (q.1 * cos q.2, (q.1 * sin q.2) • (ω : E)))
      ∂(volume : Measure E).toSphere
  have hG : Measurable G := by
    apply Measurable.mul (by fun_prop)
    exact (hmF.comp ((by fun_prop : Measurable fun q : ℝ × ℝ =>
      (q.1 * cos q.2, q.1 * sin q.2)).prodMap measurable_id)).lintegral_prod_right'
  have ht : ∀ q ∈ polarCoord.target, ENNReal.ofReal q.1 *
      (univ ×ˢ Ioi 0).indicator H (polarCoord.symm q) =
        (univ ×ˢ Ioo 0 π).indicator G q := by
    rintro q ⟨hr, hθ⟩
    have hr : 0 < q.1 := hr
    simp only [polarCoord_symm_apply]
    by_cases h : q.2 ∈ Ioo 0 π
    · have hs := sin_pos_of_pos_of_lt_pi h.1 h.2
      rw [indicator_of_mem (s := univ ×ˢ Ioi 0) (mk_mem_prod (mem_univ _) (mul_pos hr hs)),
        indicator_of_mem (s := univ ×ˢ Ioo 0 π) (mk_mem_prod (mem_univ _) h)]
      dsimp only [H, G]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_pow, ← mul_assoc, ← pow_succ',
        Nat.sub_add_cancel hm, ENNReal.ofReal_mul (by positivity)]
    · have hs : q.1 * sin q.2 ∉ Ioi 0 := by
        refine not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hr.le ?_)
        apply sin_nonpos_of_nonpos_of_neg_pi_le _ hθ.1.le
        by_contra h'
        exact h ⟨lt_of_not_ge h', hθ.2⟩
      rw [indicator_of_notMem (fun h' => hs (mem_prod.1 h').2),
        indicator_of_notMem (fun h' => h (mem_prod.1 h').2), mul_zero]
  simp only [smul_eq_mul]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet ht,
    lintegral_indicator (MeasurableSet.univ.prod measurableSet_Ioo), polarCoord_target,
    restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioo),
    prod_inter_prod, univ_inter, inter_eq_left.mpr
      (Ioo_subset_Ioo (by linarith [pi_pos]) le_rfl), volume_eq_prod, ← prod_restrict]
  exact lintegral_prod _ hG.aemeasurable

/-- Surface integrals on the sphere of `ℝ ⊕₂ E`, keeping the angular
variable in the perpendicular factor. -/
theorem lintegral_toSphere_withLp_prod [Nontrivial E]
    {F : L(E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω : S(L(E)), F ω ∂(volume : Measure L(E)).toSphere =
      ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (Module.finrank ℝ E - 1)) *
        ∫⁻ ω : S(E), F (WithLp.toLp 2 (cos θ, sin θ • (ω : E)))
          ∂(volume : Measure E).toSphere := by
  let m := Module.finrank ℝ E
  let W (r : ℝ) := (Iio (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) r
  have hW : Measurable W := measurable_one.indicator measurableSet_Iio
  have hW' : Measurable fun r : ℝ => ENNReal.ofReal (r ^ m) * W r :=
    (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (r ^ m)).mul hW
  let H (x : L(E)) := W ‖x‖ * F (‖x‖⁻¹ • x)
  have hH : Measurable H := (hW.comp measurable_norm).mul (hF.comp (by fun_prop))
  let C := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m) * W r
  have hdim : Module.finrank ℝ L(E) - 1 = m := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, Module.finrank_prod,
      Module.finrank_self]
    dsimp [m]
    omega
  have hM : Measurable fun p : ℝ × S(E) =>
      F (WithLp.toLp 2 (cos p.1, sin p.1 • (p.2 : E))) := hF.comp (by fun_prop)
  have ha : Measurable fun θ => ENNReal.ofReal (sin θ ^ (m - 1)) *
      ∫⁻ ω : S(E), F (WithLp.toLp 2 (cos θ, sin θ • (ω : E)))
        ∂(volume : Measure E).toSphere :=
    (by fun_prop : Measurable fun θ => ENNReal.ofReal (sin θ ^ (m - 1))).mul
      hM.lintegral_prod_right'
  have h₁ : (∫⁻ x : L(E), H x) = C * ∫⁻ ω : S(L(E)),
      F ω ∂(volume : Measure L(E)).toSphere := by
    unfold C
    rw [lintegral_eq_lintegral_Ioi_lintegral_toSphere volume hH, hdim,
      ← lintegral_mul_const _ hW']
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r (hr : 0 < r)
    dsimp only
    have hp (ω : S(L(E))) : H (r • (ω : L(E))) = W r * F ω := by
      simp only [H, norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere, mul_one,
        smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hFs : Measurable fun ω : S(L(E)) => F ω := hF.comp measurable_subtype_coe
    rw [lintegral_congr hp, lintegral_const_mul _ hFs, mul_assoc]
  have h₂ : (∫⁻ x : L(E), H x) = C * ∫⁻ θ in Ioo 0 π,
      ENNReal.ofReal (sin θ ^ (m - 1)) * ∫⁻ ω : S(E),
        F (WithLp.toLp 2 (cos θ, sin θ • (ω : E))) ∂(volume : Measure E).toSphere := by
    unfold C
    rw [lintegral_withLp_prod_eq_polar hH,
      ← lintegral_mul_const _ hW']
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r (hr : 0 < r)
    dsimp only
    rw [← lintegral_const_mul _ ha]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro θ _
    dsimp only
    have hp (ω : S(E)) :
        H (WithLp.toLp 2 (r * cos θ, (r * sin θ) • (ω : E))) =
          W r * F (WithLp.toLp 2 (cos θ, sin θ • (ω : E))) := by
      let x : L(E) := WithLp.toLp 2 (cos θ, sin θ • (ω : E))
      have hx : ‖x‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
        simp only [x, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
          norm_smul, norm_eq_of_mem_sphere, mul_one, sq_abs, cos_sq_add_sin_sq,
          one_pow]
      rw [← smul_smul]
      change H (r • x) = W r * F x
      simp only [H, norm_smul, Real.norm_of_nonneg hr.le, hx, mul_one,
        smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hpair : Measurable (fun ω : S(E) => (θ, ω)) :=
      measurable_const.prodMk measurable_id
    have hFs : Measurable fun ω : S(E) => F (WithLp.toLp 2 (cos θ, sin θ • (ω : E))) := by
      have h := hM.comp hpair
      simpa only [Function.comp_def] using h
    rw [lintegral_congr hp, lintegral_const_mul _ hFs]
    ac_rfl
  have hC : C = ENNReal.ofReal (1 / (m + 1)) := by
    have hind : (fun r : Ioi (0 : ℝ) => W r) =
        (Iio (⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0 : ℝ))).indicator 1 := by
      ext r
      simp only [W, indicator_apply, mem_Iio, ← Subtype.coe_lt_coe, Pi.one_apply]
    unfold C
    rw [← lintegral_volumeIoiPow m hW, hind,
      lintegral_indicator_one measurableSet_Iio, volumeIoiPow_apply_Iio, one_pow]
  rw [h₁, hC] at h₂
  have hc : ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  exact (ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top).1 h₂

/-- Splitting a vector into its coordinate along a unit vector and its
orthogonal component is a linear isometry. -/
noncomputable def unitAxisIsometry {e : E} (he : ‖e‖ = 1) :
    L((ℝ ∙ e)ᗮ) ≃ₗᵢ[ℝ] E :=
  (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.toSpanUnitSingleton e he)
    (LinearIsometryEquiv.refl ℝ _)).trans (ℝ ∙ e).orthogonalDecomposition.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `‖e‖ = 1`, then `unitAxisIsometry he (WithLp.toLp 2 (t, y))` equals `t • e + (y : E)`. -/
@[simp]
theorem unitAxisIsometry_toLp {e : E} (he : ‖e‖ = 1) (t : ℝ) (y : (ℝ ∙ e)ᗮ) :
    unitAxisIsometry he (WithLp.toLp 2 (t, y)) = t • e + (y : E) := by
  rfl

/-- Lebesgue integration in the coordinate along a unit vector and the
orthogonal hyperplane. -/
theorem lintegral_eq_lintegral_unitAxis {e : E} (he : ‖e‖ = 1)
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : E, F x = ∫⁻ t : ℝ, ∫⁻ y : (ℝ ∙ e)ᗮ, F (t • e + (y : E)) := by
  have hT := (unitAxisIsometry he).measurePreserving.comp
    (WithLp.volume_preserving_toLp ℝ (ℝ ∙ e)ᗮ)
  have hM : Measurable fun p : ℝ × (ℝ ∙ e)ᗮ => F (p.1 • e + (p.2 : E)) :=
    hF.comp (by fun_prop)
  rw [← hT.lintegral_comp hF]
  change (∫⁻ p : ℝ × (ℝ ∙ e)ᗮ, F (unitAxisIsometry he (WithLp.toLp 2 (p.1, p.2)))) = _
  simp only [unitAxisIsometry_toLp]
  rw [volume_eq_prod, lintegral_prod _ hM.aemeasurable]

/-- Spherical integration around a unit axis with the complete transverse
angular variable. The surface measures are the polar surface measures. -/
theorem lintegral_toSphere_unitAxis (hd : 2 ≤ Module.finrank ℝ E)
    {e : E} (he : ‖e‖ = 1) {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ σ : S(E), F σ ∂(volume : Measure E).toSphere =
      ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (Module.finrank ℝ E - 2)) *
        ∫⁻ ω : S((ℝ ∙ e)ᗮ), F (cos θ • e + sin θ • ((ω : (ℝ ∙ e)ᗮ) : E))
          ∂(volume : Measure (ℝ ∙ e)ᗮ).toSphere := by
  let K : Submodule ℝ E := ℝ ∙ e
  have he₀ : e ≠ 0 := by intro h; simp [h] at he
  have hdim := K.finrank_add_finrank_orthogonal
  have hK : Module.finrank ℝ K = 1 := finrank_span_singleton he₀
  haveI : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hh : Module.finrank ℝ Kᗮ - 1 = Module.finrank ℝ E - 2 := by omega
  let A := unitAxisIsometry he
  rw [← lintegral_toSphere_comp_linearIsometryEquiv A F]
  have hM : Measurable fun x => F (A x) := hF.comp A.continuous.measurable
  rw [lintegral_toSphere_withLp_prod hM, hh]
  rfl

/-- On the negative hemisphere, reflecting a fixed unit vector across the
hyperplane perpendicular to the integration variable covers the sphere.
The surface Jacobian is `2^(n-1) * (-⟪k,e⟫)^(n-2)`. -/
theorem lintegral_toSphere_eq_reflect (hd : 2 ≤ Module.finrank ℝ E)
    {k : E} (hk : ‖k‖ = 1) {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ σ : S(E), F σ ∂(volume : Measure E).toSphere =
      ∫⁻ e : S(E) in {e | inner ℝ k (e : E) < 0},
        ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
          (-inner ℝ k (e : E)) ^ (Module.finrank ℝ E - 2)) *
            F (k - (2 * inner ℝ k (e : E)) • (e : E))
          ∂(volume : Measure E).toSphere := by
  let n := Module.finrank ℝ E - 2
  let K := (ℝ ∙ k)ᗮ
  let P (t : ℝ) (ω : K) := cos t • k + sin t • (ω : E)
  let J (t : ℝ) := ∫⁻ ω : S(K), F (P t ω) ∂(volume : Measure K).toSphere
  let G (e : E) := ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (-inner ℝ k e) ^ n) *
    F (k - (2 * inner ℝ k e) • e)
  let H := {e : E | inner ℝ k e < 0}
  have hH : MeasurableSet H := measurableSet_lt (by fun_prop) measurable_const
  have hG : Measurable G := by
    exact (by fun_prop : Measurable fun e : E =>
      ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (-inner ℝ k e) ^ n)).mul
        (hF.comp (by fun_prop))
  have hn : Module.finrank ℝ E - 1 = n + 1 := by dsimp [n]; omega
  rw [hn]
  change (∫⁻ σ : S(E), F σ ∂(volume : Measure E).toSphere) =
    ∫⁻ e : S(E) in {e | inner ℝ k (e : E) < 0}, G e ∂(volume : Measure E).toSphere
  have hHs : MeasurableSet {e : S(E) | inner ℝ k (e : E) < 0} :=
    hH.preimage measurable_subtype_coe
  rw [← lintegral_indicator hHs]
  have hInd : (fun e : S(E) =>
        ({e | inner ℝ k (e : E) < 0} : Set S(E)).indicator (fun e => G e) e) =
      fun e : S(E) => H.indicator G e := by
    funext e
    rfl
  rw [hInd, lintegral_toSphere_unitAxis hd hk hF,
    lintegral_toSphere_unitAxis hd hk (hG.indicator hH)]
  have hInner (t : ℝ) (ω : K) : inner ℝ k (P t ω) = cos t := by
    have ho : inner ℝ k (ω : E) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp ω.property
    simp [P, inner_add_right, real_inner_smul_right, hk, ho]
  have hReflect (t : ℝ) (ω : K) :
      k - (2 * cos t) • P t ω = P (2 * t - π) ω := by
    dsimp only [P]
    rw [cos_sub_pi, sin_sub_pi, cos_two_mul, sin_two_mul]
    module
  have hNeg (t : ℝ) (ht : t ∈ Ioo 0 π) : cos t < 0 ↔ π / 2 < t := by
    constructor
    · intro hc
      by_contra h
      have hm := strictAntiOn_cos.antitoneOn
        (show t ∈ Icc 0 π from ⟨ht.1.le, ht.2.le⟩)
        (show π / 2 ∈ Icc 0 π from ⟨by positivity, by linarith [pi_pos]⟩)
        (le_of_not_gt h)
      rw [cos_pi_div_two] at hm
      exact (not_le_of_gt hc) hm
    · exact fun h => cos_neg_of_pi_div_two_lt_of_lt h (by linarith [ht.2, pi_pos])
  let D := Ioo (π / 2) π
  let T (θ : ℝ) := ENNReal.ofReal (sin θ ^ n) * J θ
  have hSlice : (∫⁻ t in Ioo 0 π, ENNReal.ofReal (sin t ^ n) *
      ∫⁻ ω : S(K), (H.indicator G) (P t ω) ∂(volume : Measure K).toSphere) =
      ∫⁻ t in D, ENNReal.ofReal 2 * T (2 * t - π) := by
    have hDm : MeasurableSet D := measurableSet_Ioo
    have hD₁ : D ∩ Ioo 0 π = D :=
      inter_eq_left.mpr (Ioo_subset_Ioo (by positivity) le_rfl)
    have hcut : (∫⁻ t in Ioo 0 π,
        D.indicator (fun t => ENNReal.ofReal 2 * T (2 * t - π)) t) =
          ∫⁻ t in D, ENNReal.ofReal 2 * T (2 * t - π) := by
      rw [lintegral_indicator hDm, Measure.restrict_restrict hDm, hD₁]
    rw [← hcut]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    by_cases ht' : t ∈ D
    · rw [indicator_of_mem ht']
      have hcos : cos t < 0 := (hNeg t ht).mpr ht'.1
      have hsin := sin_pos_of_pos_of_lt_pi ht.1 ht.2
      have hpt (ω : S(K)) :
          (H.indicator G) (P t ω) = ENNReal.ofReal (2 ^ (n + 1) * (-cos t) ^ n) *
            F (P (2 * t - π) ω) := by
        have hm : P t ω ∈ H := by simpa only [H, mem_setOf_eq, hInner] using hcos
        rw [indicator_of_mem hm]
        simp only [G, hInner, hReflect]
      rw [lintegral_congr hpt]
      have hmeas : Measurable fun ω : S(K) => F (P (2 * t - π) ω) := by
        apply hF.comp
        dsimp [P]
        fun_prop
      rw [lintegral_const_mul _ hmeas, ← mul_assoc]
      dsimp only [T, J]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num),
        ← ENNReal.ofReal_mul (pow_nonneg hsin.le _)]
      have hpow : sin t ^ n * (2 ^ (n + 1) * (-cos t) ^ n) =
          2 * sin (2 * t - π) ^ n := by
        rw [sin_sub_pi, sin_two_mul, pow_succ', show -(2 * sin t * cos t) =
          2 * sin t * (-cos t) by ring, mul_pow, mul_pow]
        ring
      rw [hpow]
    · rw [indicator_of_notMem ht']
      have hc : ¬ cos t < 0 := by
        intro h
        exact ht' ⟨(hNeg t ht).mp h, ht.2⟩
      have hp (ω : S(K)) : H.indicator G (P t ω) = 0 := by
        apply indicator_of_notMem
        simpa only [H, mem_setOf_eq, hInner] using hc
      simp only [hp, lintegral_zero, mul_zero]
  change (∫⁻ t in Ioo 0 π, T t) = _
  rw [hSlice]
  have himage : (fun t : ℝ => 2 * t - π) '' D = Ioo 0 π := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro ht
      exact ⟨(t + π) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul (s := D)
    (f := fun t : ℝ => 2 * t - π) (f' := fun _ => 2) measurableSet_Ioo
    (fun t _ => by simpa only [id_eq, mul_one] using
      (((hasDerivAt_id t).const_mul 2).sub_const π).hasDerivWithinAt (s := D))
    (fun a _ b _ h => by linarith) T
  rwa [himage, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)] at hj

end PDEResLib
