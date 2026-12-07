import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.MaxwellianBackground
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.Splitting

/-!
# The Fourier lower bound of the grazing energy beyond the Fourier-invertible core

AMSY, Lemma 2.3, applies Bobylev's identity and the Fourier lower bound of ADVW (Proposition 2) to
the positive and negative parts `h^±` of `h`, which are only Lipschitz: their Fourier transforms
are not integrable. The library's Fourier lower bound
(`HasAngularTailBound.exists_lintegral_fourier_high_le_collisionDifferenceEnergyWith`, AMUXY JFA
(2012), Lemma 2.17) is proved on the Fourier-invertible core (continuous, integrable, with
integrable Fourier transform). This file extends it to every measurable `G ∈ L¹ ∩ L²`, for the
Maxwell-molecule grazing kernel `b₂ = b 1_{θ ≤ ε}` of (4.1), by Gaussian mollification
`G_n = M_{θ_n} ⋆ G`, `θ_n → 0`:

* `𝓕 G_n = e^{-2π² θ_n |ξ|²} 𝓕 G` is integrable and increases to `𝓕 G`, so the high-frequency
  energy of `G` is the limit of that of `G_n` (Fatou);
* the energy of the convolution is at most the average of the energies of the translates
  (Jensen), and translating `G` is translating the background `m` (translation invariance of the
  collision measure): `N_m(M_θ ⋆ G) ≤ ∫ M_θ(y) N_{m(· + y)}(G) dy`;
* the library's width comparison (AMUXY JFA (2012), (2.20)) passes from the standard Maxwellian
  to the narrow one `e^{-|v|²}`, whose translates by `y` are below `e^{3|y|²} e^{-3|v|²/4}`.

The result is stated with the background `e^{-3|v|²/4}` (`narrowGaussian`); any background above a
multiple of it (the standard Maxwellian, or the weighted backgrounds of Prop 4.1) gives the same
bound by monotonicity.

## Main definitions

* `maxwellGrazingKernel K ε`: kinetic factor `1`, angular factor `b₂ = b 1_{θ ≤ ε}`.
* `narrowGaussian v = e^{-3|v|²/4}`.
* `gaussianMollify θ G = M_{1,0,θ} ⋆ G`.

## Main results

* `lintegral_collisionMeasure_comp_translate`: translation invariance of the collision measure.
* `collisionDifferenceEnergyWith_gaussianMollify_le`: Jensen for the mollified energy.
* `exists_lintegral_fourier_high_le_maxwellGrazing`: the extended Fourier lower bound.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal FourierTransform Topology RealInnerProductSpace Convolution

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1

/-! ### The Maxwell-molecule grazing kernel -/

/-- The **Maxwell-molecule grazing kernel**: kinetic factor `1`, angular factor
`b₂ = b 1_{θ ≤ ε}` (the angular part of `grazingKernel K ε`). -/
def maxwellGrazingKernel (K : CollisionKernel 3) (ε : ℝ) : CollisionKernel 3 where
  kin _ := 1
  ang := (grazingKernel K ε).ang
  kin_nonneg _ := zero_le_one
  ang_nonneg := (grazingKernel K ε).ang_nonneg

/-- `(grazingKernel K ε).ang t` is bounded above by `K.ang t`. -/
theorem grazingKernel_ang_le (K : CollisionKernel 3) (ε t : ℝ) :
    (grazingKernel K ε).ang t ≤ K.ang t := by
  simp only [grazingKernel]
  split_ifs
  exacts [K.ang_nonneg t, le_rfl]

/-- If `θ ∈ Icc 0 Real.pi`, then `(grazingKernel K ε).ang (Real.cos θ)` equals `if ε < θ then 0
else K.ang (Real.cos θ)`. -/
theorem grazingKernel_ang_cos {K : CollisionKernel 3} {ε θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    (grazingKernel K ε).ang (Real.cos θ) = if ε < θ then 0 else K.ang (Real.cos θ) := by
  simp only [grazingKernel, Real.arccos_cos hθ.1 hθ.2]

/-- The Maxwell grazing kernel satisfies the angular tail bound under the stated truncation
hypotheses. -/
theorem hasAngularTailBound_maxwellGrazingKernel {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (ε : ℝ) :
    HasAngularTailBound (maxwellGrazingKernel K ε) s C :=
  h.of_ang_le (measurable_grazingKernel_ang ε h.measurable_ang) (grazingKernel_ang_le K ε)

/-- If `ε ≤ Real.pi / 2`, then `maxwellGrazingKernel K ε` is forward supported. -/
theorem isForwardSupported_maxwellGrazingKernel (K : CollisionKernel 3) {ε : ℝ}
    (hε : ε ≤ Real.pi / 2) : IsForwardSupported (maxwellGrazingKernel K ε) := by
  intro θ hθ
  change (grazingKernel K ε).ang (Real.cos θ) = 0
  rw [grazingKernel_ang_cos ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩,
    if_pos (hε.trans_lt hθ.1)]

/-- If `∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)` and `ε ≤ Real.pi`,
then for every `θ ∈ Ioc 0 (min a ε)`, `c * θ ^ (-1 - 2 * s)` is bounded above by `Real.sin θ ^ (3
- 2) * (maxwellGrazingKernel K ε).ang (Real.cos θ)`. -/
theorem maxwellGrazingKernel_lower {K : CollisionKernel 3} {s a c ε : ℝ}
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (hεπ : ε ≤ Real.pi) :
    ∀ θ ∈ Ioc 0 (min a ε), c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (3 - 2) * (maxwellGrazingKernel K ε).ang (Real.cos θ) := by
  intro θ hθ
  change _ ≤ Real.sin θ ^ (3 - 2) * (grazingKernel K ε).ang (Real.cos θ)
  rw [grazingKernel_ang_cos ⟨hθ.1.le, hθ.2.trans ((min_le_right _ _).trans hεπ)⟩,
    if_neg (not_lt.2 (hθ.2.trans (min_le_right _ _))), pow_one]
  exact hlow θ ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩

/-! ### Translation invariance of the collision measure -/

/-- Translate both incoming velocities by `y`. -/
def translateIncoming (y : Vel 3) (x : Z) : Z := ((x.1.1 + y, x.1.2 + y), x.2)

/-- `postVel (translateIncoming y x).1.1 (translateIncoming y x).1.2 (translateIncoming y x).2`
equals `postVel x.1.1 x.1.2 x.2 + y`. -/
theorem postVel_translateIncoming (y : Vel 3) (x : Z) :
    postVel (translateIncoming y x).1.1 (translateIncoming y x).1.2 (translateIncoming y x).2 =
      postVel x.1.1 x.1.2 x.2 + y := by
  simp only [translateIncoming, postVel, add_sub_add_right_eq_sub]
  module

/-- **Translation invariance of the collision measure**: translating both incoming velocities by
`y` preserves `B(v - v⋆, σ) dσ dv⋆ dv`. -/
theorem lintegral_collisionMeasure_comp_translate (J : CollisionKernel 3) (hk : Measurable J.kin)
    (hb : Measurable J.ang) (y : Vel 3) {F : Z → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (translateIncoming y x) ∂J.collisionMeasure = ∫⁻ x, F x ∂J.collisionMeasure := by
  let W (x : Z) := ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)
  have hW : Measurable W := (J.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hT : Measurable (translateIncoming y) := by unfold translateIncoming; fun_prop
  have hWT (x : Z) : W (translateIncoming y x) = W x := by
    simp only [W, translateIncoming, add_sub_add_right_eq_sub]
  have hmp : MeasurePreserving (translateIncoming y)
      (((volume : Measure (Vel 3)).prod volume).prod (sphereMeasure 3))
      (((volume : Measure (Vel 3)).prod volume).prod (sphereMeasure 3)) :=
    ((measurePreserving_add_right volume y).prod (measurePreserving_add_right volume y)).prod
      (MeasurePreserving.id _)
  change ∫⁻ x, F (translateIncoming y x) ∂(_ : Measure Z).withDensity W =
    ∫⁻ x, F x ∂(_ : Measure Z).withDensity W
  rw [lintegral_withDensity_eq_lintegral_mul _ hW
    (show Measurable fun x => F (translateIncoming y x) from hF.comp hT),
    lintegral_withDensity_eq_lintegral_mul _ hW hF, ← hmp.lintegral_comp (hW.mul hF)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, hWT]

/-! ### Jensen for a probability density -/

/-- **Jensen's inequality** for a probability density `ρ`: `(∫ ρ a)² ≤ ∫ ρ a²`. -/
theorem ofReal_sq_integral_mul_le {ρ a : Vel 3 → ℝ} (hρm : Measurable ρ) (hρ : Integrable ρ)
    (hρ₀ : ∀ y, 0 ≤ ρ y) (hρ₁ : ∫ y, ρ y = 1) (ha : Measurable a) :
    ENNReal.ofReal ((∫ y, ρ y * a y) ^ 2) ≤ ∫⁻ y, ENNReal.ofReal (ρ y * a y ^ 2) := by
  by_cases hfin : (∫⁻ y, ENNReal.ofReal (ρ y * a y ^ 2)) = ⊤
  · rw [hfin]; exact le_top
  have hm2 : Measurable fun y => ρ y * a y ^ 2 := hρm.mul (ha.pow_const 2)
  have h0 : 0 ≤ᵐ[volume] fun y => ρ y * a y ^ 2 :=
    ae_of_all _ fun y => mul_nonneg (hρ₀ y) (sq_nonneg _)
  have h2 : Integrable fun y => ρ y * a y ^ 2 :=
    (lintegral_ofReal_ne_top_iff_integrable hm2.aestronglyMeasurable h0).1 hfin
  have h1 : Integrable fun y => ρ y * a y := by
    refine (hρ.add h2).mono' (hρm.mul ha).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ₀ y), Pi.add_apply]
    have : |a y| ≤ 1 + a y ^ 2 := by nlinarith [sq_abs (a y), abs_nonneg (a y)]
    nlinarith [hρ₀ y]
  set m := ∫ y, ρ y * a y
  have hvar : 0 ≤ ∫ y, ρ y * (a y - m) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hρ₀ y) (sq_nonneg _)
  have hexp : ∫ y, ρ y * (a y - m) ^ 2 = (∫ y, ρ y * a y ^ 2) - m ^ 2 := by
    have he : (fun y => ρ y * (a y - m) ^ 2) =
        fun y => ρ y * a y ^ 2 - 2 * m * (ρ y * a y) + m ^ 2 * ρ y := by
      funext y; ring
    rw [he, integral_add (f := fun y => ρ y * a y ^ 2 - 2 * m * (ρ y * a y))
      (g := fun y => m ^ 2 * ρ y) (h2.sub (h1.const_mul _)) (hρ.const_mul _),
      integral_sub (f := fun y => ρ y * a y ^ 2) (g := fun y => 2 * m * (ρ y * a y)) h2
        (h1.const_mul _), integral_const_mul, integral_const_mul, hρ₁]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal h2 h0]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Gaussian mollification -/

/-- The **Gaussian mollification** `M_{1,0,θ} ⋆ G`. -/
def gaussianMollify (θ : ℝ) (G : Vel 3 → ℝ) (v : Vel 3) : ℝ :=
  ∫ y, maxwellian 1 0 θ y * G (v - y)

/-- `gaussianMollify θ G` equals `(maxwellian 1 0 θ) ⋆[ContinuousLinearMap.mul ℝ ℝ] G`. -/
theorem gaussianMollify_eq_convolution (θ : ℝ) (G : Vel 3 → ℝ) :
    gaussianMollify θ G = (maxwellian 1 0 θ) ⋆[ContinuousLinearMap.mul ℝ ℝ] G := by
  funext v
  rw [convolution_def]
  rfl

/-- If `0 < θ`, then `maxwellian 1 0 θ v` is bounded above by `(2 * Real.pi * θ) ^ (-((3 : ℕ) : ℝ)
/ 2)`. -/
theorem maxwellian_le_const {θ : ℝ} (hθ : 0 < θ) (v : Vel 3) :
    maxwellian 1 0 θ v ≤ (2 * Real.pi * θ) ^ (-((3 : ℕ) : ℝ) / 2) := by
  rw [maxwellian_def, one_mul]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
    have : 0 ≤ ‖v - 0‖ ^ 2 / (2 * θ) := by positivity
    linarith [neg_div (2 * θ) (‖v - 0‖ ^ 2)]))

/-- If `0 < θ` and `G` is integrable, then `fun y => maxwellian 1 0 θ y * G (v - y)` is
integrable. -/
theorem integrable_mul_comp_sub {θ : ℝ} (hθ : 0 < θ) {G : Vel 3 → ℝ} (hG : Integrable G)
    (v : Vel 3) : Integrable fun y => maxwellian 1 0 θ y * G (v - y) := by
  refine (hG.comp_sub_left v).bdd_mul (c := (2 * Real.pi * θ) ^ (-((3 : ℕ) : ℝ) / 2))
    continuous_maxwellian.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (maxwellian_nonneg zero_le_one hθ.le y)]
  exact maxwellian_le_const hθ y

/-- If `0 < θ` and `G` is integrable, then `gaussianMollify θ G` is continuous. -/
theorem continuous_gaussianMollify {θ : ℝ} (hθ : 0 < θ) {G : Vel 3 → ℝ} (hG : Integrable G) :
    Continuous (gaussianMollify θ G) := by
  rw [gaussianMollify_eq_convolution]
  refine BddAbove.continuous_convolution_left_of_integrable _ ?_ continuous_maxwellian hG
  refine ⟨(2 * Real.pi * θ) ^ (-((3 : ℕ) : ℝ) / 2), ?_⟩
  rintro _ ⟨v, rfl⟩
  change ‖maxwellian 1 0 θ v‖ ≤ _
  rw [Real.norm_of_nonneg (maxwellian_nonneg zero_le_one hθ.le v)]
  exact maxwellian_le_const hθ v

/-- If `0 < θ` and `G` is integrable, then `gaussianMollify θ G` is integrable. -/
theorem integrable_gaussianMollify {θ : ℝ} (hθ : 0 < θ) {G : Vel 3 → ℝ} (hG : Integrable G) :
    Integrable (gaussianMollify θ G) := by
  rw [gaussianMollify_eq_convolution]
  exact (integrable_maxwellian hθ).integrable_convolution _ hG

/-- Jensen pointwise: `(M_θ ⋆ G)² ≤ M_θ ⋆ G²`. -/
theorem ofReal_gaussianMollify_sq_le {θ : ℝ} (hθ : 0 < θ) {G : Vel 3 → ℝ} (hGm : Measurable G)
    (v : Vel 3) :
    ENNReal.ofReal (gaussianMollify θ G v ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (maxwellian 1 0 θ y * G (v - y) ^ 2) :=
  ofReal_sq_integral_mul_le continuous_maxwellian.measurable (integrable_maxwellian hθ)
    (maxwellian_nonneg zero_le_one hθ.le) (integral_maxwellian hθ)
    (hGm.comp (measurable_const.sub measurable_id))

/-- Assume `0 < θ`, `G` is measurable, `G` is integrable, and `fun v => G v ^ 2` is integrable.
Then `fun v => gaussianMollify θ G v ^ 2` is integrable. -/
theorem integrable_gaussianMollify_sq {θ : ℝ} (hθ : 0 < θ) {G : Vel 3 → ℝ} (hGm : Measurable G)
    (hG : Integrable G) (hG₂ : Integrable fun v => G v ^ 2) :
    Integrable fun v => gaussianMollify θ G v ^ 2 := by
  have hm : Measurable fun v => gaussianMollify θ G v ^ 2 :=
    ((continuous_gaussianMollify hθ hG).pow 2).measurable
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ fun v => sq_nonneg _)).1 (ne_top_of_le_ne_top ?_
      (lintegral_mono fun v => ofReal_gaussianMollify_sq_le hθ hGm v))
  have hjoint : Measurable fun p : Vel 3 × Vel 3 =>
      ENNReal.ofReal (maxwellian 1 0 θ p.2 * G (p.1 - p.2) ^ 2) := by
    have := continuous_maxwellian (d := 3) (ρ := 1) (u := 0) (θ := θ)
    fun_prop
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  have hinner (y : Vel 3) : ∫⁻ v, ENNReal.ofReal (maxwellian 1 0 θ y * G (v - y) ^ 2) =
      ENNReal.ofReal (maxwellian 1 0 θ y) * ∫⁻ v, ENNReal.ofReal (G v ^ 2) := by
    simp_rw [ENNReal.ofReal_mul (maxwellian_nonneg zero_le_one hθ.le y)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_sub_right_eq_self (fun v => ENNReal.ofReal (G v ^ 2)) y]
  simp_rw [hinner]
  rw [lintegral_mul_const _ continuous_maxwellian.measurable.ennreal_ofReal]
  refine ENNReal.mul_ne_top ?_ ?_
  · exact (lintegral_ofReal_ne_top_iff_integrable continuous_maxwellian.aestronglyMeasurable
      (ae_of_all _ (maxwellian_nonneg zero_le_one hθ.le))).2 (integrable_maxwellian hθ)
  · exact (lintegral_ofReal_ne_top_iff_integrable hG₂.aestronglyMeasurable
      (ae_of_all _ fun v => sq_nonneg _)).2 hG₂

/-- `𝓕(M_θ ⋆ G) = e^{-2θπ²|ξ|²} 𝓕G`. -/
theorem fourier_gaussianMollify {θ : ℝ} (hθ : 0 < θ) {G : Vel 3 → ℝ} (hG : Integrable G)
    (ξ : Vel 3) :
    𝓕 (fun v => (gaussianMollify θ G v : ℂ)) ξ =
      (Real.exp (-(2 * θ * Real.pi ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 (fun v => (G v : ℂ)) ξ := by
  have hconv : (fun v => (gaussianMollify θ G v : ℂ)) =
      (fun v => (maxwellian 1 0 θ v : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        fun v => (G v : ℂ) := by
    funext v
    rw [convolution_def, gaussianMollify, ← integral_complex_ofReal]
    simp only [ContinuousLinearMap.mul_apply', Complex.ofReal_mul]
  rw [hconv, ← fourier_centered_unit_maxwellian hθ]
  exact Real.fourier_mul_convolution_eq (R := ℂ) (integrable_maxwellian hθ).ofReal hG.ofReal ξ

/-- `e^{-b|ξ|²}` is integrable on `ℝ³` for `b > 0`. -/
theorem integrable_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    Integrable fun ξ : Vel 3 => Real.exp (-(b * ‖ξ‖ ^ 2)) := by
  have hθ : 0 < (2 * b)⁻¹ := by positivity
  refine ((integrable_maxwellian (d := 3) (ρ := 1) (u := 0) hθ).const_mul
    ((2 * Real.pi * (2 * b)⁻¹) ^ ((3 : ℝ) / 2))).congr (ae_of_all _ fun ξ => ?_)
  simp only [maxwellian_def, one_mul, sub_zero]
  rw [← mul_assoc, ← Real.rpow_add (by positivity)]
  norm_num
  field_simp

/-- If `0 < θ` and `G` is integrable, then `𝓕 fun v => (gaussianMollify θ G v : ℂ)` is integrable.
-/
theorem integrable_fourier_gaussianMollify {θ : ℝ} (hθ : 0 < θ) {G : Vel 3 → ℝ}
    (hG : Integrable G) : Integrable (𝓕 fun v => (gaussianMollify θ G v : ℂ)) := by
  have hb : 0 < 2 * θ * Real.pi ^ 2 := by positivity
  refine ((integrable_exp_neg_mul_norm_sq hb).mul_const (∫ v, ‖(G v : ℂ)‖)).mono'
    (FourierL2.continuous_fourier_of_integrable
      (integrable_gaussianMollify hθ hG).ofReal).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  rw [fourier_gaussianMollify hθ hG ξ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left (FourierL2.norm_fourier_le _ ξ) (Real.exp_nonneg _)

/-- **The energy of a mollification** (Jensen and translation invariance):
`N_m(M_θ ⋆ G) ≤ ∫ M_θ(y) N_{m(· + y)}(G) dy`. -/
theorem collisionDifferenceEnergyWith_gaussianMollify_le (J : CollisionKernel 3)
    (hk : Measurable J.kin) (hb : Measurable J.ang) {θ : ℝ} (hθ : 0 < θ) {m G : Vel 3 → ℝ}
    (hm : Measurable m) (hm₀ : ∀ w, 0 ≤ m w) (hGm : Measurable G) (hG : Integrable G) :
    collisionDifferenceEnergyWith J m (gaussianMollify θ G) ≤
      ∫⁻ y, ENNReal.ofReal (maxwellian 1 0 θ y) *
        collisionDifferenceEnergyWith J (fun w => m (w + y)) G := by
  unfold collisionDifferenceEnergyWith
  let M := maxwellian (d := 3) 1 0 θ
  have hMm : Measurable M := continuous_maxwellian.measurable
  let F (x : Z) (y : Vel 3) : ℝ≥0∞ := ENNReal.ofReal (M y) *
    ENNReal.ofReal (m x.1.2 * (G (postVel x.1.1 x.1.2 x.2 - y) - G (x.1.1 - y)) ^ 2)
  have hF : Measurable (Function.uncurry F) := by
    unfold F; fun_prop
  have hpt (x : Z) : ENNReal.ofReal (m x.1.2 *
      (gaussianMollify θ G (postVel x.1.1 x.1.2 x.2) - gaussianMollify θ G x.1.1) ^ 2) ≤
      ∫⁻ y, F x y := by
    have hd : gaussianMollify θ G (postVel x.1.1 x.1.2 x.2) - gaussianMollify θ G x.1.1 =
        ∫ y, M y * (G (postVel x.1.1 x.1.2 x.2 - y) - G (x.1.1 - y)) := by
      rw [gaussianMollify, gaussianMollify, ← integral_sub (integrable_mul_comp_sub hθ hG _)
        (integrable_mul_comp_sub hθ hG _)]
      simp only [mul_sub]
      rfl
    rw [hd, ENNReal.ofReal_mul (hm₀ _)]
    have hJ := ofReal_sq_integral_mul_le hMm (integrable_maxwellian hθ)
      (maxwellian_nonneg zero_le_one hθ.le) (integral_maxwellian hθ)
      (a := fun y => G (postVel x.1.1 x.1.2 x.2 - y) - G (x.1.1 - y)) (by fun_prop)
    refine (mul_le_mul_right hJ _).trans_eq ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    have hM0 : 0 ≤ M y := maxwellian_nonneg zero_le_one hθ.le y
    simp only [F]
    rw [← ENNReal.ofReal_mul (hm₀ _), ← ENNReal.ofReal_mul hM0]
    congr 1
    ring
  haveI : SFinite J.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure; set_option synthInstance.maxSize 512 in infer_instance
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_lintegral_swap hF.aemeasurable]
  refine lintegral_mono fun y => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (le_of_eq ?_) _
  let H (x : Z) : ℝ≥0∞ :=
    ENNReal.ofReal (m (x.1.2 + y) * (G (postVel x.1.1 x.1.2 x.2) - G x.1.1) ^ 2)
  have hH : Measurable H := by unfold H; fun_prop
  rw [← lintegral_collisionMeasure_comp_translate J hk hb (-y) hH]
  refine lintegral_congr fun x => ?_
  simp only [H, postVel_translateIncoming]
  simp only [translateIncoming, neg_add_cancel_right, sub_eq_add_neg]

/-! ### Translates of the narrow Gaussian -/

/-- The background `e^{-3|v|²/4}`, narrower than the standard Maxwellian. -/
def narrowGaussian (v : Vel 3) : ℝ := Real.exp (-(3 / 4 * ‖v‖ ^ 2))

/-- `narrowGaussian` is measurable. -/
theorem measurable_narrowGaussian : Measurable narrowGaussian := by
  unfold narrowGaussian; fun_prop

/-- `narrowGaussian v` is nonnegative. -/
theorem narrowGaussian_nonneg (v : Vel 3) : 0 ≤ narrowGaussian v := (Real.exp_pos _).le

/-- The translates of `M_{1,0,1/2} = π^{-3/2} e^{-|v|²}` are below `e^{3|y|²}` times the narrow
Gaussian. -/
theorem maxwellian_half_add_le (w y : Vel 3) :
    maxwellian 1 0 (1 / 2) (w + y) ≤
      Real.pi ^ (-((3 : ℕ) : ℝ) / 2) * (Real.exp (3 * ‖y‖ ^ 2) * narrowGaussian w) := by
  rw [maxwellian_def, one_mul, narrowGaussian, ← Real.exp_add, sub_zero]
  have h2 : (2 * Real.pi * (1 / 2)) = Real.pi := by ring
  rw [h2]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have htri : ‖w‖ - ‖y‖ ≤ ‖w + y‖ := by
    have := norm_sub_norm_le w (-y); rwa [sub_neg_eq_add, norm_neg] at this
  have hsq : (‖w‖ - ‖y‖) ^ 2 ≤ ‖w + y‖ ^ 2 ∨ ‖w‖ - ‖y‖ < 0 := by
    rcases le_or_gt 0 (‖w‖ - ‖y‖) with h | h
    · exact Or.inl (pow_le_pow_left₀ h htri 2)
    · exact Or.inr h
  have hab : 3 / 4 * ‖w‖ ^ 2 - 3 * ‖y‖ ^ 2 ≤ ‖w + y‖ ^ 2 := by
    rcases hsq with h | h
    · nlinarith [sq_nonneg (‖w‖ / 2 - 2 * ‖y‖)]
    · nlinarith [norm_nonneg (w + y), norm_nonneg w, norm_nonneg y]
  have : -‖w + y‖ ^ 2 / (2 * (1 / 2)) = -‖w + y‖ ^ 2 := by ring
  rw [this]
  linarith

/-- The Gaussian moment `∫ M_θ(y) e^{3|y|²} dy ≤ 2^{3/2}` for `θ ≤ 1/12`. -/
theorem lintegral_maxwellian_mul_exp_le {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1 / 12) :
    ∫⁻ y : Vel 3, ENNReal.ofReal (maxwellian 1 0 θ y) * ENNReal.ofReal (Real.exp (3 * ‖y‖ ^ 2))
      ≤ ENNReal.ofReal (2 ^ ((3 : ℝ) / 2)) := by
  have hpt (y : Vel 3) : maxwellian 1 0 θ y * Real.exp (3 * ‖y‖ ^ 2) ≤
      2 ^ ((3 : ℝ) / 2) * maxwellian 1 0 (2 * θ) y := by
    simp only [maxwellian_def, one_mul, sub_zero]
    have hc : (2 * Real.pi * (2 * θ)) ^ (-((3 : ℕ) : ℝ) / 2) =
        2 ^ (-((3 : ℕ) : ℝ) / 2) * (2 * Real.pi * θ) ^ (-((3 : ℕ) : ℝ) / 2) := by
      rw [show 2 * Real.pi * (2 * θ) = 2 * (2 * Real.pi * θ) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    rw [hc, ← mul_assoc, ← mul_assoc, ← Real.rpow_add (by norm_num)]
    norm_num
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hy := sq_nonneg ‖y‖
    rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hθ.le hy) (by linarith : (0 : ℝ) ≤ 1 - 12 * θ)]
  calc _ = ∫⁻ y : Vel 3, ENNReal.ofReal (maxwellian 1 0 θ y * Real.exp (3 * ‖y‖ ^ 2)) :=
        lintegral_congr fun y => (ENNReal.ofReal_mul (maxwellian_nonneg zero_le_one hθ.le y)).symm
    _ ≤ ∫⁻ y : Vel 3, ENNReal.ofReal (2 ^ ((3 : ℝ) / 2)) *
          ENNReal.ofReal (maxwellian 1 0 (2 * θ) y) := lintegral_mono fun y => by
        rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (hpt y)
    _ = ENNReal.ofReal (2 ^ ((3 : ℝ) / 2)) := by
        rw [lintegral_const_mul _ continuous_maxwellian.measurable.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_maxwellian (by positivity))
            (ae_of_all _ (maxwellian_nonneg zero_le_one (by positivity))),
          integral_maxwellian (by positivity), ENNReal.ofReal_one, mul_one]

/-! ### The extended Fourier lower bound -/

/-- If `∀ w, m w ≤ m' w`, then `collisionDifferenceEnergyWith J m g` is bounded above by
`collisionDifferenceEnergyWith J m' g`. -/
theorem collisionDifferenceEnergyWith_mono_background (J : CollisionKernel 3) {m m' g : Vel 3 → ℝ}
    (hm : ∀ w, m w ≤ m' w) : collisionDifferenceEnergyWith J m g ≤
      collisionDifferenceEnergyWith J m' g :=
  lintegral_mono fun _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hm _) (sq_nonneg _))

/-- **The Fourier lower bound of the Maxwell-molecule grazing energy on `L¹ ∩ L²`** (AMSY,
Lemma 2.3, Fourier step, after ADVW Proposition 2 and AMUXY JFA (2012), Lemma 2.17): for the
angular kernel `b₂ = b 1_{θ ≤ ε}`, `ε ≤ a` (the range of the lower bound near grazing),
`∫_{|ξ| ≥ 1/ε} |ξ|^{2s} |Ĝ(ξ)|² ≤ D ∫ b₂ e^{-3|v⋆|²/4} (G(v′) - G(v))²` for every measurable
`G ∈ L¹ ∩ L²`. The constant `D` depends on `ε`. -/
theorem exists_lintegral_fourier_high_le_maxwellGrazing {K : CollisionKernel 3} {s a c ε : ℝ}
    {C : ℝ≥0} (h : HasAngularTailBound K s C) (hs₀ : 0 < s) (hs : s < 1) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (hε : 0 < ε) (hεa : ε ≤ a) (hεπ : ε ≤ Real.pi / 2) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {G : Vel 3 → ℝ}, Measurable G → Integrable G →
      Integrable (fun v => G v ^ 2) →
      (∫⁻ ξ : Vel 3 in {ξ | ε⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
        ENNReal.ofReal (‖𝓕 (fun v => (G v : ℂ)) ξ‖ ^ 2)) ≤
        D * collisionDifferenceEnergyWith (maxwellGrazingKernel K ε) narrowGaussian G := by
  set J := maxwellGrazingKernel K ε
  have hJt := hasAngularTailBound_maxwellGrazingKernel h ε
  have hJf := isForwardSupported_maxwellGrazingKernel K hεπ
  have hJk : ∀ r, J.kin r = 1 := fun _ => rfl
  have hJkm : Measurable J.kin := measurable_const
  have hJb : Measurable J.ang := hJt.measurable_ang
  have hlowJ := maxwellGrazingKernel_lower hlow (s := s) (c := c)
    (hεπ.trans (by linarith [Real.pi_pos]))
  rw [min_eq_right hεa] at hlowJ
  obtain ⟨D₁, hD₁, hF⟩ := hJt.exists_lintegral_fourier_high_le_collisionDifferenceEnergyWith
    (by norm_num) hs₀ hs hJf hJk hε hεπ hc hlowJ
  obtain ⟨B, hB, hW⟩ := hJt.exists_collisionDifferenceEnergyWith_maxwellian_le (by norm_num)
    hJf hs hJk one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  let c₀ : ℝ := Real.pi ^ (-((3 : ℕ) : ℝ) / 2)
  have hc₀ : 0 ≤ c₀ := by positivity
  refine ⟨D₁ * B * (ENNReal.ofReal c₀ * ENNReal.ofReal (2 ^ ((3 : ℝ) / 2))), by finiteness,
    fun {G} hGm hG hG₂ => ?_⟩
  let N := collisionDifferenceEnergyWith J narrowGaussian G
  let θn (n : ℕ) : ℝ := (12 * ((n : ℝ) + 1))⁻¹
  have hθn (n : ℕ) : 0 < θn n := by positivity
  have hθn' (n : ℕ) : θn n ≤ 1 / 12 := by
    simp only [θn]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
  let E : Set (Vel 3) := {ξ | ε⁻¹ ≤ ‖ξ‖}
  have hE : MeasurableSet E := measurableSet_le measurable_const continuous_norm.measurable
  let w (ξ : Vel 3) := ENNReal.ofReal (‖ξ‖ ^ (2 * s))
  let U (n : ℕ) (ξ : Vel 3) := ENNReal.ofReal
    (‖𝓕 (fun v => (gaussianMollify (θn n) G v : ℂ)) ξ‖ ^ 2)
  -- the bound at each mollification
  have hstep (n : ℕ) : (∫⁻ ξ in E, w ξ * U n ξ) ≤
      D₁ * B * (ENNReal.ofReal c₀ * ENNReal.ofReal (2 ^ ((3 : ℝ) / 2))) * N := by
    have hGn := continuous_gaussianMollify (hθn n) hG
    have h1 := hF hGn (integrable_gaussianMollify (hθn n) hG)
      (integrable_gaussianMollify_sq (hθn n) hGm hG hG₂)
      (integrable_fourier_gaussianMollify (hθn n) hG)
    have h2 := hW hGn (integrable_gaussianMollify (hθn n) hG)
      (integrable_gaussianMollify_sq (hθn n) hGm hG hG₂)
      (integrable_fourier_gaussianMollify (hθn n) hG)
    have h3 := collisionDifferenceEnergyWith_gaussianMollify_le J hJkm hJb (hθn n)
      (m := maxwellian 1 0 (1 / 2)) continuous_maxwellian.measurable
      (maxwellian_nonneg zero_le_one (by norm_num)) hGm hG
    have h4 : (∫⁻ y, ENNReal.ofReal (maxwellian 1 0 (θn n) y) *
        collisionDifferenceEnergyWith J (fun w => maxwellian 1 0 (1 / 2) (w + y)) G) ≤
        ENNReal.ofReal c₀ * ENNReal.ofReal (2 ^ ((3 : ℝ) / 2)) * N := by
      calc _ ≤ ∫⁻ y, ENNReal.ofReal (maxwellian 1 0 (θn n) y) *
            (ENNReal.ofReal c₀ * ENNReal.ofReal (Real.exp (3 * ‖y‖ ^ 2)) * N) := by
            refine lintegral_mono fun y => mul_le_mul_right ?_ _
            refine (collisionDifferenceEnergyWith_mono_background J
              (m' := fun w => c₀ * Real.exp (3 * ‖y‖ ^ 2) * narrowGaussian w)
              fun w => by rw [mul_assoc]; exact maxwellian_half_add_le w y).trans_eq ?_
            rw [collisionDifferenceEnergyWith_mul_const_background J (by positivity),
              ENNReal.ofReal_mul hc₀]
        _ = ∫⁻ y, ENNReal.ofReal c₀ * (ENNReal.ofReal (maxwellian 1 0 (θn n) y) *
              ENNReal.ofReal (Real.exp (3 * ‖y‖ ^ 2))) * N := lintegral_congr fun y => by ring
        _ = ENNReal.ofReal c₀ * (∫⁻ y : Vel 3, ENNReal.ofReal (maxwellian 1 0 (θn n) y) *
              ENNReal.ofReal (Real.exp (3 * ‖y‖ ^ 2))) * N := by
            have hm : Measurable fun y : Vel 3 => ENNReal.ofReal (maxwellian 1 0 (θn n) y) *
                ENNReal.ofReal (Real.exp (3 * ‖y‖ ^ 2)) :=
              continuous_maxwellian.measurable.ennreal_ofReal.mul (by fun_prop)
            rw [lintegral_mul_const _ (hm.const_mul _), lintegral_const_mul _ hm]
        _ ≤ _ := by
            gcongr
            exact lintegral_maxwellian_mul_exp_le (hθn n) (hθn' n)
    calc (∫⁻ ξ in E, w ξ * U n ξ) ≤ D₁ * collisionDifferenceEnergyWith J (maxwellian 1 0 1)
          (gaussianMollify (θn n) G) := h1
      _ ≤ D₁ * (B * (ENNReal.ofReal c₀ * ENNReal.ofReal (2 ^ ((3 : ℝ) / 2)) * N)) := by
          gcongr
          exact h2.trans (mul_le_mul_right (h3.trans h4) _)
      _ = _ := by ring
  -- Fatou along the mollifications
  have hlim (ξ : Vel 3) : Tendsto (fun n => w ξ * U n ξ) atTop
      (𝓝 (w ξ * ENNReal.ofReal (‖𝓕 (fun v => (G v : ℂ)) ξ‖ ^ 2))) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    have hθ0 : Tendsto θn atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => 12 * ((n : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num)
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      exact tendsto_inv_atTop_zero.comp this
    have hcont : Continuous fun t : ℝ =>
        ENNReal.ofReal (‖(Real.exp (-(2 * t * Real.pi ^ 2 * ‖ξ‖ ^ 2)) : ℂ) *
          𝓕 (fun v => (G v : ℂ)) ξ‖ ^ 2) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h := (hcont.tendsto 0).comp hθ0
    simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, U, fourier_gaussianMollify (hθn n) hG ξ]
  have hmeasU (n : ℕ) : Measurable fun ξ => w ξ * U n ξ := by
    refine (show Measurable w by unfold w; fun_prop).mul ?_
    exact ((FourierL2.continuous_fourier_of_integrable
      (integrable_gaussianMollify (hθn n) hG).ofReal).norm.pow 2).measurable.ennreal_ofReal
  calc (∫⁻ ξ in E, w ξ * ENNReal.ofReal (‖𝓕 (fun v => (G v : ℂ)) ξ‖ ^ 2))
      = ∫⁻ ξ in E, liminf (fun n => w ξ * U n ξ) atTop :=
        lintegral_congr fun ξ => (hlim ξ).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ξ in E, w ξ * U n ξ) atTop := lintegral_liminf_le hmeasU
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hstep)

end KineticTheory.Boltzmann.AMSY
