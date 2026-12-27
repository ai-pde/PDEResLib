import PDEResLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.SegmentIntegralBounds

set_option synthInstance.maxSize 512

/-!
# Pairing with the localized kinetic factor in (L²)

Cauchy–Schwarz puts the relative-velocity factor and the partner input in
different quadratic integrals. In the first, translation of the partner
velocity separates the kinetic and test factors exactly. The resulting constant is
`relativePairingConst`.
-/

open MeasureTheory Metric Set AffineMap
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The (L²) kinetic-profile pairing used for the singular physical block
in He, Lemma 2.1. The second quadratic integral uses a uniform bound at a
fixed partner velocity. -/
theorem lintegral_relative_mul_comp_lineMap_postVel_mul_le {d : ℕ}
    (B : Vel d → sphere (0 : Vel d) 1 → ℝ≥0∞) (hB : Measurable (Function.uncurry B))
    (κ ι : ℝ) {A f g H : Vel d → ℝ≥0∞}
    (hA : Measurable A) (hf : Measurable f) (hg : Measurable g) (hH : Measurable H)
    {C : ℝ≥0∞} (hC : ∀ vs : Vel d,
      ∫⁻ v, ∫⁻ σ, B (v - vs) σ * H (lineMap v (postVel v vs σ) κ) ^ (2 : ℝ)
        ∂sphereMeasure d ≤ C * ∫⁻ w, H w ^ (2 : ℝ)) :
    ∫⁻ vs : Vel d, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      B (v - vs) σ *
        ((A (v - vs) * f (lineMap v (postVel v vs σ) ι)) *
          (g vs * H (lineMap v (postVel v vs σ) κ))) ∂sphereMeasure d ≤
      ((∫⁻ z : Vel d, ∫⁻ σ, B z σ * A z ^ (2 : ℝ) ∂sphereMeasure d) *
        ∫⁻ w, f w ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
      (((∫⁻ vs, g vs ^ (2 : ℝ)) * C) * ∫⁻ w, H w ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  let S := sphere (0 : Vel d) 1
  let ν := sphereMeasure d
  let X := Vel d × Vel d × S
  let μ := (volume : Measure (Vel d)).prod ((volume : Measure (Vel d)).prod ν)
  let Z (x : X) := x.2.1 - x.1
  let P (t : ℝ) (x : X) := lineMap x.2.1 (postVel x.2.1 x.1 x.2.2) t
  have hZ : Measurable Z := by unfold Z; fun_prop
  have hP (t : ℝ) : Measurable (P t) := by
    unfold P postVel
    simp only [lineMap_apply_module']
    fun_prop
  let W (x : X) := B (Z x) x.2.2
  let U (x : X) := A (Z x) * f (P ι x)
  let V (x : X) := g x.1 * H (P κ x)
  have hW : Measurable W := hB.comp (hZ.prodMk (measurable_snd.comp measurable_snd))
  have hU : Measurable U := (hA.comp hZ).mul (hf.comp (hP ι))
  have hV : Measurable V := (hg.comp measurable_fst).mul (hH.comp (hP κ))
  have hsplit {J : X → ℝ≥0∞} (hJ : Measurable J) :
      ∫⁻ x : X, J x ∂μ = ∫⁻ vs, ∫⁻ v, ∫⁻ σ, J (vs, v, σ) ∂ν := by
    refine (lintegral_prod J hJ.aemeasurable).trans (lintegral_congr fun vs => ?_)
    exact lintegral_prod _ (hJ.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hleft : (∫⁻ x : X, W x * U x ^ (2 : ℝ) ∂μ) =
      (∫⁻ z : Vel d, ∫⁻ σ, B z σ * A z ^ (2 : ℝ) ∂ν) * ∫⁻ w, f w ^ (2 : ℝ) := by
    rw [hsplit (J := fun x => W x * U x ^ (2 : ℝ)) (hW.mul (hU.pow_const _))]
    simpa only [U, W, Z, P, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      mul_assoc] using
        lintegral_lintegral_relative_mul_comp_lineMap_postVel_eq
          (fun z σ => B z σ * A z ^ (2 : ℝ))
          (hB.mul ((hA.pow_const _).comp measurable_fst)) ι (hf.pow_const (2 : ℝ))
  have hright : (∫⁻ x : X, W x * V x ^ (2 : ℝ) ∂μ) ≤
      (((∫⁻ vs, g vs ^ (2 : ℝ)) * C) * ∫⁻ w, H w ^ (2 : ℝ)) := by
    rw [hsplit (J := fun x => W x * V x ^ (2 : ℝ)) (hW.mul (hV.pow_const _))]
    have hv (vs : Vel d) :
        (∫⁻ v, ∫⁻ σ, W (vs, v, σ) * V (vs, v, σ) ^ (2 : ℝ) ∂ν) ≤
          g vs ^ (2 : ℝ) * (C * ∫⁻ w, H w ^ (2 : ℝ)) := by
      have hJ : Measurable (Function.uncurry fun v (σ : S) =>
          B (v - vs) σ * H (P κ (vs, v, σ)) ^ (2 : ℝ)) :=
        (hW.mul ((hH.comp (hP κ)).pow_const _)).comp (measurable_const.prodMk measurable_id)
      have hform (v : Vel d) (σ : S) :
          W (vs, v, σ) * V (vs, v, σ) ^ (2 : ℝ) =
            g vs ^ (2 : ℝ) * (B (v - vs) σ * H (P κ (vs, v, σ)) ^ (2 : ℝ)) := by
        rw [show V (vs, v, σ) = g vs * H (P κ (vs, v, σ)) from rfl,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        change B (v - vs) σ * _ = _
        ac_rfl
      simp_rw [hform]
      have hinner (v : Vel d) :
          Measurable (fun σ : S => B (v - vs) σ * H (P κ (vs, v, σ)) ^ (2 : ℝ)) :=
        hJ.comp (measurable_const.prodMk measurable_id)
      have houter : Measurable (fun v => ∫⁻ σ : S,
          B (v - vs) σ * H (P κ (vs, v, σ)) ^ (2 : ℝ) ∂ν) :=
        hJ.lintegral_prod_right'
      have heq (v : Vel d) :
          (∫⁻ σ : S, g vs ^ (2 : ℝ) * (B (v - vs) σ * H (P κ (vs, v, σ)) ^ (2 : ℝ)) ∂ν) =
            g vs ^ (2 : ℝ) * ∫⁻ σ : S, B (v - vs) σ * H (P κ (vs, v, σ)) ^ (2 : ℝ) ∂ν :=
        lintegral_const_mul (g vs ^ (2 : ℝ)) (hinner v)
      refine (lintegral_congr heq).le.trans ?_
      rw [lintegral_const_mul _ houter]
      exact mul_le_mul_right (hC vs) _
    refine (lintegral_mono hv).trans_eq ?_
    rw [lintegral_mul_const _ (hg.pow_const (2 : ℝ)), mul_assoc]
  have hp := hsplit (J := fun x => W x * (U x * V x)) (hW.mul (hU.mul hV))
  change (∫⁻ vs, ∫⁻ v, ∫⁻ σ, W (vs, v, σ) * (U (vs, v, σ) * V (vs, v, σ)) ∂ν) ≤ _
  rw [← hp]
  refine (Inequalities.lintegral_mul_mul_le hW.aemeasurable hU.aemeasurable hV.aemeasurable
    ).trans ?_
  rw [hleft]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hright (by norm_num)) _

/-- The constant `(D₁ D₂)^{1/2}` of the singular-block pairing in He, Lemma 2.1. Here
`D₁ = C c_{d,s}` bounds the relative-velocity moment of the kinetic profile and
`D₂ = 2^d C (2^{1-s} + 2^s) c_{d,s}` the moment along the collision segment, where `c_{d,s}` is
`angularMomentConst d s`. -/
def relativePairingConst (d : ℕ) (s : ℝ) (C : ℝ≥0) : ℝ≥0∞ :=
  (C * ENNReal.ofReal (angularMomentConst d s)) ^ (1 / 2 : ℝ) *
    ((2 : ℝ≥0∞) ^ d * (C * ENNReal.ofReal ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst d s))) ^
      (1 / 2 : ℝ)

/-- `relativePairingConst d s C` is finite. -/
theorem relativePairingConst_ne_top (d : ℕ) (s : ℝ) (C : ℝ≥0) :
    relativePairingConst d s C ≠ ⊤ := by
  unfold relativePairingConst
  finiteness

section SingularPairing

variable {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
  (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
  (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) {r : ℝ} (hr : 0 < r)
include h hforward hd hs₀ hs hr

/-- The normalized minimum moment yields the singular-block pairing,
with an `L²` norm for both the kinetic profile and the partner input.
This controls the small-displacement weight and, after division by
`r²`, the large-displacement weight in He, Lemma 2.1. -/
private theorem lintegral_relative_min_comp_lineMap_postVel_mul_le
    {κ ι : ℝ} (hκ : κ ∈ Icc 0 1)
    {A f g H : Vel d → ℝ≥0∞} (hA : Measurable A) (hf : Measurable f)
    (hg : Measurable g) (hH : Continuous H) :
    let B := fun (z : Vel d) (σ : sphere (0 : Vel d) 1) =>
      ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
        min (‖postVelStar z 0 σ‖ ^ 2) (r ^ 2)) * ENNReal.ofReal (‖z‖ ^ (-2 * s))
    ∫⁻ vs : Vel d, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      B (v - vs) σ * ((A (v - vs) * f (lineMap v (postVel v vs σ) ι)) *
        (g vs * H (lineMap v (postVel v vs σ) κ))) ∂sphereMeasure d ≤
      (((C * ENNReal.ofReal (angularMomentConst d s * r ^ (2 - 2 * s))) *
          (∫⁻ z, A z ^ (2 : ℝ))) * ∫⁻ w, f w ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (((∫⁻ vs, g vs ^ (2 : ℝ)) * (2 ^ d * (C * ENNReal.ofReal
          ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst d s * r ^ (2 - 2 * s))))) *
          ∫⁻ w, H w ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  intro B
  have hB : Measurable (Function.uncurry B) := by
    refine Measurable.mul ?_ (measurable_fst.norm.pow_const _).ennreal_ofReal
    apply Measurable.ennreal_ofReal
    refine (h.measurable_ang.comp (by fun_prop)).mul ?_
    unfold postVelStar
    fun_prop
  have hH₂ : Continuous (fun v => H v ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const.comp hH
  -- The moment along the collision segment, at fixed partner velocity.
  have hC (vs : Vel d) :
      ∫⁻ v, ∫⁻ σ, B (v - vs) σ * H (lineMap v (postVel v vs σ) κ) ^ (2 : ℝ)
        ∂sphereMeasure d ≤ (2 ^ d * (C * ENNReal.ofReal
          ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst d s * r ^ (2 - 2 * s)))) *
          ∫⁻ w, H w ^ (2 : ℝ) := by
    have hnorm (v : Vel d) (σ : sphere (0 : Vel d) 1) :
        ‖postVelStar (v - vs) 0 σ‖ = ‖postVel v vs σ - v‖ := by
      rw [postVel_sub_self_eq_neg, norm_neg]
    simpa only [B, hnorm, mul_assoc] using
      h.lintegral_lintegral_relative_min_comp_postVel_le hforward hd hs₀ hs vs hr hH₂ hκ
  refine (lintegral_relative_mul_comp_lineMap_postVel_mul_le B hB κ ι hA hf hg hH.measurable
    hC).trans ?_
  -- The relative-velocity moment of the kinetic profile.
  have hmass : (∫⁻ z : Vel d, ∫⁻ σ, B z σ * A z ^ (2 : ℝ) ∂sphereMeasure d) ≤
      C * ENNReal.ofReal (angularMomentConst d s * r ^ (2 - 2 * s)) *
        ∫⁻ z, A z ^ (2 : ℝ) := by
    simpa only [B, mul_assoc] using
      h.lintegral_lintegral_relative_min_mul_le hd hs hr (fun z => A z ^ (2 : ℝ))
  gcongr

/-- The normalized relative moment pairing in (L²) norm form. The
scale factor is the same for each point of the collision segment. -/
private theorem lintegral_relative_min_comp_lineMap_postVel_mul_le_eLpNorm
    {κ ι : ℝ} (hκ : κ ∈ Icc 0 1)
    {A f g H : Vel d → ℝ≥0∞} (hA : Measurable A) (hf : Measurable f)
    (hg : Measurable g) (hH : Continuous H) :
    ∫⁻ vs : Vel d, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
        min (‖postVelStar (v - vs) 0 σ‖ ^ 2) (r ^ 2)) * ENNReal.ofReal (‖v - vs‖ ^ (-2 * s)) *
        ((A (v - vs) * f (lineMap v (postVel v vs σ) ι)) *
          (g vs * H (lineMap v (postVel v vs σ) κ))) ∂sphereMeasure d ≤
      relativePairingConst d s C * ENNReal.ofReal (r ^ (2 - 2 * s)) *
        (eLpNorm A 2 volume * eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm H 2 volume) := by
  have hC := angularMomentConst_nonneg (d := d) hs
  have he : ENNReal.ofReal ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst d s *
      r ^ (2 - 2 * s)) =
      ENNReal.ofReal ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst d s) *
        ENNReal.ofReal (r ^ (2 - 2 * s)) := ENNReal.ofReal_mul (by positivity)
  refine (lintegral_relative_min_comp_lineMap_postVel_mul_le h hforward hd hs₀ hs hr hκ
    hA hf hg hH).trans_eq ?_
  rw [ENNReal.ofReal_mul hC, he]
  have hnorm (F : Vel d → ℝ≥0∞) (hF : Measurable F) : eLpNorm F 2 volume =
      (∫⁻ z, F z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hF.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, eNorm_eq_self]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    hnorm A hA, hnorm f hf, hnorm g hg, hnorm H hH.measurable, relativePairingConst]
  let R := ENNReal.ofReal (r ^ (2 - 2 * s))
  have hR : R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) = R := by
    rw [← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
    norm_num
  dsimp only [R] at hR
  nth_rw 3 [← hR]
  ac_rfl

/-- The physical relative-profile pairing for the weighted near and far
estimates. This places the full kinetic factor in the integral and its
`|z|^(2s)` moment in the (L²) norm. -/
theorem HasAngularTailBound.lintegral_physical_relative_min_comp_lineMap_postVel_mul_le
    {κ ι : ℝ} (hκ : κ ∈ Icc 0 1)
    {Φ f g H : Vel d → ℝ≥0∞} (hΦ : Measurable Φ) (hf : Measurable f)
    (hg : Measurable g) (hH : Continuous H) :
    ∫⁻ vs : Vel d, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
        min (‖postVel v vs σ - v‖ ^ 2) (r ^ 2)) *
        ((Φ (v - vs) * f (lineMap v (postVel v vs σ) ι)) *
          (g vs * H (lineMap v (postVel v vs σ) κ))) ∂sphereMeasure d ≤
      relativePairingConst d s C * ENNReal.ofReal (r ^ (2 - 2 * s)) *
        (eLpNorm (fun z => ENNReal.ofReal (‖z‖ ^ (2 * s)) * Φ z) 2 volume *
          eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm H 2 volume) := by
  let A (z : Vel d) := ENNReal.ofReal (‖z‖ ^ (2 * s)) * Φ z
  have hA : Measurable A := ((measurable_norm.pow_const (2 * s)).ennreal_ofReal).mul hΦ
  refine le_trans ?_ (lintegral_relative_min_comp_lineMap_postVel_mul_le_eLpNorm
    h hforward hd hs₀ hs hr (ι := ι) hκ hA hf hg hH)
  refine lintegral_mono fun vs => lintegral_mono fun v => lintegral_mono fun σ => ?_
  rw [show ‖postVel v vs σ - v‖ = ‖postVelStar (v - vs) 0 σ‖ by
    rw [postVel_sub_self_eq_neg, norm_neg]]
  by_cases hz : v - vs = 0
  · rw [hz]
    simp [postVelStar, min_eq_left (sq_nonneg r)]
  · -- Insert `|z|^{-2s} |z|^{2s} = 1` and move `|z|^{2s}` onto the kinetic profile.
    have ht : 0 < ‖v - vs‖ := norm_pos_iff.mpr hz
    have he : ENNReal.ofReal (‖v - vs‖ ^ (-2 * s)) *
        ENNReal.ofReal (‖v - vs‖ ^ (2 * s)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht,
        show -2 * s + 2 * s = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    refine le_of_eq ?_
    calc
      _ = ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
          min (‖postVelStar (v - vs) 0 σ‖ ^ 2) (r ^ 2)) *
          ((ENNReal.ofReal (‖v - vs‖ ^ (-2 * s)) * ENNReal.ofReal (‖v - vs‖ ^ (2 * s))) *
            ((Φ (v - vs) * f (lineMap v (postVel v vs σ) ι)) *
              (g vs * H (lineMap v (postVel v vs σ) κ)))) := by rw [he, one_mul]
      _ = _ := by ac_rfl

/-- The physical relative-profile estimate averaged along the segment.
It bounds the singular low-block Hessian remainder in He, Lemma 2.1. -/
theorem HasAngularTailBound.lintegral_physical_relative_min_average_postVel_mul_le
    {ι : ℝ} (κ : ℝ → ℝ) (hκ : Continuous κ)
    (hκI : MapsTo κ (Icc 0 1) (Icc 0 1)) {Φ f g H : Vel d → ℝ≥0∞}
    (hΦ : Measurable Φ) (hf : Measurable f)
    (hg : Measurable g) (hH : Continuous H) :
    ∫⁻ vs : Vel d, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      (∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
          min (‖postVel v vs σ - v‖ ^ 2) (r ^ 2)) *
          ((Φ (v - vs) * f (lineMap v (postVel v vs σ) ι)) *
            (g vs * H (lineMap v (postVel v vs σ) (κ t))))) ∂sphereMeasure d ≤
      relativePairingConst d s C * ENNReal.ofReal (r ^ (2 - 2 * s)) *
        (eLpNorm (fun z => ENNReal.ofReal (‖z‖ ^ (2 * s)) * Φ z) 2 volume *
          eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm H 2 volume) := by
  let S := sphere (0 : Vel d) 1
  let X := Vel d × Vel d × S
  let μ : Measure X := volume.prod (volume.prod (sphereMeasure d))
  let τ := (volume : Measure ℝ).restrict (Icc 0 1)
  let z (x : X) := x.2.1 - x.1
  let p (x : X) := postVel x.2.1 x.1 x.2.2
  let J (t : ℝ) (x : X) :=
    ENNReal.ofReal (K.ang (⟪z x, (x.2.2 : Vel d)⟫ / ‖z x‖) *
      min (‖p x - x.2.1‖ ^ 2) (r ^ 2)) *
      ((Φ (z x) * f (lineMap x.2.1 (p x) ι)) * (g x.1 * H (lineMap x.2.1 (p x) (κ t))))
  have hJ : Measurable (Function.uncurry J) := by
    have hz : Measurable z := measurable_snd.fst.sub measurable_fst
    have hp : Continuous p := by unfold p postVel; fun_prop
    let v : X → Vel d := fun x => x.2.1
    have hv : Continuous v := continuous_fst.comp continuous_snd
    let Y (y : ℝ × X) := lineMap (v y.2) (p y.2) y.1
    have hline : Continuous Y := by
      unfold Y
      rw [show (fun y : ℝ × X => lineMap (v y.2) (p y.2) y.1) =
        fun y => y.1 • (p y.2 - v y.2) + v y.2 by
          funext y
          exact lineMap_apply_module' (v y.2) (p y.2) y.1]
      exact (continuous_fst.smul ((hp.comp continuous_snd).sub
        (hv.comp continuous_snd))).add (hv.comp continuous_snd)
    have hι : Measurable (fun x : X => (ι, x)) := measurable_const.prodMk measurable_id
    have hfix : Measurable (fun x : X => lineMap (v x) (p x) ι) := by
      change Measurable (Y ∘ (fun x : X => (ι, x)))
      exact hline.measurable.comp hι
    have hK : Measurable (fun x : X => K.ang (⟪z x, (x.2.2 : Vel d)⟫ / ‖z x‖)) :=
      h.measurable_ang.comp (by unfold z; fun_prop)
    let B (x : X) := ENNReal.ofReal (K.ang (⟪z x, (x.2.2 : Vel d)⟫ / ‖z x‖) *
      min (‖p x - x.2.1‖ ^ 2) (r ^ 2))
    have hB : Measurable B := (hK.mul (((hp.measurable.sub measurable_snd.fst).norm.pow_const
      (2 : ℕ)).min measurable_const)).ennreal_ofReal
    have hf' : Measurable (fun x : X => Φ (z x) * f (lineMap x.2.1 (p x) ι)) :=
      (hΦ.comp hz).mul (hf.comp hfix)
    have hg' : Measurable (fun y : ℝ × X => g y.2.1) :=
      (hg.comp measurable_fst).comp measurable_snd
    have hcomp : Measurable (fun y : ℝ × X => (κ y.1, y.2)) :=
      (hκ.measurable.comp measurable_fst).prodMk measurable_snd
    exact (hB.comp measurable_snd).mul
      ((hf'.comp measurable_snd).mul
        (hg'.mul (hH.measurable.comp (hline.measurable.comp hcomp))))
  have hcollapse (F : X → ℝ≥0∞) (hF : Measurable F) :
      ∫⁻ x, F x ∂μ = ∫⁻ vs, ∫⁻ v, ∫⁻ σ, F (vs, v, σ) ∂sphereMeasure d := by
    refine (lintegral_prod F hF.aemeasurable).trans (lintegral_congr fun vs => ?_)
    exact lintegral_prod _ (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [← hcollapse (fun x => ∫⁻ t, J t x ∂τ)
    ((measurable_swap_iff.mpr hJ).lintegral_prod_right' (ν := τ))]
  rw [← lintegral_lintegral_swap hJ.aemeasurable]
  let B := relativePairingConst d s C * ENNReal.ofReal (r ^ (2 - 2 * s)) *
    (eLpNorm (fun z => ENNReal.ofReal (‖z‖ ^ (2 * s)) * Φ z) 2 volume *
      eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm H 2 volume)
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (∫⁻ x, J t x ∂μ) ≤ B := by
    have harg : Measurable (fun x : X => (t, x)) := measurable_const.prodMk measurable_id
    have hJt : Measurable (J t) := by
      change Measurable (Function.uncurry J ∘ fun x : X => (t, x))
      exact hJ.comp harg
    rw [hcollapse (J t) hJt]
    exact h.lintegral_physical_relative_min_comp_lineMap_postVel_mul_le
      hforward hd hs₀ hs hr (hκI ht) hΦ hf hg hH
  change (∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ x, J t x ∂μ) ≤ B
  calc
    _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, B := setLIntegral_mono' measurableSet_Icc hpoint
    _ = B := by simp [Real.volume_Icc]

/-- The far physical difference bound with the other factor evaluated
at any parameter on the collision line. This covers both He, Lemma 2.1 and
the far term (E_2) of Lemma 2.2. -/
theorem HasAngularTailBound.lintegral_large_physical_difference_mul_comp_lineMap_le
    {Φ g H : Vel d → ℝ} {T : Vel d → ℂ} (hΦ : Measurable Φ)
    (hg : Measurable g) (hH : Continuous H) (hT : Measurable T)
    (ι : ℝ) :
    ∫⁻ vs : Vel d, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      (if r < ‖postVel v vs σ - v‖ then
        ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) else 0) *
        (‖Φ (v - vs)‖ₑ * ‖T (lineMap v (postVel v vs σ) ι)‖ₑ *
          (‖g vs‖ₑ * ‖H v - H (postVel v vs σ)‖ₑ)) ∂sphereMeasure d ≤
      2 * relativePairingConst d s C * ENNReal.ofReal (r ^ (-2 * s)) *
        (eLpNorm (fun z => ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖Φ z‖ₑ) 2 volume *
          eLpNorm T 2 volume * eLpNorm g 2 volume * eLpNorm H 2 volume) := by
  let A (z : Vel d) := ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖Φ z‖ₑ
  let S := sphere (0 : Vel d) 1
  let X := Vel d × Vel d × S
  let μ : Measure X := volume.prod (volume.prod (sphereMeasure d))
  let u (x : X) := postVel x.2.1 x.1 x.2.2
  let z (x : X) := x.2.1 - x.1
  let b (x : X) := K.ang (⟪z x, (x.2.2 : Vel d)⟫ / ‖z x‖)
  let w (x : X) := lineMap x.2.1 (u x) ι
  let W (x : X) := ENNReal.ofReal (b x * min (‖u x - x.2.1‖ ^ 2) (r ^ 2)) *
    (‖Φ (z x)‖ₑ * ‖T (w x)‖ₑ * ‖g x.1‖ₑ)
  let U (x : X) := W x * ‖H x.2.1‖ₑ
  let V (x : X) := W x * ‖H (u x)‖ₑ
  have hu : Continuous u := by unfold u postVel; fun_prop
  have hw : Continuous w := by
    simp only [w, lineMap_apply_module']
    fun_prop
  have hz : Measurable z := measurable_snd.fst.sub measurable_fst
  have hb : Measurable b := h.measurable_ang.comp (by unfold z; fun_prop)
  have hW : Measurable W := by
    exact (hb.mul (((hu.measurable.sub measurable_snd.fst).norm.pow_const (2 : ℕ)).min
      measurable_const)).ennreal_ofReal.mul
      (((hΦ.comp hz).enorm.mul (hT.comp hw.measurable).enorm).mul
        (hg.comp measurable_fst).enorm)
  have hU : Measurable U := hW.mul (hH.measurable.comp measurable_snd.fst).enorm
  have hV : Measurable V := hW.mul (hH.measurable.comp hu.measurable).enorm
  have hcollapse (P : X → ℝ≥0∞) (hP : Measurable P) :
      ∫⁻ x, P x ∂μ = ∫⁻ vs, ∫⁻ v, ∫⁻ σ, P (vs, v, σ) ∂sphereMeasure d := by
    refine (lintegral_prod P hP.aemeasurable).trans (lintegral_congr fun vs => ?_)
    exact lintegral_prod _ (hP.comp (measurable_const.prodMk measurable_id)).aemeasurable
  let R := ENNReal.ofReal ((r ^ 2)⁻¹)
  let B := relativePairingConst d s C * ENNReal.ofReal (r ^ (2 - 2 * s)) *
    (eLpNorm A 2 volume * eLpNorm T 2 volume * eLpNorm g 2 volume * eLpNorm H 2 volume)
  have hUle : (∫⁻ x, U x ∂μ) ≤ B := by
    rw [hcollapse U hU]
    have h := h.lintegral_physical_relative_min_comp_lineMap_postVel_mul_le
      hforward hd hs₀ hs hr (ι := ι) (κ := 0) (by simp)
      hΦ.enorm hT.enorm hg.enorm hH.enorm
    simpa only [U, W, w, u, z, b, B, lineMap_apply_zero, lineMap_apply_one,
      eLpNorm_eNorm T hT.aestronglyMeasurable, eLpNorm_eNorm g hg.aestronglyMeasurable,
      eLpNorm_eNorm H hH.aestronglyMeasurable, mul_assoc] using h
  have hVle : (∫⁻ x, V x ∂μ) ≤ B := by
    rw [hcollapse V hV]
    have h := h.lintegral_physical_relative_min_comp_lineMap_postVel_mul_le
      hforward hd hs₀ hs hr (ι := ι) (κ := 1) (by simp)
      hΦ.enorm hT.enorm hg.enorm hH.enorm
    simpa only [V, W, w, u, z, b, B, lineMap_apply_one,
      eLpNorm_eNorm T hT.aestronglyMeasurable, eLpNorm_eNorm g hg.aestronglyMeasurable,
      eLpNorm_eNorm H hH.aestronglyMeasurable, mul_assoc] using h
  calc
    _ ≤ ∫⁻ vs, ∫⁻ v, ∫⁻ σ, R * (U (vs, v, σ) + V (vs, v, σ)) ∂sphereMeasure d := by
      refine lintegral_mono fun vs => lintegral_mono fun v => lintegral_mono fun σ => ?_
      let x : X := (vs, v, σ)
      by_cases hfar : r < ‖u x - v‖
      · have hsq : r ^ 2 ≤ ‖u x - v‖ ^ 2 := pow_le_pow_left₀ hr.le hfar.le _
        change (if r < ‖u x - v‖ then ENNReal.ofReal (b x) else 0) * _ ≤ _
        rw [if_pos hfar]
        have hR : R * ENNReal.ofReal (b x * r ^ 2) = ENNReal.ofReal (b x) := by
          dsimp only [R]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        calc
          _ ≤ ENNReal.ofReal (b x) *
              ((‖Φ (z x)‖ₑ * ‖T (w x)‖ₑ) * (‖g vs‖ₑ * (‖H v‖ₑ + ‖H (u x)‖ₑ))) := by
            gcongr
            exact enorm_sub_le
          _ = R * (U x + V x) := by
            rw [← hR]
            dsimp only [U, V, W]
            rw [min_eq_right hsq, ← mul_add]
            dsimp only [x]
            ac_rfl
      · change (if r < ‖u x - v‖ then _ else 0) * _ ≤ _
        simp [hfar]
    _ = R * ((∫⁻ x, U x ∂μ) + ∫⁻ x, V x ∂μ) := by
      have hUV : Measurable (fun x => U x + V x) := hU.add hV
      rw [← hcollapse (fun x => R * (U x + V x)) (measurable_const.mul hUV),
        lintegral_const_mul _ hUV, lintegral_add_left hU]
    _ ≤ R * (B + B) := mul_le_mul' (le_refl _) (add_le_add hUle hVle)
    _ = _ := by
      have he : R * ENNReal.ofReal (r ^ (2 - 2 * s)) = ENNReal.ofReal (r ^ (-2 * s)) := by
        dsimp only [R]
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_neg hr.le,
          ← Real.rpow_add hr]
        congr 2
        ring
      dsimp only [B, A]
      rw [← two_mul, ← he]
      ac_rfl

/-- Far part of the singular input difference. The two endpoint terms
are controlled with the same weighted kinetic norm. -/
theorem HasAngularTailBound.lintegral_large_physical_inputDifference_le
    {Φ g H : Vel d → ℝ} {T : Vel d → ℂ} (hΦ : Measurable Φ)
    (hg : Measurable g) (hH : Continuous H) (hT : Measurable T) :
    ∫⁻ vs : Vel d, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      (if r < ‖postVel v vs σ - v‖ then
        ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) else 0) *
        (‖Φ (v - vs)‖ₑ * ‖T (postVel v vs σ)‖ₑ *
          (‖g vs‖ₑ * ‖H v - H (postVel v vs σ)‖ₑ)) ∂sphereMeasure d ≤
      2 * relativePairingConst d s C * ENNReal.ofReal (r ^ (-2 * s)) *
        (eLpNorm (fun z => ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖Φ z‖ₑ) 2 volume *
          eLpNorm T 2 volume * eLpNorm g 2 volume * eLpNorm H 2 volume) := by
  simpa only [lineMap_apply_one] using
    h.lintegral_large_physical_difference_mul_comp_lineMap_le
      hforward hd hs₀ hs hr hΦ hg hH hT 1

end SingularPairing

end KineticTheory.Boltzmann.NonCutoff
