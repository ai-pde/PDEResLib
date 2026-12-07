import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.KineticWeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.AngularWeightMoment
import
  PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.KineticRegularization

/-! # The kinetic-weight reduction in AMSY Appendix B -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

variable {d : ℕ}
/-- The unit sphere centered at the origin of `Vel d`. -/
local notation "S" => sphere (0 : Vel d) 1
/-- Local notation for `(Vel d × Vel d) × S`. -/
local notation "Z" => (Vel d × Vel d) × S

/-- The hard-potential energy is controlled by two Maxwell-molecule energies and the
weighted (L²) error. This is the kinetic-weight reduction in the proof of Lemma B.2. -/
theorem collisionDifferenceEnergyWith_power_le_maxwellian_parts
    {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs : s < 1) (hf : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2)
    {F g : Vel d → ℝ} (hF : Measurable F) (hF₀ : ∀ v, 0 ≤ F v) (hg : Measurable g) :
    let J := K.regularizedPower 0
    let u (v : Vel d) := bracket v ^ (γ / 2) * g v
    collisionDifferenceEnergyWith K F g ≤ ENNReal.ofReal (2 * 4 ^ γ) *
      (collisionDifferenceEnergyWith J F u +
        collisionDifferenceEnergyWith J (fun w => bracket w ^ γ * F w) g +
        (ENNReal.ofReal ((5 * (γ / 2)) ^ 2) *
          (C * ENNReal.ofReal (angularMomentConst d s))) *
            (∫⁻ w, ENNReal.ofReal (bracket w ^ 2 * F w)) *
            (∫⁻ v, ENNReal.ofReal (u v ^ 2))) := by
  intro J u
  let ν : Measure Z := (volume.prod volume).prod (sphereMeasure d)
  let z (x : Z) : Vel d := x.1.1 - x.1.2
  let W (x : Z) : ℝ := K.ang (⟪z x, (x.2 : Vel d)⟫ / ‖z x‖)
  let p (x : Z) : Vel d := postVel x.1.1 x.1.2 x.2
  let D (R : CollisionKernel d) (B f : Vel d → ℝ) (x : Z) : ℝ≥0∞ :=
    ENNReal.ofReal (R.B (z x) x.2 * B x.1.2 * (f (p x) - f x.1.1) ^ 2)
  let E (x : Z) : ℝ≥0∞ := if z x = 0 then 0 else
    ENNReal.ofReal (W x * F x.1.2 * (5 * (γ / 2)) ^ 2 * (u x.1.1) ^ 2 *
      bracket x.1.2 ^ 2 * Real.sin (deviationAngle (z x) x.2 / 2) ^ 2)
  have hkJ : Measurable J.kin := by
    have hJk : J.kin = fun _ => 1 := by funext r; simp [J, CollisionKernel.regularizedPower]
    rw [hJk]
    exact measurable_const
  have hJ (x : Z) : J.B (z x) x.2 = W x := by
    simp [J, CollisionKernel.regularizedPower, CollisionKernel.B, W]
  have hJb : Measurable J.ang := h.measurable_ang
  have hz : Measurable z := measurable_fst.comp measurable_fst |>.sub
    (measurable_snd.comp measurable_fst)
  have hσ : Measurable (fun x : Z => (x.2 : Vel d)) :=
    measurable_subtype_coe.comp measurable_snd
  have hp : Measurable p := by unfold p postVel; fun_prop
  have hu : Measurable u := (continuous_bracket_rpow _).measurable.mul hg
  have hWg : Measurable (fun w => bracket w ^ γ * F w) :=
    (continuous_bracket_rpow γ).measurable.mul hF
  have hD (R : CollisionKernel d) (hRk : Measurable R.kin) (hRb : Measurable R.ang)
      {B f : Vel d → ℝ} (hB : Measurable B) (hf' : Measurable f) :
      Measurable (D R B f) :=
    (((R.measurable_B_comp hRk hRb hz hσ).mul
      (hB.comp (measurable_snd.comp measurable_fst))).mul
        (((hf'.comp hp).sub (hf'.comp (measurable_fst.comp measurable_fst))).pow_const _)
      ).ennreal_ofReal
  have hform (R : CollisionKernel d) (hRk : Measurable R.kin) (hRb : Measurable R.ang)
      {B f : Vel d → ℝ} (hB : Measurable B) (hf' : Measurable f) :
      collisionDifferenceEnergyWith R B f = ∫⁻ x, D R B f x ∂ν := by
    let A (x : Z) := ENNReal.ofReal (R.B (z x) x.2)
    let G (x : Z) := ENNReal.ofReal (B x.1.2 * (f (p x) - f x.1.1) ^ 2)
    have hA : Measurable A := (R.measurable_B_comp hRk hRb hz hσ).ennreal_ofReal
    have hG : Measurable G := ((hB.comp (measurable_snd.comp measurable_fst)).mul
      (((hf'.comp hp).sub (hf'.comp (measurable_fst.comp measurable_fst))).pow_const _)
      ).ennreal_ofReal
    change (∫⁻ x, G x ∂ν.withDensity A) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hA hG]
    refine lintegral_congr fun x => ?_
    change ENNReal.ofReal (R.B (z x) x.2) *
      ENNReal.ofReal (B x.1.2 * (f (p x) - f x.1.1) ^ 2) = _
    rw [← ENNReal.ofReal_mul (R.B_nonneg _ _)]
    simp only [D, mul_assoc]
  have hpoint (x : Z) : D K F g x ≤ ENNReal.ofReal (2 * 4 ^ γ) *
      (D J F u x + D J (fun w => bracket w ^ γ * F w) g x + E x) := by
    by_cases hz0 : z x = 0
    · have hpre : x.1.1 = x.1.2 := sub_eq_zero.mp hz0
      have hep : p x = x.1.1 := by
        apply sub_eq_zero.mp
        dsimp only [p]
        rw [postVel_sub_self, show x.1.1 - x.1.2 = 0 from hz0]
        simp
      simp [D, hep]
    by_cases hforward : 0 ≤ ⟪z x, (x.2 : Vel d)⟫
    · let θ := deviationAngle (z x) x.2
      let c := 2 * (4 : ℝ) ^ γ
      let A := (u (p x) - u x.1.1) ^ 2
      let B := bracket x.1.2 ^ γ * (g (p x) - g x.1.1) ^ 2
      let U := (5 * (γ / 2)) ^ 2 * (u x.1.1) ^ 2 * bracket x.1.2 ^ 2 * Real.sin (θ / 2) ^ 2
      have hW₀ : 0 ≤ W x := K.ang_nonneg _
      have hWF := mul_nonneg hW₀ (hF₀ x.1.2)
      have hreal : ‖z x‖ ^ γ * (g (p x) - g x.1.1) ^ 2 ≤ c * (A + B + U) :=
        kinetic_mul_difference_sq_le (norm_eq_of_mem_sphere x.2) hforward hγ hγ₂ g
      have hKx : K.B (z x) x.2 = ‖z x‖ ^ γ * W x := by
        simp only [CollisionKernel.B, W, hkin _ (norm_pos_iff.mpr hz0)]
      have hA : D J F u x = ENNReal.ofReal (W x * F x.1.2 * A) := by simp [D, hJ, A]
      have hB : D J (fun w => bracket w ^ γ * F w) g x =
          ENNReal.ofReal (W x * F x.1.2 * B) := by
        simp only [D, hJ, B]
        congr 1
        ring
      have hU : E x = ENNReal.ofReal (W x * F x.1.2 * U) := by
        simp only [E, if_neg hz0, U, θ]
        congr 1
        ring
      have hA₀ : 0 ≤ A := sq_nonneg _
      have hB₀ : 0 ≤ B := mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _)
      have hU₀ : 0 ≤ U := by dsimp [U]; positivity
      rw [hA, hB, hU, ← ENNReal.ofReal_add (mul_nonneg hWF hA₀) (mul_nonneg hWF hB₀),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hWF hA₀) (mul_nonneg hWF hB₀))
          (mul_nonneg hWF hU₀), ← ENNReal.ofReal_mul (by positivity : 0 ≤ c)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hKx]
      exact (show ‖z x‖ ^ γ * W x * F x.1.2 * (g (p x) - g x.1.1) ^ 2 ≤ _ from by
        calc
          _ = (W x * F x.1.2) * (‖z x‖ ^ γ * (g (p x) - g x.1.1) ^ 2) := by ring
          _ ≤ (W x * F x.1.2) * (c * (A + B + U)) := mul_le_mul_of_nonneg_left hreal hWF
          _ = _ := by ring)
    · have hzero : W x = 0 := hf.ang_div_norm_eq_zero_of_inner_neg
        (norm_eq_of_mem_sphere x.2) (lt_of_not_ge hforward)
      have hK0 : K.B (z x) x.2 = 0 := mul_eq_zero_of_right _ hzero
      simp [D, hK0]
  -- The two main terms use the same density formula as the original energy.
  rw [hform K hk h.measurable_ang hF hg, hform J hkJ hJb hF hu, hform J hkJ hJb hWg hg]
  refine (lintegral_mono hpoint).trans ?_
  have hsum : Measurable (fun x : Z => D J F u x + D J (fun w => bracket w ^ γ * F w) g x) :=
    (hD J hkJ hJb hF hu).add (hD J hkJ hJb hWg hg)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hsum,
    lintegral_add_left (hD J hkJ hJb hF hu)]
  apply mul_le_mul_right
  apply add_le_add_right
  -- The remainder separates into the two velocity moments after angular integration.
  let A (v w : Vel d) := ENNReal.ofReal (bracket w ^ 2 * F w) * ENNReal.ofReal (u v ^ 2)
  let B := ENNReal.ofReal ((5 * (γ / 2)) ^ 2)
  let M := (C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst d s)
  have hB : B ≠ ⊤ := ENNReal.ofReal_ne_top
  have hM : M ≠ ⊤ := by unfold M; finiteness
  have hE : Measurable E := by
    unfold E
    apply Measurable.ite (measurableSet_eq_fun hz measurable_const) measurable_const
    have hangle : Measurable (fun x : Z => ⟪z x, (x.2 : Vel d)⟫ / ‖z x‖) :=
      (hz.inner hσ).div hz.norm
    have hW : Measurable W := h.measurable_ang.comp hangle
    have hθ : Measurable (fun x : Z => deviationAngle (z x) x.2) :=
      Real.continuous_arccos.measurable.comp hangle
    have hv' : Measurable (fun x : Z => x.1.1) := measurable_fst.comp measurable_fst
    have hw : Measurable (fun x : Z => x.1.2) := measurable_snd.comp measurable_fst
    have hpw : Measurable (fun x : Z => bracket x.1.2 ^ (2 : ℕ)) :=
      (continuous_bracket.pow 2).measurable.comp hw
    have hC : Measurable (fun _ : Z => (5 * (γ / 2)) ^ (2 : ℕ)) := measurable_const
    exact (((((hW.mul (hF.comp hw)).mul hC).mul
      ((hu.comp hv').pow_const (2 : ℕ))).mul hpw).mul
      ((Real.continuous_sin.measurable.comp (hθ.div_const 2)).pow_const (2 : ℕ))).ennreal_ofReal
  have hm : Measurable (fun w : Vel d => ENNReal.ofReal (bracket w ^ 2 * F w)) :=
    ((continuous_bracket.pow 2).measurable.mul hF).ennreal_ofReal
  have hA : Measurable (fun x : Vel d × Vel d => A x.1 x.2) :=
    (hm.comp measurable_snd).mul ((hu.pow_const (2 : ℕ)).ennreal_ofReal.comp measurable_fst)
  have hinner (v w : Vel d) : (∫⁻ σ : S, E ((v, w), σ) ∂sphereMeasure d) ≤ (B * M) * A v w := by
    by_cases hvw : v - w = 0
    · simp [E, z, hvw]
    let P (σ : S) := ENNReal.ofReal (K.ang (⟪v - w, (σ : Vel d)⟫ / ‖v - w‖) *
      Real.sin (deviationAngle (v - w) σ / 2) ^ 2)
    have he (σ : S) : E ((v, w), σ) = (B * A v w) * P σ := by
      simp only [E, z, hvw, if_false, B, A, P, W]
      have hw : 0 ≤ bracket w ^ 2 * F w := mul_nonneg (sq_nonneg _) (hF₀ w)
      have hc : 0 ≤ (5 * (γ / 2)) ^ 2 := sq_nonneg _
      rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul hc,
        ← ENNReal.ofReal_mul (mul_nonneg hc (mul_nonneg hw (sq_nonneg _)))]
      congr 1
      ring
    simp_rw [he]
    rw [lintegral_const_mul' _ _ (by dsimp [A]; finiteness)]
    exact (mul_le_mul_right (lintegral_ang_mul_sin_half_sq_le h hd hs _ hvw) _).trans_eq
      (by dsimp [M]; ac_rfl)
  change (∫⁻ x, E x ∂ν) ≤ _
  rw [lintegral_prod _ hE.aemeasurable]
  refine (lintegral_mono fun x : Vel d × Vel d => hinner x.1 x.2).trans ?_
  change (∫⁻ x : Vel d × Vel d, (B * M) * A x.1 x.2 ∂volume.prod volume) ≤ _
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hB hM), lintegral_prod _ hA.aemeasurable]
  simp_rw [A, lintegral_mul_const _ hm]
  rw [lintegral_const_mul _ (hu.pow_const (2 : ℕ)).ennreal_ofReal]
  exact le_of_eq (by dsimp [B, M]; ac_rfl)

end KineticTheory.Boltzmann.AMSY
