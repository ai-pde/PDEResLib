import Mathlib.Analysis.Real.Pi.Bounds
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.MaxwellianEnergyComparison
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.KineticWeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.RegularizedNonIsotropicEnergy

/-!
# Comparison across Maxwellian temperatures

AMUXY JFA (2012), equation (2.20). The uniform cutoff comparison from
the positive Fourier quadratic form passes to the first collision energy.
-/

open MeasureTheory Metric Set Filter PDEResLib ComplexConjugate
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Topology SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open NonCutoff

variable {d : ℕ}

/-- Local notation for `((Vel d × Vel d) × sphere (0 : Vel d) 1)`. -/
local notation "Z" => ((Vel d × Vel d) × sphere (0 : Vel d) 1)
/-- Local notation for `Measure.prod (Measure.prod (volume : Measure (Vel d)) volume)
(sphereMeasure d)`. -/
local notation "ν" =>
  Measure.prod (Measure.prod (volume : Measure (Vel d)) volume) (sphereMeasure d)

/-- Assume `K.kin` is measurable, `K.ang` is measurable, `f` is measurable, and `g` is measurable.
Then `collisionDifferenceEnergyWith K f g` is the integral `∫⁻ x : Z, ENNReal.ofReal (K.B (x.1.1 -
x.1.2) x.2 * f x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) ∂ν`. -/
private theorem collisionDifferenceEnergyWith_eq_lintegral_mul
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    {f g : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    collisionDifferenceEnergyWith K f g =
      ∫⁻ x : Z, ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2 * f x.1.2 *
        (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) ∂ν := by
  let W (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  let F (x : Z) := ENNReal.ofReal (f x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
  have hW : Measurable W :=
    (K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hF : Measurable F := by unfold F; fun_prop
  change (∫⁻ x : Z, F x ∂(ν).withDensity W) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hF]
  apply lintegral_congr
  intro x
  dsimp only [Pi.mul_apply, W, F]
  rw [← ENNReal.ofReal_mul (K.B_nonneg _ _), mul_assoc]

/-- Angular truncation decreases a collision-difference energy with nonnegative background. -/
theorem collisionDifferenceEnergyWith_angularTruncation_le
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    {f g : Vel d → ℝ} (hf : Measurable f) (hf₀ : ∀ v, 0 ≤ f v) (hg : Measurable g)
    (ε : ℝ) :
    collisionDifferenceEnergyWith (K.angularTruncation ε) f g ≤
      collisionDifferenceEnergyWith K f g := by
  rw [collisionDifferenceEnergyWith_eq_lintegral_mul K hk hb hf hg,
    collisionDifferenceEnergyWith_eq_lintegral_mul (K.angularTruncation ε) hk
      (K.measurable_angularTruncation_ang hb ε) hf hg]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (hf₀ _)
  unfold CollisionKernel.B
  exact mul_le_mul_of_nonneg_left (K.angularTruncation_ang_le _ _) (K.kin_nonneg _)

/-- For a cutoff kernel and an integrable background with the stated moments, the weighted squared
collision difference is integrable. -/
private theorem integrable_cutoff_collisionDifference_sq_of_integrable_background
    (hd : 2 ≤ d) {K : CollisionKernel d} (hb : Measurable K.ang)
    (hfwd : ∀ t < 0, K.ang t = 0) (hk : ∀ r, K.kin r = 1)
    {ε : ℝ} (hε : 0 ≤ ε) {M g : Vel d → ℝ} (hMi : Integrable M)
    (hMm : Measurable M) (hM₀ : ∀ v, 0 ≤ M v) (hg : Measurable g)
    (hgi : Integrable (fun v => g v ^ 2))
    (hG : IntegrableOn (cancellationGain d (fun _ t => K.ang t) 0) (Ioc ε (Real.pi / 2)))
    (hL : IntegrableOn (cancellationLoss d (fun _ t => K.ang t) 0) (Ioc ε (Real.pi / 2))) :
    Integrable (fun x : Z => (K.angularTruncation ε).B (x.1.1 - x.1.2) x.2 *
      M x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) ν := by
  let A (x : Z) := (K.angularTruncation ε).B (x.1.1 - x.1.2) x.2 * M x.1.2
  have ha (x : Z) : 0 ≤ A x :=
    mul_nonneg ((K.angularTruncation ε).B_nonneg _ _) (hM₀ _)
  obtain ⟨hpost, hpre, _, _⟩ := integrable_and_integral_maxwellian_gain_loss
    hd hb K.ang_nonneg hfwd hε hMi
    (hg.pow_const 2) hgi hG hL
  have hi : Integrable (fun x : Z => A x * g (postVel x.1.1 x.1.2 x.2) ^ 2) ν := by
    simpa only [A, CollisionKernel.B, CollisionKernel.angularTruncation, hk, one_mul,
      angularTruncation] using hpost
  have hj : Integrable (fun x : Z => A x * g x.1.1 ^ 2) ν := by
    simpa only [A, CollisionKernel.B, CollisionKernel.angularTruncation, hk, one_mul,
      angularTruncation] using hpre
  have hkm : Measurable K.kin := by
    rw [show K.kin = fun _ => 1 from funext hk]
    exact measurable_const
  have hA : Measurable A := ((K.angularTruncation ε).measurable_B_comp hkm
    (K.measurable_angularTruncation_ang hb ε) (by fun_prop) (by fun_prop)).mul
    (hMm.comp (by fun_prop))
  refine ((hi.add hj).const_mul 2).mono' (hA.mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  change ‖A x * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2‖ ≤
    2 * (A x * g (postVel x.1.1 x.1.2 x.2) ^ 2 + A x * g x.1.1 ^ 2)
  rw [Real.norm_of_nonneg (mul_nonneg (ha x) (sq_nonneg _)), ← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (ha x)
  nlinarith [sq_nonneg (g (postVel x.1.1 x.1.2 x.2) + g x.1.1)]

/-- The cutoff collision difference squared is integrable against the prescribed Maxwellian
background. -/
private theorem integrable_maxwellian_collisionDifference_sq
    (hd : 2 ≤ d) {K : CollisionKernel d} (hb : Measurable K.ang)
    (hfwd : ∀ t < 0, K.ang t = 0) (hk : ∀ r, K.kin r = 1)
    {ε : ℝ} (hε : 0 ≤ ε) {θ : ℝ} (hθ : 0 < θ)
    {g : Vel d → ℝ} (hg : Measurable g) (hgi : Integrable (fun v => g v ^ 2))
    (hG : IntegrableOn (cancellationGain d (fun _ t => K.ang t) 0) (Ioc ε (Real.pi / 2)))
    (hL : IntegrableOn (cancellationLoss d (fun _ t => K.ang t) 0) (Ioc ε (Real.pi / 2))) :
    Integrable (fun x : Z => (K.angularTruncation ε).B (x.1.1 - x.1.2) x.2 *
      maxwellian 1 0 θ x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) ν :=
  integrable_cutoff_collisionDifference_sq_of_integrable_background hd hb hfwd hk hε
    (integrable_maxwellian hθ) continuous_maxwellian.measurable
    (maxwellian_nonneg zero_le_one hθ.le) hg hgi hG hL

/-- The Maxwell-molecule collision difference energy at angular cutoff
in terms of the Fourier transform of its normalized background. -/
theorem cutoff_collisionDifferenceEnergyWith_eq_lintegral_fourier_of_mass_one
    (hd : 2 ≤ d) {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : ∀ t < 0, K.ang t = 0)
    (hs : s < 1) (hk : ∀ r, K.kin r = 1) {ε : ℝ} (hε : ε ∈ Ioc 0 Real.pi)
    {M g : Vel d → ℝ} (hMi : Integrable M) (hMm : Measurable M) (hM₀ : ∀ w, 0 ≤ M w)
    (hmass : ∫ w, M w = 1) (hgc : Continuous g) (hgi : Integrable g)
    (hg₂ : Integrable (fun v => g v ^ 2)) (hgF : Integrable (𝓕 (fun v => (g v : ℂ)))) :
    let F := 𝓕 (fun v => (g v : ℂ))
    let H := 𝓕 (fun v => (M v : ℂ))
    collisionDifferenceEnergyWith (K.angularTruncation ε) M g =
      ∫⁻ ξ : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal ((K.angularTruncation ε).ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖) *
          (‖F ξ‖ ^ 2 + ‖F (postVel ξ 0 σ)‖ ^ 2 -
            2 * (H (postVelStar ξ 0 σ) * F (postVel ξ 0 σ) * conj (F ξ)).re))
        ∂sphereMeasure d := by
  dsimp only
  let R := K.angularTruncation ε
  have hR : Cutoff.IsGradCutoff R :=
    K.isGradCutoff_angularTruncation (h.hasFiniteMomentumTransfer hd hs) hε.1
  have hRm : Measurable R.ang := K.measurable_angularTruncation_ang h.measurable_ang ε
  have hkm : Measurable R.kin := by
    change Measurable K.kin
    rw [show K.kin = fun _ => 1 from funext hk]
    exact measurable_const
  obtain ⟨hG, hL⟩ := h.integrableOn_maxwellian_cancellationGain_loss hε
  obtain ⟨hQ, heq⟩ := integral_collisionDifference_sq_eq_fourier_of_mass_one
    hd h.measurable_ang K.ang_nonneg hfwd hε.1.le hR hk (fun _ => rfl)
    hMi hMm hM₀ hmass hgc hgi hg₂ hgF hG hL
  rw [collisionDifferenceEnergyWith_eq_lintegral_mul _ hkm hRm hMm hgc.measurable,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_cutoff_collisionDifference_sq_of_integrable_background hd h.measurable_ang
        hfwd hk hε.1.le hMi hMm hM₀ hgc.measurable hg₂ hG hL)
      (ae_of_all _ fun x => mul_nonneg (mul_nonneg (R.B_nonneg _ _) (hM₀ _)) (sq_nonneg _)),
    heq]
  let F := 𝓕 (fun v => (g v : ℂ))
  let H := 𝓕 (fun v => (M v : ℂ))
  have hH (z : Vel d) : ‖H z‖ ≤ 1 := by
    refine (FourierL2.norm_fourier_le (fun v => (M v : ℂ)) z).trans_eq ?_
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hM₀ _)] using hmass
  have hpt (x : Vel d × sphere (0 : Vel d) 1) :
      0 ≤ ‖F x.1‖ ^ 2 + ‖F (postVel x.1 0 x.2)‖ ^ 2 -
        2 * (H (postVelStar x.1 0 x.2) * F (postVel x.1 0 x.2) * conj (F x.1)).re := by
    let u := F x.1
    let v := F (postVel x.1 0 x.2)
    let z := H (postVelStar x.1 0 x.2)
    have he := Complex.re_le_norm (z * v * conj u)
    rw [norm_mul, norm_mul, Complex.norm_conj] at he
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg v) (hH (postVelStar x.1 0 x.2))) (norm_nonneg u)
    change 0 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (z * v * conj u).re
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  dsimp only at hQ ⊢
  rw [ofReal_integral_eq_lintegral_ofReal hQ
    (ae_of_all _ fun x => mul_nonneg (R.ang_nonneg _) (hpt x)),
    lintegral_prod _ hQ.aemeasurable.ennreal_ofReal]

/-- The cutoff collision difference energies for two Maxwellian widths satisfy a comparison
estimate uniform in the angular cutoff. -/
private theorem exists_cutoff_maxwellianWidth_le
    (hd : 2 ≤ d) {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : ∀ t < 0, K.ang t = 0)
    (hs : s < 1) (hk : ∀ r, K.kin r = 1) {θ θ' : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ ε ∈ Ioc 0 Real.pi, ∀ {g : Vel d → ℝ}, Continuous g →
      Integrable g → Integrable (fun v => g v ^ 2) → Integrable (𝓕 (fun v => (g v : ℂ))) →
      collisionDifferenceEnergyWith (K.angularTruncation ε) (maxwellian 1 0 θ) g ≤
        B * collisionDifferenceEnergyWith (K.angularTruncation ε) (maxwellian 1 0 θ') g := by
  obtain ⟨B, hB, hbound⟩ :=
    exists_integral_maxwellian_collisionDifference_sq_le (d := d) hθ hθ'
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, fun ε hε g hgc hgi hg₂ hgF => ?_⟩
  obtain ⟨hG, hL⟩ := h.integrableOn_maxwellian_cancellationGain_loss hε
  let R := K.angularTruncation ε
  have hR : Cutoff.IsGradCutoff R :=
    K.isGradCutoff_angularTruncation (h.hasFiniteMomentumTransfer hd hs) hε.1
  have hk' : Measurable R.kin := by
    change Measurable K.kin
    rw [show K.kin = fun _ => 1 from funext hk]
    exact measurable_const
  have hb := K.measurable_angularTruncation_ang h.measurable_ang ε
  have hform (t : ℝ) (ht : 0 < t) :
      collisionDifferenceEnergyWith R (maxwellian 1 0 t) g =
        ENNReal.ofReal (∫ x : Z, R.B (x.1.1 - x.1.2) x.2 * maxwellian 1 0 t x.1.2 *
          (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2 ∂ν) := by
    rw [collisionDifferenceEnergyWith_eq_lintegral_mul _ hk' hb
      continuous_maxwellian.measurable hgc.measurable]
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrable_maxwellian_collisionDifference_sq hd h.measurable_ang hfwd hk hε.1.le
        ht hgc.measurable hg₂ hG hL)
      (ae_of_all _ fun x => mul_nonneg (mul_nonneg (R.B_nonneg _ _)
        (maxwellian_nonneg zero_le_one ht.le _)) (sq_nonneg _))).symm
  rw [hform θ hθ, hform θ' hθ', ← ENNReal.ofReal_mul hB.le]
  exact ENNReal.ofReal_le_ofReal (hbound h.measurable_ang K.ang_nonneg hfwd hd hε.1.le
    hR hk (fun _ => rfl) hG hL hgc hgi hg₂ hgF)

/-- Assume `K.kin` is measurable, `K.ang` is measurable, `f` is measurable, and `g` is measurable.
Then `collisionDifferenceEnergyWith K f g` is bounded above by `liminf (fun n : ℕ =>
collisionDifferenceEnergyWith (K.angularTruncation ((n : ℝ) + 1)⁻¹) f g) atTop`. -/
private theorem collisionDifferenceEnergyWith_le_liminf_angularTruncation
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    {f g : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    collisionDifferenceEnergyWith K f g ≤
      liminf (fun n : ℕ => collisionDifferenceEnergyWith
        (K.angularTruncation ((n : ℝ) + 1)⁻¹) f g) atTop := by
  let ε (n : ℕ) := ((n : ℝ) + 1)⁻¹
  let F (R : CollisionKernel d) (x : Z) :=
    ENNReal.ofReal (R.B (x.1.1 - x.1.2) x.2 * f x.1.2 *
      (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
  let U (n : ℕ) := F (K.angularTruncation (ε n))
  have hm (n : ℕ) : Measurable (U n) := by
    unfold U F
    have hB := (K.angularTruncation (ε n)).measurable_B_comp hk
      (K.measurable_angularTruncation_ang hb _)
      (show Measurable (fun x : Z => x.1.1 - x.1.2) by fun_prop)
      (show Measurable (fun x : Z => (x.2 : Vel d)) by fun_prop)
    exact ((hB.mul (hf.comp (by fun_prop))).mul (by fun_prop)).ennreal_ofReal
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have heq (x : Z) : (fun n => U n x) =ᶠ[atTop] fun _ : ℕ => F K x := by
    let z := x.1.1 - x.1.2
    let t := ⟪z, (x.2 : Vel d)⟫ / ‖z‖
    by_cases hpos : 0 < Real.arccos t
    · filter_upwards [hε.eventually (eventually_lt_nhds hpos)] with n hn
      change ε n < Real.arccos
        (⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖) at hn
      simp only [U, F, CollisionKernel.B, CollisionKernel.angularTruncation, angularTruncation,
        if_pos hn]
    · have ht₁ : 1 ≤ t := Real.arccos_eq_zero.mp
        ((Real.arccos_nonneg _).antisymm' (le_of_not_gt hpos))
      have ht₂ : t ≤ 1 := (abs_le.mp (abs_inner_div_norm_le_one z
        (norm_eq_of_mem_sphere x.2))).2
      have ht : t = 1 := ht₂.antisymm ht₁
      have hz : 0 < ‖z‖ := by
        by_contra! he
        simp [t, le_antisymm he (norm_nonneg z)] at ht
      have hh : ⟪z, (x.2 : Vel d)⟫ = ‖z‖ := by
        rwa [div_eq_iff hz.ne', one_mul] at ht
      have hsq := norm_postVel_sub_self_sq x.1.1 x.1.2 (norm_eq_of_mem_sphere x.2)
      rw [show x.1.1 - x.1.2 = z from rfl, hh] at hsq
      have hs : ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2 = 0 := hsq.trans (by ring)
      have he : postVel x.1.1 x.1.2 x.2 = x.1.1 :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))
      exact Eventually.of_forall fun n => by simp [U, F, he]
  have hlim (x : Z) : liminf (fun n => U n x) atTop = F K x :=
    (tendsto_const_nhds.congr' (heq x).symm).liminf_eq
  have hEn (n : ℕ) : collisionDifferenceEnergyWith (K.angularTruncation (ε n)) f g =
      ∫⁻ x : Z, U n x ∂ν :=
    collisionDifferenceEnergyWith_eq_lintegral_mul (K.angularTruncation (ε n)) hk
      (K.measurable_angularTruncation_ang hb _) hf hg
  change _ ≤ liminf (fun n => collisionDifferenceEnergyWith (K.angularTruncation (ε n)) f g) _
  simp_rw [hEn]
  rw [collisionDifferenceEnergyWith_eq_lintegral_mul K hk hb hf hg]
  exact (le_of_eq (lintegral_congr fun x => (hlim x).symm)).trans (lintegral_liminf_le hm)

/-- A uniform upper bound for the angular truncations bounds the full
collision-difference energy. No finiteness of the full energy is needed. -/
theorem collisionDifferenceEnergyWith_le_of_angularTruncation_le
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    {f g : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) {B : ℝ≥0∞}
    (hbound : ∀ ε ∈ Ioc 0 Real.pi, collisionDifferenceEnergyWith (K.angularTruncation ε) f g ≤ B) :
    collisionDifferenceEnergyWith K f g ≤ B := by
  refine (collisionDifferenceEnergyWith_le_liminf_angularTruncation K hk hb hf hg).trans ?_
  refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n => ?_)
  have hn : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  have hnπ : ((n : ℝ) + 1)⁻¹ ≤ Real.pi := by
    exact (inv_le_one₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      |>.trans (by linarith [Real.pi_gt_three])
  exact hbound _ ⟨hn, hnπ⟩

/-- A forward kernel has an everywhere forward-supported representative,
with the same angular tail and exactly the same collision measure. -/
theorem NonCutoff.HasAngularTailBound.exists_forward_representative
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) :
    ∃ R : CollisionKernel d, R.kin = K.kin ∧ HasAngularTailBound R s C ∧
      (∀ t < 0, R.ang t = 0) ∧ (∀ t ≥ 0, R.ang t = K.ang t) ∧
      R.collisionMeasure = K.collisionMeasure := by
  let R : CollisionKernel d :=
    { K with
      ang := fun t => if t < 0 then 0 else K.ang t
      ang_nonneg := fun t => by split_ifs; exacts [le_rfl, K.ang_nonneg _] }
  have hRa : Measurable R.ang := Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const h.measurable_ang
  have hR0 (t : ℝ) (ht : t < 0) : R.ang t = 0 := if_pos ht
  have hRL (t : ℝ) : R.ang t ≤ K.ang t := by
    change (if t < 0 then 0 else K.ang t) ≤ K.ang t
    split_ifs
    · exact K.ang_nonneg _
    · exact le_rfl
  have htail : HasAngularTailBound R s C := by
    refine ⟨hRa, fun ε hε => ?_⟩
    refine (setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_).trans
      (h.lintegral_Ioc_le ε hε)
    exact mul_le_mul_of_nonneg_left (hRL _) (pow_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (hε.1.trans ht.1).le ht.2) _)
  have hM : R.collisionMeasure = K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    congr 1
    funext x
    let t := ⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖
    have ht (ht' : t < 0) : K.ang t = 0 :=
      hfwd.ang_eq_zero ⟨(abs_le.mp (abs_inner_div_norm_le_one _ (norm_eq_of_mem_sphere x.2))).1,
        ht'⟩
    simp only [CollisionKernel.B, R]
    change ENNReal.ofReal (K.kin _ * (if t < 0 then 0 else K.ang t)) =
      ENNReal.ofReal (K.kin _ * K.ang t)
    by_cases ht' : t < 0
    · rw [if_pos ht', ht ht']
    · rw [if_neg ht']
  exact ⟨R, rfl, htail, hR0, fun t ht => if_neg (not_lt.mpr ht), hM⟩

/-- AMUXY JFA (2012), (2.20), for the first collision energy. The
comparison holds directly for the energies, with no additive term. -/
theorem NonCutoff.HasAngularTailBound.exists_collisionDifferenceEnergyWith_maxwellian_le
    (hd : 2 ≤ d) {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hs : s < 1)
    (hk : ∀ r, K.kin r = 1) {θ θ' : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {g : Vel d → ℝ}, Continuous g →
      Integrable g → Integrable (fun v => g v ^ 2) → Integrable (𝓕 (fun v => (g v : ℂ))) →
      collisionDifferenceEnergyWith K (maxwellian 1 0 θ) g ≤
        B * collisionDifferenceEnergyWith K (maxwellian 1 0 θ') g := by
  obtain ⟨R, hkin, htail, hR0, _, hM⟩ := h.exists_forward_representative hfwd
  have hRa : Measurable R.ang := htail.measurable_ang
  have hkR (r : ℝ) : R.kin r = 1 := by rw [hkin, hk]
  obtain ⟨B, hB, hcut⟩ := exists_cutoff_maxwellianWidth_le hd htail hR0 hs hkR hθ hθ'
  have hk' : Measurable R.kin := by
    rw [show R.kin = fun _ => 1 from funext hkR]
    exact measurable_const
  refine ⟨B, hB, fun {g} hgc hgi hg₂ hgF => ?_⟩
  have hchange (f : Vel d → ℝ) :
      collisionDifferenceEnergyWith R f g = collisionDifferenceEnergyWith K f g := by
    simp only [collisionDifferenceEnergyWith, hM]
  rw [← hchange _, ← hchange _]
  refine collisionDifferenceEnergyWith_le_of_angularTruncation_le R hk' hRa
    continuous_maxwellian.measurable hgc.measurable fun ε hε => ?_
  exact (hcut ε hε hgc hgi hg₂ hgF).trans (mul_le_mul_right
    (collisionDifferenceEnergyWith_angularTruncation_le R hk' hRa continuous_maxwellian.measurable
      (fun w => maxwellian_nonneg zero_le_one hθ'.le w) hgc.measurable _) B)

/-- Scaling a background by a nonnegative constant scales the collision energy. -/
theorem collisionDifferenceEnergyWith_mul_const_background
    (K : CollisionKernel d) {a : ℝ} (ha : 0 ≤ a) (m g : Vel d → ℝ) :
    collisionDifferenceEnergyWith K (fun v => a * m v) g =
      ENNReal.ofReal a * collisionDifferenceEnergyWith K m g := by
  unfold collisionDifferenceEnergyWith
  simp_rw [mul_assoc, ENNReal.ofReal_mul ha, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- If `0 < ρ`, then there exists `(θ c : ℝ)` such that `θ` is positive and `c` is positive and
`collisionGaussian d ρ` is given pointwise by `fun v => c * maxwellian 1 0 θ v`. -/
private theorem exists_collisionGaussian_eq_mul_maxwellian (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (θ c : ℝ), 0 < θ ∧ 0 < c ∧
      collisionGaussian d ρ = fun v => c * maxwellian 1 0 θ v := by
  let θ := (2 * ρ)⁻¹
  let c := (2 * Real.pi) ^ (-(d : ℝ) / 2) / (2 * Real.pi * θ) ^ (-(d : ℝ) / 2)
  have hθ : 0 < θ := by unfold θ; positivity
  have hdenom : 0 < (2 * Real.pi * θ) ^ (-(d : ℝ) / 2) := by positivity
  refine ⟨θ, c, hθ, by unfold c; positivity, ?_⟩
  funext v
  rw [maxwellian_def, one_mul, sub_zero, collisionGaussian, ← mul_assoc]
  unfold c
  rw [div_mul_cancel₀ _ hdenom.ne']
  congr 2
  unfold θ
  field_simp

/-- Width comparison for the Gaussian prefactor used in the radial
comparison theorems. -/
theorem NonCutoff.HasAngularTailBound.exists_collisionDifferenceEnergyWith_gaussian_maxwell_le
    (hd : 2 ≤ d) {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hs : s < 1)
    (hk : ∀ r, K.kin r = 1) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {g : Vel d → ℝ}, Continuous g →
      Integrable g → Integrable (fun v => g v ^ 2) → Integrable (𝓕 (fun v => (g v : ℂ))) →
      collisionDifferenceEnergyWith K (collisionGaussian d ρ) g ≤
        B * collisionDifferenceEnergyWith K (collisionGaussian d ρ') g := by
  obtain ⟨θ, c, hθ, hc, he⟩ := exists_collisionGaussian_eq_mul_maxwellian d hρ
  obtain ⟨θ', c', hθ', hc', he'⟩ := exists_collisionGaussian_eq_mul_maxwellian d hρ'
  obtain ⟨B, hB, hh⟩ :=
    h.exists_collisionDifferenceEnergyWith_maxwellian_le hd hfwd hs hk hθ hθ'
  let A := ENNReal.ofReal c * B * (ENNReal.ofReal c')⁻¹
  have hc₀ : ENNReal.ofReal c' ≠ 0 := (ENNReal.ofReal_pos.mpr hc').ne'
  refine ⟨A, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
    (ENNReal.inv_ne_top.mpr hc₀), fun {g} hg hg₁ hg₂ hgF => ?_⟩
  rw [he, he', collisionDifferenceEnergyWith_mul_const_background _ hc.le,
    collisionDifferenceEnergyWith_mul_const_background _ hc'.le]
  refine (mul_le_mul_right (hh hg hg₁ hg₂ hgF) _).trans_eq ?_
  unfold A
  simp only [mul_assoc]
  rw [← mul_assoc (ENNReal.ofReal c')⁻¹, ENNReal.inv_mul_cancel hc₀ ENNReal.ofReal_ne_top,
    one_mul]

/-- Moving a bracket weight through the first collision difference shifts
the regularized kinetic power at the same Gaussian width. This is the
fixed-width first-energy comparison in AMUXY JFA (2012), §2.3. -/
theorem NonCutoff.HasAngularTailBound.exists_collisionDifferenceEnergyWith_bracket_rpow_fixed_le
    [NeZero d] {K : CollisionKernel d} {s β a ρ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hd : 2 ≤ d) (hs : s < 1) (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(Vel d, ℝ),
      collisionDifferenceEnergyWith (K.regularizedPower β) (collisionGaussian d ρ)
          (fun v => bracket v ^ a * g v) ≤
        D * (collisionDifferenceEnergyWith (K.regularizedPower (β + 2 * a))
          (collisionGaussian d ρ) g +
          ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (β + 2 * a) * g v ^ 2)) := by
  let ℓ := β / 2 + a
  have hRs : HasAngularTailBound (K.regularizedPower 0) s C :=
    ⟨h.measurable_ang, h.lintegral_Ioc_le⟩
  have hRf : IsForwardSupported (K.regularizedPower 0) := hfwd
  have hRkin (r : ℝ) : (K.regularizedPower 0).kin r = 1 := by
    change (1 + r ^ 2) ^ ((0 : ℝ) / 2) = _
    rw [zero_div, Real.rpow_zero]
  obtain ⟨A, hA, htr⟩ := h.exists_collisionDifferenceEnergyWith_bracket_rpow_le
    (β := β) (a := -β / 2) hfwd hd hs hρ
  obtain ⟨B, hB, hw⟩ := hRs.exists_collisionDifferenceEnergyWith_gaussian_maxwell_le
    hd hRf hs hRkin (ρ := ρ / 2) (ρ' := 2 * ρ) (by positivity) (by positivity)
  obtain ⟨E, hE, hreg⟩ := h.exists_collisionDifferenceEnergyWith_bracket_rpow_le
    (β := 0) (a := ℓ) hfwd hd hs (show 0 < 2 * ρ by positivity)
  have h₀ : β + 2 * (-β / 2) = 0 := by ring
  have hℓ : (0 : ℝ) + 2 * ℓ = β + 2 * a := by dsimp only [ℓ]; ring
  have hρ' : 2 * ρ / 2 = ρ := by ring
  let D := A * (B * E + 1)
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top hA
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hB hE, by simp⟩)
  refine ⟨D, hD, fun g => ?_⟩
  let w (v : Vel d) := bracket v ^ ℓ
  have hwg : w.HasTemperateGrowth := by
    unfold w
    simp_rw [bracket_rpow_eq]
    fun_prop
  let g' : 𝓢(Vel d, ℝ) := SchwartzMap.smulLeftCLM ℝ w g
  have hg' (v : Vel d) : g' v = bracket v ^ ℓ * g v :=
    SchwartzMap.smulLeftCLM_apply_apply hwg g v
  let z : 𝓢(Vel d, ℂ) := g'.postcompCLM Complex.ofRealCLM
  have hzi : Integrable (𝓕 (fun v => (g' v : ℂ))) := by
    rw [show (fun v => (g' v : ℂ)) = (z : Vel d → ℂ) from rfl, ← SchwartzMap.fourier_coe]
    exact (𝓕 z).integrable
  have hg₂ : Integrable (fun v => g' v ^ 2) := by
    simpa only [pow_two] using
      g'.integrable.mul_bdd (g := fun v => g' v) g'.continuous.aestronglyMeasurable
        (ae_of_all _ (fun v => SchwartzMap.norm_le_seminorm (𝕜 := ℝ) g' v))
  have he (v : Vel d) : bracket v ^ (-β / 2) * g' v = bracket v ^ a * g v := by
    rw [hg', ← mul_assoc, ← Real.rpow_add (bracket_pos v)]
    congr 2
    dsimp only [ℓ]
    ring
  have he₂ (v : Vel d) : g' v ^ 2 = bracket v ^ (β + 2 * a) * g v ^ 2 := by
    have hsquare : (bracket v ^ ℓ) ^ 2 = bracket v ^ (β + 2 * a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
      congr 1
      push_cast
      dsimp only [ℓ]
      ring
    rw [hg', mul_pow, hsquare]
  have ht := htr g' g'.continuous.measurable
  simp only [he, h₀, Real.rpow_zero, one_mul, he₂] at ht
  have hh := hw g'.continuous g'.integrable hg₂ hzi
  have hr := hreg g g.continuous.measurable
  simp only [hℓ, hρ', ← hg'] at hr
  let W := ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (β + 2 * a) * g v ^ 2)
  let J := collisionDifferenceEnergyWith (K.regularizedPower (β + 2 * a))
    (collisionGaussian d ρ) g
  refine ht.trans (mul_le_mul_right (add_le_add (hh.trans (mul_le_mul_right hr B)) le_rfl) A)
    |>.trans ?_
  change A * (B * (E * (J + W)) + W) ≤ D * (J + W)
  unfold D
  rw [mul_assoc A, add_mul, one_mul, mul_assoc B]
  exact mul_le_mul_right (add_le_add le_rfl le_add_self) A

/-- At a regularized kinetic exponent, changing the Gaussian width costs
only the common weighted squared L² term. This transports the Maxwell
comparison (2.20) using the velocity-weight transfer. -/
theorem NonCutoff.HasAngularTailBound.exists_collisionDifferenceEnergyWith_regularized_gaussian_le
    {K : CollisionKernel d} {s β : ℝ} {C : ℝ≥0} [NeZero d]
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hd : 2 ≤ d) (hs : s < 1)
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(Vel d, ℝ),
      collisionDifferenceEnergyWith (K.regularizedPower β) (collisionGaussian d ρ) g ≤
        D * (collisionDifferenceEnergyWith (K.regularizedPower β) (collisionGaussian d ρ') g +
          ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ β * g v ^ 2)) := by
  have hzero : β + 2 * (-β / 2) = 0 := by ring
  have hβ : (0 : ℝ) + 2 * (β / 2) = β := by ring
  have hρ₂ : 0 < ρ / 2 := by positivity
  have hρ₂' : 0 < 2 * ρ' := by positivity
  obtain ⟨A, hA, hforward⟩ := h.exists_collisionDifferenceEnergyWith_bracket_rpow_le
    (β := β) (a := -β / 2) hfwd hd hs hρ
  obtain ⟨B, hB, hbackward⟩ := h.exists_collisionDifferenceEnergyWith_bracket_rpow_le
    (β := 0) (a := β / 2) hfwd hd hs hρ₂'
  let R := K.regularizedPower 0
  have hR : HasAngularTailBound R s C := ⟨h.measurable_ang, h.lintegral_Ioc_le⟩
  have hkR (r : ℝ) : R.kin r = 1 := by simp [R, CollisionKernel.regularizedPower]
  obtain ⟨L, hL, hwidth⟩ := hR.exists_collisionDifferenceEnergyWith_gaussian_maxwell_le
    hd hfwd hs hkR hρ₂ hρ₂'
  refine ⟨A * (L * B + 1), by finiteness, fun g => ?_⟩
  let w (v : Vel d) := bracket v ^ (β / 2)
  have hw : w.HasTemperateGrowth := by unfold w; simp_rw [bracket_rpow_eq]; fun_prop
  let u : 𝓢(Vel d, ℝ) := SchwartzMap.smulLeftCLM ℝ w g
  have hu (v : Vel d) : u v = bracket v ^ (β / 2) * g v :=
    SchwartzMap.smulLeftCLM_apply_apply hw g v
  have hu₂ : Integrable (fun v => u v ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (u.memLp 2 volume).integrable_norm_pow two_ne_zero
  let U := u.postcompCLM Complex.ofRealCLM
  have hUF : Integrable (𝓕 (fun v => (u v : ℂ))) := by
    rw [show (fun v => (u v : ℂ)) = (U : Vel d → ℂ) from rfl, ← SchwartzMap.fourier_coe]
    exact (𝓕 U : 𝓢(Vel d, ℂ)).integrable
  have hstrip (v : Vel d) : bracket v ^ (-β / 2) * u v = g v := by
    rw [hu, ← mul_assoc, ← Real.rpow_add (bracket_pos v),
      show -β / 2 + β / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hsq (v : Vel d) : u v ^ 2 = bracket v ^ β * g v ^ 2 := by
    have he : (bracket v ^ (β / 2)) ^ 2 = bracket v ^ β := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
      congr 1
      norm_num
    rw [hu, mul_pow, he]
  have h₁ := hforward u u.continuous.measurable
  simp only [hzero, hstrip, Real.rpow_zero, one_mul, hsq] at h₁
  have h₂ := hbackward g g.continuous.measurable
  simp only [hβ, mul_div_cancel_left₀ ρ' (by norm_num : (2 : ℝ) ≠ 0), ← hu] at h₂
  have hmid := hwidth u.continuous u.integrable hu₂ hUF
  let W := ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ β * g v ^ 2)
  let J := collisionDifferenceEnergyWith (K.regularizedPower β) (collisionGaussian d ρ') g
  refine h₁.trans (mul_le_mul_right (add_le_add (hmid.trans (mul_le_mul_right h₂ L)) le_rfl) A)
    |>.trans ?_
  change A * (L * (B * (J + W)) + W) ≤ (A * (L * B + 1)) * (J + W)
  rw [mul_assoc, add_mul, one_mul, mul_assoc L]
  exact mul_le_mul_right (add_le_add le_rfl le_add_self) A

/-- The regularized first collision energy against a positive
Maxwellian power is controlled by the original non-isotropic energy. -/
theorem exists_collisionDifferenceEnergyWith_regularized_maxwellian_rpow_le_nonIsotropicEnergy
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(Vel 3, ℝ),
      collisionDifferenceEnergyWith (K.regularizedPower γ)
          (fun v => stdMaxwellian 3 v ^ ρ) g ≤
        D * nonIsotropicEnergy K g := by
  obtain ⟨C, hC, a, ha, haπ, c, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  obtain ⟨A, hA, hw⟩ := hC.exists_collisionDifferenceEnergyWith_regularized_gaussian_le (β := γ)
    hfwd (by decide) hs' (show 0 < ρ / 2 by positivity) (show 0 < 1 / 2 by norm_num)
  obtain ⟨D, hD, hreg⟩ := exists_nonIsotropicEnergy_regularized_comparable K hs hs' hγ hb₀
    hfwd hb hmass (fun r hr => hk r hr.le) hasymp
  obtain ⟨L, hL, hweight⟩ :=
    exists_lintegral_weighted_sq_le_nonIsotropicEnergy hb (by decide) hs.le ha haπ hc hlo hk
  let c₀ : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  let Q : ℝ := c₀ ^ ρ / c₀
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have heq : (fun v : Vel 3 => stdMaxwellian 3 v ^ ρ) =
      fun v => Q * collisionGaussian 3 (ρ / 2) v := by
    funext v
    rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul,
      collisionGaussian]
    change c₀ ^ ρ * Real.exp (-‖v‖ ^ 2 / 2 * ρ) = Q * (c₀ * Real.exp (-(ρ / 2 * ‖v‖ ^ 2)))
    rw [← mul_assoc, show Q * c₀ = c₀ ^ ρ from div_mul_cancel₀ _ hc₀.ne']
    congr 2
    ring
  refine ⟨ENNReal.ofReal Q * (A * (D + L)), by finiteness, fun g => ?_⟩
  rw [heq, collisionDifferenceEnergyWith_mul_const_background _ hQ, mul_assoc (ENNReal.ofReal Q)]
  refine mul_le_mul_right ((hw g).trans ?_) _
  have hJ : collisionDifferenceEnergyWith (K.regularizedPower γ) (collisionGaussian 3 (1 / 2)) g ≤
      D * nonIsotropicEnergy K g := by
    rw [collisionGaussian_half, collisionDifferenceEnergyWith_stdMaxwellian]
    refine le_trans ?_ (hreg g g.continuous.measurable).2
    rw [nonIsotropicEnergy_eq_add]
    exact le_add_right le_rfl
  have hW : (∫⁻ v : Vel 3, ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) ≤
      L * nonIsotropicEnergy K g := by
    refine (lintegral_mono (g := fun v : Vel 3 =>
      ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) (fun v => ?_)).trans
        (hweight g g.continuous.measurable)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (bracket_rpow_mono (by linarith [hs.le])) (sq_nonneg _))
  rw [mul_assoc, add_mul]
  exact mul_le_mul_right (add_le_add hJ hW) _

/-- AMUXY JFA (2012), Proposition 2.4, on Schwartz inputs. Changing the
kinetic exponent from `γ` to `β` is compensated by the velocity weight
`⟨v⟩ ^ ((γ - β) / 2)`. Applying the inequality with interchanged
exponents and the oppositely weighted input gives the reverse inequality. -/
theorem exists_nonIsotropicEnergy_bracket_rpow_le
    (K R : CollisionKernel 3) {s γ β b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hβ : -3 < β) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K)
    (hb : Measurable K.ang) (hang : R.ang = K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r > 0, K.kin r = r ^ γ) (hr : ∀ r > 0, R.kin r = r ^ β)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(Vel 3, ℝ),
      nonIsotropicEnergy R (fun v => bracket v ^ ((γ - β) / 2) * g v) ≤
        D * nonIsotropicEnergy K g := by
  let a := (γ - β) / 2
  have ha : β + 2 * a = γ := by dsimp only [a]; ring
  have hRa : IsForwardSupported R := by
    intro θ hθ
    rw [hang]
    exact hfwd θ hθ
  have hRreg : R.regularizedPower β = K.regularizedPower β := by
    cases K
    cases R
    simp only [CollisionKernel.regularizedPower] at hang ⊢
    congr
  obtain ⟨A, hA, hK⟩ := exists_nonIsotropicEnergy_regularized_comparable
    K hs hs' hγ hb₀ hfwd hb hmass hk hasymp
  obtain ⟨B, hB, hR⟩ := exists_nonIsotropicEnergy_regularized_comparable
    R hs hs' hβ hb₀ hRa (hang.symm ▸ hb)
    (by simpa only [hang] using hmass) hr (by simpa only [hang] using hasymp)
  obtain ⟨C, hC, ε, hε, hεπ, c, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  obtain ⟨P, hP, hJ₁⟩ := hC.exists_collisionDifferenceEnergyWith_bracket_rpow_fixed_le
    (β := β) (a := a) (ρ := 1 / 2) hfwd (by decide) hs' (by norm_num)
  obtain ⟨U, hU, hJ₂⟩ := exists_maxwellianDifferenceEnergy_regularizedPower_le
    (γ := β) hC hfwd (by decide) hs.le hs' (by norm_num; linarith)
  obtain ⟨L, hL, hLt, hlower⟩ := exists_maxwellianDifferenceEnergy_regularizedPower_ge
    (γ := γ) hb (by decide) hs.le hε hεπ hc hlo
  let D := B * (P + U) * (1 + L⁻¹) * A
  have hD : D ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hB (ENNReal.add_ne_top.mpr ⟨hP, hU⟩))
      (ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.inv_ne_top.mpr hL.ne'⟩)) hA
  refine ⟨D, hD, fun g => ?_⟩
  let f (v : Vel 3) := bracket v ^ a * g v
  let K₀ := K.regularizedPower γ
  let R₀ := K.regularizedPower β
  let W := ∫⁻ v : Vel 3, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)
  have hf : Measurable f := (continuous_bracket_rpow a).measurable.mul g.continuous.measurable
  have hWle : (∫⁻ v : Vel 3, ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) ≤ W := by
    apply lintegral_mono
    intro v
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (bracket_rpow_mono (by linarith)) (sq_nonneg _))
  have hWf : (∫⁻ v : Vel 3, ENNReal.ofReal (bracket v ^ (β + 2 * s) * f v ^ 2)) = W := by
    apply lintegral_congr
    intro v
    have hq : (bracket v ^ a) ^ 2 = bracket v ^ (2 * a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
      congr 1
      norm_num
      ring
    dsimp only [f]
    rw [mul_pow, hq, ← mul_assoc, ← Real.rpow_add (bracket_pos v),
      show β + 2 * s + 2 * a = γ + 2 * s by linarith]
  have hp := hJ₁ g
  simp only [collisionGaussian_half, collisionDifferenceEnergyWith_stdMaxwellian, ha] at hp
  have hP' : collisionDifferenceEnergy R₀ f ≤ P * (collisionDifferenceEnergy K₀ g + W) :=
    hp.trans (mul_le_mul_right (add_le_add le_rfl hWle) _)
  have hU' : maxwellianDifferenceEnergy R₀ f ≤ U * W := by
    simpa only [hWf] using hJ₂ f hf
  have hW' : W ≤ L⁻¹ * nonIsotropicEnergy K₀ g := by
    rw [nonIsotropicEnergy_eq_add]
    have hh := mul_le_mul_right (hlower g g.continuous.measurable) L⁻¹
    rw [← mul_assoc, ENNReal.inv_mul_cancel hL.ne' hLt, one_mul] at hh
    exact hh.trans (mul_le_mul_right le_add_self _)
  have hE : nonIsotropicEnergy R₀ f ≤
      (P + U) * (collisionDifferenceEnergy K₀ g + W) := by
    rw [nonIsotropicEnergy_eq_add, add_mul]
    exact add_le_add hP' (hU'.trans (mul_le_mul_right le_add_self _))
  have hS : collisionDifferenceEnergy K₀ g + W ≤ (1 + L⁻¹) * nonIsotropicEnergy K₀ g := by
    rw [add_mul, one_mul]
    refine add_le_add ?_ hW'
    rw [nonIsotropicEnergy_eq_add]
    exact le_self_add
  have hR' : nonIsotropicEnergy R f ≤ B * nonIsotropicEnergy R₀ f := by
    simpa only [hRreg] using (hR f hf).1
  exact hR'.trans ((mul_le_mul_right (hE.trans (mul_le_mul_right
    (hS.trans (mul_le_mul_right (hK g g.continuous.measurable).2 _)) _)) B).trans_eq
      (by unfold D; simp only [mul_assoc]))

/-- The two-sided weighted comparison of AMUXY JFA (2012), Proposition
2.4, on the Schwartz core. -/
theorem exists_nonIsotropicEnergy_bracket_rpow_comparable
    (K R : CollisionKernel 3) {s γ β b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hβ : -3 < β) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K)
    (hb : Measurable K.ang) (hang : R.ang = K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r > 0, K.kin r = r ^ γ) (hr : ∀ r > 0, R.kin r = r ^ β)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(Vel 3, ℝ),
      let f := fun v => bracket v ^ ((γ - β) / 2) * g v
      nonIsotropicEnergy R f ≤ D * nonIsotropicEnergy K g ∧
        nonIsotropicEnergy K g ≤ D * nonIsotropicEnergy R f := by
  have hRf : IsForwardSupported R := by
    intro θ hθ
    rw [hang]
    exact hfwd θ hθ
  obtain ⟨A, hA, h₁⟩ := exists_nonIsotropicEnergy_bracket_rpow_le
    K R hs hs' hγ hβ hb₀ hfwd hb hang hmass hk hr hasymp
  obtain ⟨B, hB, h₂⟩ := exists_nonIsotropicEnergy_bracket_rpow_le
    R K hs hs' hβ hγ hb₀ hRf (hang.symm ▸ hb) hang.symm
    (by simpa only [hang] using hmass) hr hk (by simpa only [hang] using hasymp)
  refine ⟨max A B, (max_lt hA.lt_top hB.lt_top).ne, fun g => ?_⟩
  refine ⟨(h₁ g).trans (mul_le_mul_left (le_max_left _ _) _), ?_⟩
  let w (v : Vel 3) := bracket v ^ ((γ - β) / 2)
  have hw : w.HasTemperateGrowth := by unfold w; simp_rw [bracket_rpow_eq]; fun_prop
  let f : 𝓢(Vel 3, ℝ) := SchwartzMap.smulLeftCLM ℝ w g
  have hf (v : Vel 3) : f v = bracket v ^ ((γ - β) / 2) * g v :=
    SchwartzMap.smulLeftCLM_apply_apply hw g v
  have he (v : Vel 3) : bracket v ^ ((β - γ) / 2) * f v = g v := by
    rw [hf, ← mul_assoc, ← Real.rpow_add (bracket_pos v),
      show (β - γ) / 2 + (γ - β) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have heq : (fun v => bracket v ^ ((β - γ) / 2) * f v) = (g : Vel 3 → ℝ) := funext he
  have hfq : (f : Vel 3 → ℝ) = fun v => bracket v ^ ((γ - β) / 2) * g v := funext hf
  have hh := h₂ f
  rw [heq, hfq] at hh
  exact hh.trans (mul_le_mul_left (le_max_right _ _) _)

end KineticTheory.Boltzmann
