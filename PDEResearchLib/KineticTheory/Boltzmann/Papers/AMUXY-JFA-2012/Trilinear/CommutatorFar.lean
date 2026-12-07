import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.CommutatorAngularCancellation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.CommutatorGaussianDifference
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.CommutatorTestDifference

/-! # AMUXY JFA 2012 §3.4, assembly of the far-velocity gain commutator -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The unit sphere centered at the origin of `V`. -/
local notation "Ω" => sphere (0 : V) 1
/-- Local notation for `(V × V) × Ω`. -/
local notation "Z" => (V × V) × Ω
/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3

/-- Configurations with incoming relative speed strictly greater than one. -/
private def farVelocities : Set Z := {x | 1 < ‖x.1.1 - x.1.2‖}

/-- `farVelocities` is measurable. -/
private theorem farVelocities_measurable : MeasurableSet farVelocities :=
  measurableSet_lt measurable_const (by fun_prop)

/-- `weightedVelocityEnergy (2 * p) f ^ (1 / 2 : ℝ)` equals the $L^2$ seminorm of `fun v =>
bracket v ^ p * f v` for `volume`. -/
private theorem root_weightedVelocityEnergy (p : ℝ) (f : V → ℝ) :
    weightedVelocityEnergy (2 * p) f ^ (1 / 2 : ℝ) =
      eLpNorm (fun v => bracket v ^ p * f v) 2 volume :=
  (eLpNorm_two_bracket_mul_eq p f).symm

/-- If `a ≤ b`, then `weightedVelocityEnergy a f ^ (1 / 2 : ℝ)` is bounded above by
`weightedVelocityEnergy b f ^ (1 / 2 : ℝ)`. -/
private theorem root_weightedVelocityEnergy_mono (f : V → ℝ) {a b : ℝ} (hab : a ≤ b) :
    weightedVelocityEnergy a f ^ (1 / 2 : ℝ) ≤ weightedVelocityEnergy b f ^ (1 / 2 : ℝ) := by
  refine ENNReal.rpow_le_rpow (lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right (bracket_rpow_mono hab) (sq_nonneg _)

/-- Integrating the far-velocity angular term gives the iterated velocity integral of the angular
bracket increment. -/
private theorem integral_far_angularTerm {J : CollisionKernel 3} {γ ℓ ρ : ℝ}
    (hk : Measurable J.kin) (hb : Measurable J.ang) (hkin : ∀ r ≥ 0, J.kin r = r ^ γ)
    (f g h : V → ℝ)
    (hi : IntegrableOn (fun x : Z => M x.1.2 ^ ρ *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
      f x.1.2 * g x.1.1 * h x.1.1) farVelocities J.collisionMeasure) :
    (∫ x : Z in farVelocities, M x.1.2 ^ ρ *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
      f x.1.2 * g x.1.1 * h x.1.1 ∂J.collisionMeasure) =
    ∫ v : V, ∫ u in {u : V | 1 < ‖v - u‖}, ‖v - u‖ ^ γ * M u ^ ρ * f u * g v * h v *
      (∫ σ : Ω, J.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
        (bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ) ∂sphereMeasure 3) := by
  let Y (x : Z) := M x.1.2 ^ ρ *
    (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
    f x.1.2 * g x.1.1 * h x.1.1
  let F (x : Z) := J.B (x.1.1 - x.1.2) x.2 • farVelocities.indicator Y x
  have hF : Integrable F (((volume : Measure V).prod volume).prod (sphereMeasure 3)) :=
    (integrable_collisionMeasure_iff J hk hb).mp (hi.integrable_indicator farVelocities_measurable)
  change (∫ x in farVelocities, Y x ∂J.collisionMeasure) = _
  rw [← integral_indicator farVelocities_measurable, integral_collisionMeasure J hk hb]
  change (∫ x, F x ∂_) = _
  rw [integral_prod _ hF, integral_prod _ hF.integral_prod_left]
  congr with v
  rw [← integral_indicator (measurableSet_lt measurable_const (by fun_prop))]
  congr with u
  by_cases hu : 1 < ‖v - u‖
  · rw [indicator_of_mem (show u ∈ {u : V | 1 < ‖v - u‖} from hu), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [F, Y, CollisionKernel.B, hkin _ (norm_nonneg _), smul_eq_mul,
      indicator_of_mem (show ((v, u), σ) ∈ farVelocities from hu)]
    ring
  · rw [indicator_of_notMem (show u ∉ {u : V | 1 < ‖v - u‖} from hu)]
    have hz (σ : Ω) : F ((v, u), σ) = 0 := by
      simp only [F, indicator_of_notMem (show ((v, u), σ) ∉ farVelocities from hu), smul_zero]
    simp_rw [hz, integral_zero]

/-- AMUXY JFA 2012, Proposition 3.13 and Corollary 3.15, the far
contribution to the cutoff commutator, uniformly in the angular cutoff. -/
theorem JFAKernel.exists_enorm_far_cutoff_weightCommutator_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : JFAKernel K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : V → ℝ) := weightedVelocityEnergy b f ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (f g h : S), nonIsotropicEnergy K h ≠ ⊤ →
      ‖∫ x : Z in {x | 1 < ‖x.1.1 - x.1.2‖},
        f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
        (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
        ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤
      D * (L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g)) *
        nonIsotropicEnergy K h ^ (1 / 2 : ℝ) := by
  intro β a L
  obtain ⟨R, hR, hk, hkin, _, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨A, hA, hAest⟩ := hK.exists_lintegral_regularized_commutator_testDifference_le ℓ hℓ
  obtain ⟨B, hB, hBest⟩ := hK.exists_lintegral_far_gaussian_commutatorDifference_le ℓ hℓ
  obtain ⟨C, hC⟩ := hR.exists_angular_tail_bound
  obtain ⟨E, hE, hCest⟩ := exists_enorm_far_cutoff_commutator_angularTerm_le
    hC hR.forward_supported hR.s_lt_one γ ℓ (β / 2) ((a + β) / 2) (ρ := 1 / 2) (by norm_num)
  obtain ⟨F, hF, htest⟩ := hK.exists_weightedVelocityEnergy_le
  let U := ENNReal.ofReal ((2 : ℝ) ^ |γ|) * A
  let D := U + B * F ^ (1 / 2 : ℝ) + E * F ^ (1 / 2 : ℝ)
  refine ⟨D, by unfold D U; finiteness, fun {ε} hε f g h hhE => ?_⟩
  let J := K.angularTruncation ε
  let Q := R.angularTruncation ε
  have hQJ : Q.collisionMeasure = J.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos (fun r hr => (hkin r hr.le).trans (hK.kinetic_power r hr).symm)
      (by simp only [Q, J, CollisionKernel.angularTruncation, hAng])
  let m := J.collisionMeasure.restrict farVelocities
  let Δ (x : Z) := bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ
  let q (x : Z) := M (postVelStar x.1.1 x.1.2 x.2) ^ (1 / 2 : ℝ)
  let q₀ (x : Z) := M x.1.2 ^ (1 / 2 : ℝ)
  let X (x : Z) := q x * Δ x * f x.1.2 * g x.1.1 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)
  let Y (x : Z) := (q x - q₀ x) * Δ x * f x.1.2 * g x.1.1 * h x.1.1
  let Z₀ (x : Z) := q₀ x * Δ x * f x.1.2 * g x.1.1 * h x.1.1
  let W (x : Z) := f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 * Δ x
  let G := if 0 ≤ β then L β f * L (a + β) g else min (L 0 f * L (a + β) g) (L β f * L a g)
  let H := nonIsotropicEnergy K h ^ (1 / 2 : ℝ)
  let T := L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g)
  have hGT : G ≤ T := by
    unfold G T
    split_ifs
    · exact le_self_add
    · exact le_add_self
  have hHr : H ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hhE
  have hL (u : S) (p : ℝ) : L p u ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (weightedVelocityEnergy_ne_top_ofSchwartz p u)
  have hG : G ≠ ⊤ := by
    unfold G
    split_ifs
    · exact ENNReal.mul_ne_top (hL _ _) (hL _ _)
    · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (hL _ _) (hL _ _)) (min_le_left _ _)
  have hm : m ≤ K.collisionMeasure.restrict farVelocities :=
    Measure.restrict_mono (subset_refl _) (collisionMeasure_angularTruncation_le K ε)
  have hXmeas : Measurable X := by
    unfold X q Δ postVel postVelStar
    simp only [stdMaxwellian_def, bracket_rpow_eq]
    fun_prop
  have hYmeas : Measurable Y := by
    unfold Y q q₀ Δ postVel postVelStar
    simp only [stdMaxwellian_def, bracket_rpow_eq]
    fun_prop
  have hXest : (∫⁻ x, ‖X x‖ₑ ∂m) ≤ U * G * H := by
    refine (lintegral_mono' hm le_rfl).trans
      ((hK.lintegral_far_le_regularized hXmeas.enorm).trans ?_)
    have hh : (∫⁻ x, ‖X x‖ₑ ∂(K.regularizedPower γ).collisionMeasure) ≤ A * G * H :=
      hAest f g h
    exact (mul_le_mul' le_rfl hh).trans_eq (by unfold U; ac_rfl)
  have hYest : (∫⁻ x, ‖Y x‖ₑ ∂m) ≤ B * G * L β h :=
    (lintegral_mono' hm le_rfl).trans (hBest f.continuous.measurable
      g.continuous.measurable h.continuous.measurable)
  have hX : Integrable X m := ⟨hXmeas.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2
    (hXest.trans_lt (lt_top_iff_ne_top.2 (by unfold U; finiteness)))⟩
  have hY : Integrable Y m := ⟨hYmeas.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2
    (hYest.trans_lt (lt_top_iff_ne_top.2
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hG) (hL h β))))⟩
  have hW : Integrable W m := (hK.integrable_and_eq_cutoff_weightCommutator hε ℓ f g h).1.integrableOn
  have he (x : Z) : W x = X x + Y x + Z₀ x := by
    simp only [W, X, Y, Z₀, q, q₀, perturbationTest, Real.sqrt_eq_rpow, collisionPair]
    ring
  have hZ : Integrable Z₀ m := by
    refine ((hW.sub hX).sub hY).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, he]
    ring
  have hCbound : ‖∫ x, Z₀ x ∂m‖ₑ ≤ E * L β f * L (a + β) g * L γ h := by
    have hZ' : IntegrableOn Z₀ farVelocities Q.collisionMeasure := by
      simpa only [hQJ, IntegrableOn, m] using hZ
    change ‖∫ x in farVelocities, Z₀ x ∂J.collisionMeasure‖ₑ ≤ _
    rw [← hQJ, integral_far_angularTerm (J := Q) hk
      (R.measurable_angularTruncation_ang hR.measurable_angular ε) hkin
      f g h hZ']
    have hn (b : ℝ) (u : V → ℝ) := root_weightedVelocityEnergy (b / 2) u
    simp only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hn
    simp_rw [L, hn]
    have heq : ℓ + γ - (a + β) / 2 = γ / 2 := by unfold a β; ring
    simpa only [heq] using hCest hε f.continuous.measurable g.continuous.measurable
      h.continuous.measurable
  have hH : L β h ≤ F ^ (1 / 2 : ℝ) * H := by
    simpa only [L, H, β, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      using ENNReal.rpow_le_rpow (htest h.continuous.measurable) (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hbX := (enorm_integral_le_lintegral_enorm _).trans
    (hXest.trans (mul_le_mul' (mul_le_mul' le_rfl hGT) le_rfl))
  have hbY := (enorm_integral_le_lintegral_enorm _).trans
    (hYest.trans (mul_le_mul' (mul_le_mul' le_rfl hGT) hH))
  have hbZ := hCbound.trans (mul_le_mul'
    (show E * L β f * L (a + β) g ≤ E * T from by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl le_self_add)
    ((root_weightedVelocityEnergy_mono h (by unfold β; linarith [hK.s_pos])).trans hH))
  change ‖∫ x, W x ∂m‖ₑ ≤ D * T * H
  simp_rw [he]
  rw [show (∫ x, (X x + Y x) + Z₀ x ∂m) =
      (∫ x, X x + Y x ∂m) + ∫ x, Z₀ x ∂m by
    simpa only [Pi.add_apply] using integral_add (hX.add hY) hZ, integral_add hX hY]
  refine ((enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans
    (add_le_add hbX hbY)) hbZ)).trans_eq ?_
  unfold D
  simp only [add_mul]
  ac_rfl

end KineticTheory.Boltzmann.AMUXY.JFA
