import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.AngularDensity
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestDifference
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorAngularCancellation
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.GaussianFactors
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestCutoff
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestRadial

/-! # The signed near term with both tests at the incoming velocity -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "Ω" => sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "Y" => V × (V × Ω)
local notation "Z" => (V × V) × Ω
local notation "μ" => Measure.prod (volume : Measure V) (volume.prod (sphereMeasure 3))
local notation "μ₀" => Measure.prod (Measure.prod (volume : Measure V) volume) (sphereMeasure 3)
local notation "Hnorm(" s ", " h ")" =>
  ‖(BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM h) :
    BesselPotentialSpace V ℂ s 2)‖ₑ

/-- The coefficient of the two incoming factors in the signed term in
AMUXY JFA 2012, Proposition 3.13. -/
def localIncomingWeightIncrement (J : CollisionKernel 3) (γ ℓ : ℝ) (v u : V) : ℝ :=
  ∫ σ : Ω, localAngularDensity J γ u (v, σ) *
    (bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ) * localCommutatorGaussian v u ∂sphereMeasure 3

private theorem bracket_ratio_to_partner {v u : V} (hr : ‖v - u‖ ≤ 1) (p : ℝ) :
    bracket u ^ |p| ≤ 2 ^ |p| * bracket v ^ |p| := by
  have hu : bracket u ≤ 2 * bracket v := by
    have h := bracket_le_add_norm_sub u v
    rw [norm_sub_rev u v] at h
    linarith [one_le_bracket v]
  exact (Real.rpow_le_rpow (bracket_pos u).le hu (abs_nonneg _)).trans_eq
    (Real.mul_rpow (by norm_num) (bracket_pos v).le)

private theorem exists_local_incoming_weight_le (ℓ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v u : V, ‖v - u‖ ≤ 1 →
      (bracket u ^ |ℓ - 2| * bracket v ^ (ℓ - 2) + bracket v ^ (ℓ - 1)) *
        ‖localCommutatorGaussian v u‖ ≤ B := by
  obtain ⟨A, hA, hA₁, _⟩ := exists_localCommutatorGaussian_bounds (|ℓ - 2| + ℓ - 2)
  obtain ⟨D, hD, hD₁, _⟩ := exists_localCommutatorGaussian_bounds (ℓ - 1)
  refine ⟨2 ^ |ℓ - 2| * A + D, by positivity, fun v u hr => ?_⟩
  rw [add_mul]
  refine add_le_add ?_ (hD₁ v u hr)
  calc
    _ ≤ (2 ^ |ℓ - 2| * bracket v ^ |ℓ - 2|) * bracket v ^ (ℓ - 2) *
        ‖localCommutatorGaussian v u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bracket_ratio_to_partner hr _)
        (bracket_rpow_nonneg _ _)) (norm_nonneg _)
    _ = 2 ^ |ℓ - 2| * (bracket v ^ (|ℓ - 2| + ℓ - 2) * ‖localCommutatorGaussian v u‖) := by
      rw [show |ℓ - 2| + ℓ - 2 = |ℓ - 2| + (ℓ - 2) by ring,
        Real.rpow_add (bracket_pos v)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hA₁ v u hr) (by positivity)

private theorem exists_enorm_localIncomingWeightIncrement_le
    {K : CollisionKernel 3} {s γ a : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hs : s < 1) (ha : a ≤ γ) (ℓ : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ v u : V,
      ‖localIncomingWeightIncrement (K.angularTruncation ε) γ ℓ v u‖ₑ ≤
        D * supportedRelativePower (a + 1) (v, u) := by
  obtain ⟨A, hA, hang⟩ := exists_enorm_integral_angular_weightIncrement_le C hs ℓ
  obtain ⟨D, hD, hW⟩ := exists_local_incoming_weight_le ℓ
  refine ⟨A * ENNReal.ofReal D, by finiteness, fun {ε} hε v u => ?_⟩
  let z := v - u
  let J := K.angularTruncation ε
  by_cases hr : ‖z‖ ∈ Ioc 0 1
  · have hz := norm_pos_iff.mp hr.1
    let b (σ : Ω) := J.ang (⟪z, (σ : V)⟫ / ‖z‖)
    let W (σ : Ω) := bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ
    let X (σ : Ω) := postVelStar z 0 σ
    have hWc : Continuous W :=
      ((continuous_bracket_rpow ℓ).comp (by unfold postVel; fun_prop)).sub continuous_const
    have hXc : Continuous X := by unfold X postVelStar; fun_prop
    obtain ⟨U, hU⟩ := isCompact_univ.exists_bound_of_continuousOn hWc.continuousOn
    obtain ⟨T, hT⟩ := isCompact_univ.exists_bound_of_continuousOn hXc.continuousOn
    have hi : Integrable b (sphereMeasure 3) := integrable_cutoff_angularWeight ht hε hz
    have hiW := hi.mul_bdd (c := U) hWc.aestronglyMeasurable
      (ae_of_all _ fun σ => hU σ (mem_univ σ))
    have hiX := hi.smul_bdd T hXc.aestronglyMeasurable (ae_of_all _ fun σ => hT σ (mem_univ σ))
    have hb := hang (ht.angularTruncation ε) (hfwd.angularTruncation ε) v u
      (sub_ne_zero.mp hz) hiW hiX
    have he : localIncomingWeightIncrement J γ ℓ v u =
        ‖z‖ ^ γ * localCommutatorGaussian v u * ∫ σ : Ω, b σ * W σ ∂sphereMeasure 3 := by
      rw [localIncomingWeightIncrement, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun σ => by
        simp only [localAngularDensity, if_pos hr, b, W, z]; ring)
    rw [he, enorm_mul, enorm_mul, Real.enorm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    refine (mul_le_mul_right hb _).trans ?_
    have hG : ‖localCommutatorGaussian v u‖ *
        (bracket u ^ |ℓ - 2| * bracket v ^ (ℓ - 2) * ‖z‖ ^ 2 +
          bracket v ^ (ℓ - 1) * ‖z‖) ≤ D * ‖z‖ := by
      let P₁ := bracket u ^ |ℓ - 2| * bracket v ^ (ℓ - 2)
      let P₂ := bracket v ^ (ℓ - 1)
      change ‖localCommutatorGaussian v u‖ *
        (P₁ * ‖z‖ ^ 2 + P₂ * ‖z‖) ≤ D * ‖z‖
      have h₁ : P₁ * ‖z‖ ^ 2 ≤ P₁ * ‖z‖ :=
        mul_le_mul_of_nonneg_left (by nlinarith [hr.1, hr.2])
          (mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _))
      refine (mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) (norm_nonneg _)).trans ?_
      rw [← add_mul, ← mul_assoc, mul_comm ‖localCommutatorGaussian v u‖]
      exact mul_le_mul_of_nonneg_right (hW v u hr.2) hr.1.le
    have hd := ENNReal.ofReal_le_ofReal hG
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul hD, ofReal_norm] at hd
    have hp : ENNReal.ofReal (‖z‖ ^ γ) * ENNReal.ofReal ‖z‖ ≤
        supportedRelativePower (a + 1) (v, u) := by
      change _ ≤ if ‖z‖ ∈ Ioc 0 1 then ‖z‖ₑ ^ (a + 1) else 0
      rw [if_pos hr]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hr.1,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_add hr.1, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 ha) hr.1.le
    calc
      _ ≤ ENNReal.ofReal (‖z‖ ^ γ) * A * (ENNReal.ofReal D * ENNReal.ofReal ‖z‖) := by
        exact le_trans (le_of_eq (by ac_rfl)) (mul_le_mul_right hd _)
      _ ≤ _ := (le_of_eq (by ac_rfl)).trans (mul_le_mul_right hp _)
  · have he : localIncomingWeightIncrement J γ ℓ v u = 0 := by
      simp only [localIncomingWeightIncrement, localAngularDensity,
        if_neg (show ‖v - u‖ ∉ Ioc 0 1 from hr), zero_mul, integral_zero]
    change ‖localIncomingWeightIncrement J γ ℓ v u‖ₑ ≤ _
    rw [he, enorm_zero]
    exact bot_le

/-- The signed local gain with both factors and the residual Gaussian
evaluated at the incoming velocities. -/
def localIncomingFrozen (J : CollisionKernel 3) (γ ℓ : ℝ) (f g h : S) (x : Y) : ℝ :=
  f x.1 * g x.2.1 * h x.2.1 *
    (localAngularDensity J γ x.1 x.2 * (bracket (postVel x.2.1 x.1 x.2.2) ^ ℓ -
      bracket x.2.1 ^ ℓ) * localCommutatorGaussian x.2.1 x.1)

/-- On the sharp range the signed local gain is bounded by two velocity
(L^2) norms and the (H^s) test norm, as in JFA 2012, Proposition 3.13. -/
theorem exists_enorm_integral_localIncomingFrozen_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (ℓ : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ f g h : S,
      Integrable (localIncomingFrozen (K.angularTruncation ε) γ ℓ f g h) μ →
      ‖∫ x, localIncomingFrozen (K.angularTruncation ε) γ ℓ f g h x ∂μ‖ₑ ≤
        D * eLpNorm f 2 volume * eLpNorm g 2 volume * Hnorm(s, h) := by
  let a := min γ (-(3 / 2 : ℝ) - s)
  have ha : a ≤ γ := min_le_left _ _
  have ha' : a ≤ -(3 / 2 : ℝ) - s := min_le_right _ _
  have hamin : -3 < a := lt_min hγ (by linarith)
  have hβmin : -(3 / 2 : ℝ) < a + 2 * s := by
    rcases le_total γ (-(3 / 2 : ℝ) - s) with he | he
    · rwa [show a = γ from min_eq_left he]
    · rw [show a = -(3 / 2 : ℝ) - s from min_eq_right he]
      linarith
  obtain ⟨A, hA, hcoef⟩ := exists_enorm_localIncomingWeightIncrement_le ht hfwd hs ha ℓ
  obtain ⟨B, hB, hrad⟩ := exists_lintegral_supportedRelativePower_test_le hamin
    (by linarith) hβmin
  refine ⟨A * B, by finiteness, fun {ε} hε f g h hi => ?_⟩
  let J := K.angularTruncation ε
  let G (x : Z) := localIncomingFrozen J γ ℓ f g h (collisionPartnerFirst x)
  let F (p : V × V) := f p.2 * g p.1 * h p.1
  let T (p : V × V) := localIncomingWeightIncrement J γ ℓ p.1 p.2
  have hG : Integrable G μ₀ := (measurePreserving_collisionPartnerFirst.integrable_comp_emb
    collisionPartnerFirst.measurableEmbedding).2 hi
  have he (p : V × V) : (∫ σ : Ω, G (p, σ) ∂sphereMeasure 3) = F p * T p := by
    rw [show T p = localIncomingWeightIncrement J γ ℓ p.1 p.2 from rfl,
      localIncomingWeightIncrement, ← integral_const_mul]
    rfl
  rw [← measurePreserving_collisionPartnerFirst.integral_comp'
    (localIncomingFrozen J γ ℓ f g h)]
  change ‖∫ x, G x ∂μ₀‖ₑ ≤ _
  rw [integral_prod _ hG]
  simp_rw [he]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  let R (p : V × V) := supportedRelativePower (a + 1) p *
    ‖f p.2‖ₑ * ‖g p.1‖ₑ * ‖h p.1‖ₑ
  have hR : Measurable R := ((((measurable_supportedRelativePower _).mul
    (f.continuous.measurable.comp measurable_snd).enorm).mul
    (g.continuous.measurable.comp measurable_fst).enorm).mul
    (h.continuous.measurable.comp measurable_fst).enorm)
  refine (lintegral_mono (g := fun p => A * R p) fun p => ?_).trans ?_
  · rw [enorm_mul]
    refine (mul_le_mul_right (hcoef hε p.1 p.2) _).trans_eq ?_
    simp only [F, R, enorm_mul]
    ac_rfl
  · rw [lintegral_const_mul _ hR]
    exact (mul_le_mul_right (hrad f g h) A).trans_eq (by ac_rfl)

end KineticTheory.Boltzmann.AMUXY.JFA
