import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.WeightGeometry
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.MidpointCancellation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.ClippedEnergy

/-! # Two absolute remainders in the modified collision comparison -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1
local notation "Z" => (V × V) × S

theorem lintegral_enorm_mul_le_of_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {A B : ℝ≥0∞}
    (hA : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≤ A)
    (hB : (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) ≤ B) :
    (∫⁻ x, ‖f x * g x‖ₑ ∂μ) ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
  have hsq (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.enorm.aemeasurable hg.enorm.aemeasurable
  simp only [Pi.mul_apply, hsq] at h
  simp_rw [enorm_mul]
  exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow hA (by norm_num))
    (ENNReal.rpow_le_rpow hB (by norm_num)))

/-- The term quadratic in the Gaussian increment is controlled by two
weighted velocity norms. The test factors can be at opposite endpoints. -/
theorem exists_lintegral_muKappa_increment_sq_mul_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ {f g h : V → ℝ},
      Continuous f → Measurable g → Measurable h →
      (∫⁻ x : Z, ‖(muKappa ρ κ t (postVelStar x.1.1 x.1.2 x.2) -
          muKappa ρ κ t x.1.2) ^ 2 * |f x.1.2| * g x.1.1 *
          h (postVel x.1.1 x.1.2 x.2)‖ₑ ∂K.collisionMeasure) ≤
        (A * eLpNorm f 2 (volume : Measure V) * weightedVelocityEnergy (γ + 2 * s) g) ^
          (1 / 2 : ℝ) *
        (A * eLpNorm f 2 (volume : Measure V) * weightedVelocityEnergy (γ + 2 * s) h) ^
          (1 / 2 : ℝ) := by
  obtain ⟨A, hA, henergy⟩ := exists_lintegral_muKappa_increment_sq_le hK hβ hκ hT₀ hT
  refine ⟨A, hA, fun t ht {f g h} hf hg hh => ?_⟩
  let m := muKappa ρ κ t
  let w (x : Z) := postVel x.1.1 x.1.2 x.2
  let u' (x : Z) := postVelStar x.1.1 x.1.2 x.2
  let d (x : Z) := (m (u' x) - m x.1.2) * Real.sqrt |f x.1.2|
  let X (x : Z) := d x * g x.1.1
  let Y (x : Z) := d x * h (w x)
  have hX : Measurable X := by unfold X d m muKappa u' postVelStar; fun_prop
  have hY : Measurable Y := by unfold Y d m muKappa u' w postVelStar postVel; fun_prop
  have hxx (x : Z) : X x ^ 2 =
      (m (u' x) - m x.1.2) ^ 2 * |f x.1.2| * g x.1.1 ^ 2 := by
    simp only [X, d, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hyy (x : Z) : Y x ^ 2 =
      (m (u' x) - m x.1.2) ^ 2 * |f x.1.2| * h (w x) ^ 2 := by
    simp only [Y, d, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hXY (x : Z) : X x * Y x =
      (m (u' x) - m x.1.2) ^ 2 * |f x.1.2| * g x.1.1 * h (w x) := by
    dsimp only [X, Y, d]
    conv_rhs => rw [← Real.sq_sqrt (abs_nonneg (f x.1.2))]
    ring
  have hx := henergy t ht false hf hg
  have hy := henergy t ht true hf hh
  simp only [Bool.false_eq_true, if_false, if_true] at hx hy
  have h := lintegral_enorm_mul_le_of_sq (μ := K.collisionMeasure) hX hY
    (by simp_rw [hxx]; exact hx) (by simp_rw [hyy]; exact hy)
  simpa only [hXY, m, w, u'] using h

/-- The mixed term pairs the incoming Gaussian difference energy of the
second input with the outgoing test square from (4.7). -/
theorem exists_lintegral_muKappa_increment_mul_testDifference_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ {f g h : V → ℝ},
      Continuous f → Measurable g → Measurable h →
      (∫⁻ x : Z, ‖(muKappa (ρ / 2) (κ / 2) t (postVelStar x.1.1 x.1.2 x.2) -
          muKappa (ρ / 2) (κ / 2) t x.1.2) *
          muKappa (ρ / 2) (κ / 2) t x.1.2 * |f x.1.2| *
          (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) *
          h (postVel x.1.1 x.1.2 x.2)‖ₑ ∂K.collisionMeasure) ≤
        (collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v|) g) ^
          (1 / 2 : ℝ) *
        (A * eLpNorm f 2 (volume : Measure V) * weightedVelocityEnergy (γ + 2 * s) h) ^
          (1 / 2 : ℝ) := by
  have hpos : 0 < ρ / 2 - κ / 2 * T := by linarith
  obtain ⟨A, hA, henergy⟩ := exists_lintegral_muKappa_increment_sq_le hK hβ
    (div_nonneg hκ (by norm_num)) hT₀ hpos
  refine ⟨A, hA, fun t ht {f g h} hf hg hh => ?_⟩
  let m := muKappa (ρ / 2) (κ / 2) t
  let w (x : Z) := postVel x.1.1 x.1.2 x.2
  let u' (x : Z) := postVelStar x.1.1 x.1.2 x.2
  let d (x : Z) := Real.sqrt |f x.1.2|
  let X (x : Z) := m x.1.2 * d x * (g (w x) - g x.1.1)
  let Y (x : Z) := (m (u' x) - m x.1.2) * d x * h (w x)
  have hX : Measurable X := by unfold X d m muKappa w postVel; fun_prop
  have hY : Measurable Y := by unfold Y d m muKappa u' w postVelStar postVel; fun_prop
  have hm (v : V) : m v ^ 2 = muKappa ρ κ t v := by
    simp only [m, muKappa]
    rw [pow_two (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  have hxx (x : Z) : X x ^ 2 = muKappa ρ κ t x.1.2 * |f x.1.2| *
      (g (w x) - g x.1.1) ^ 2 := by
    simp only [X, d, mul_pow, Real.sq_sqrt (abs_nonneg _), hm]
  have hyy (x : Z) : Y x ^ 2 = (m (u' x) - m x.1.2) ^ 2 * |f x.1.2| * h (w x) ^ 2 := by
    simp only [Y, d, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hXY (x : Z) : X x * Y x =
      (m (u' x) - m x.1.2) * m x.1.2 * |f x.1.2| * (g (w x) - g x.1.1) * h (w x) := by
    dsimp only [X, Y, d]
    conv_rhs => rw [← Real.sq_sqrt (abs_nonneg (f x.1.2))]
    ring
  have hy := henergy t ht true hf hh
  simp only [if_true] at hy
  have h := lintegral_enorm_mul_le_of_sq (μ := K.collisionMeasure) hX hY
    (A := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v|) g)
    (by simp_rw [hxx]; exact le_rfl) (by simp_rw [hyy]; exact hy)
  simpa only [hXY, m, w, u'] using h

private theorem map_reverse_collisionPair_eq (K : CollisionKernel 3)
    (hk : Measurable K.kin) (hb : Measurable K.ang) :
    K.collisionMeasure.map (fun x =>
      ((collisionPair x).2.swap, (collisionPair x).1.swap)) =
      K.collisionMeasure.map collisionPair := by
  have hm : Measurable (fun x : Z => ((collisionPair x).2.swap, (collisionPair x).1.swap)) :=
    ((continuous_swap.comp continuous_collisionPair.snd).prodMk
      (continuous_swap.comp continuous_collisionPair.fst)).measurable
  ext E hE
  rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE,
    lintegral_map (measurable_one.indicator hE) hm,
    lintegral_map (measurable_one.indicator hE) continuous_collisionPair.measurable]
  exact lintegral_collisionPair_reverse_eq K hk hb (measurable_one.indicator hE)

/-- The first comparison integral exchanges pre- and post-collisional
velocities and then uses the polar symmetry at fixed incoming partner. -/
theorem exists_enorm_gaussian_first_comparison_term_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ ε > 0, ∀ β : ℝ,
      ∀ {f g h : V → ℝ}, Continuous f → Measurable g → Measurable h →
      let m := muKappa ρ κ t
      let J := K.angularTruncation ε
      let Ψ (x : Z) := (m (postVelStar x.1.1 x.1.2 x.2) - m x.1.2) *
        m x.1.2 * f x.1.2 * g (postVel x.1.1 x.1.2 x.2) * h (postVel x.1.1 x.1.2 x.2)
      Integrable Ψ J.collisionMeasure →
      ‖∫ x, Ψ x ∂J.collisionMeasure‖ₑ ≤
        C * eLpNorm f 2 (volume : Measure V) *
          (weightedVelocityEnergy (γ + 2 * s + 2 * β) g) ^ (1 / 2 : ℝ) *
          (weightedVelocityEnergy (γ + 2 * s - 2 * β) h) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hslice⟩ := exists_enorm_integral_gaussian_midpointIncrement_le
    hK hβ hkin hκ hT₀ hT
  refine ⟨C, hC, ?_⟩
  intro t ht ε hε β f g h hf hg hh m J Ψ hi
  let μ : Measure V := volume
  let ν : Measure (V × S) := μ.prod (sphereMeasure 3)
  let τ : Measure Z := (μ.prod μ).prod (sphereMeasure 3)
  let P (b : (V × V) × (V × V)) :=
    (m b.2.2 - m b.1.2) * m b.1.2 * f b.1.2 * g b.2.1 * h b.2.1
  let R (x : Z) := ((collisionPair x).2.swap, (collisionPair x).1.swap)
  have hR : Continuous R := (continuous_swap.comp continuous_collisionPair.snd).prodMk
    (continuous_swap.comp continuous_collisionPair.fst)
  have hm : Continuous m := by unfold m muKappa; fun_prop
  have hP : Measurable P := by unfold P; fun_prop
  have hb : Measurable J.ang := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have hmap := map_reverse_collisionPair_eq J hk hb
  have he : (∫ x, Ψ x ∂J.collisionMeasure) = ∫ x : Z, P (R x) ∂J.collisionMeasure := by
    change (∫ x : Z, P (collisionPair x) ∂J.collisionMeasure) = _
    rw [← integral_map continuous_collisionPair.aemeasurable hP.aestronglyMeasurable,
      ← hmap, integral_map hR.aemeasurable hP.aestronglyMeasurable]
  have hI : Integrable (fun x => P (R x)) J.collisionMeasure := by
    apply (integrable_map_measure hP.aestronglyMeasurable hR.aemeasurable).1
    rw [hmap]
    exact (integrable_map_measure hP.aestronglyMeasurable
      continuous_collisionPair.aemeasurable).2 hi
  have hp : Integrable (fun x : Z => J.B (x.1.1 - x.1.2) x.2 * P (R x)) τ := by
    simpa only [smul_eq_mul] using (integrable_collisionMeasure_iff J hk hb).1 hI
  let E : V × V ≃ᵐ V × V :=
    { toEquiv := {
        toFun := fun p => (p.2, p.1 - p.2)
        invFun := fun p => (p.1 + p.2, p.1)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
      measurable_toFun := by
        change Measurable (fun p : V × V => (p.2, p.1 - p.2))
        fun_prop
      measurable_invFun := by
        change Measurable (fun p : V × V => (p.1 + p.2, p.1))
        fun_prop }
  let e : Z ≃ᵐ V × (V × S) := (E.prodCongr (MeasurableEquiv.refl S)).trans
    MeasurableEquiv.prodAssoc
  have he₁ : MeasurePreserving e τ (μ.prod ν) :=
    (measurePreserving_prodAssoc μ μ (sphereMeasure 3)).comp
      ((measurePreserving_prod_sub_swap μ μ).prod (MeasurePreserving.id _))
  have he₂ := he₁.symm e
  let D (u : V) (x : V × S) :=
    J.B x.1 x.2 * (m (postVel (u + x.1) u x.2) * f (postVel (u + x.1) u x.2)) *
      (m (u + x.1) - m (postVel (u + x.1) u x.2))
  let U (u : V) := g u * h u
  let ψ (x : V × (V × S)) := U x.1 * D x.1 x.2
  have hEq (x : V × (V × S)) : ψ x =
      J.B ((e.symm x).1.1 - (e.symm x).1.2) (e.symm x).2 * P (R (e.symm x)) := by
    dsimp only [ψ, U, D]
    change _ = J.B (x.1 + x.2.1 - x.1) x.2.2 *
      ((m (x.1 + x.2.1) - m (postVel (x.1 + x.2.1) x.1 x.2.2)) *
        m (postVel (x.1 + x.2.1) x.1 x.2.2) * f (postVel (x.1 + x.2.1) x.1 x.2.2) *
          g x.1 * h x.1)
    rw [add_sub_cancel_left]
    ring
  have hψ : Integrable ψ (μ.prod ν) := by
    rw [funext hEq]
    exact (he₂.integrable_comp_emb e.symm.measurableEmbedding).2 hp
  rw [he, integral_collisionMeasure J hk hb]
  simp only [smul_eq_mul]
  rw [← he₂.integral_comp' (fun x : Z => J.B (x.1.1 - x.1.2) x.2 * P (R x))]
  simp_rw [← hEq]
  rw [integral_prod _ hψ]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  let L := eLpNorm f 2 (volume : Measure V)
  let δ := γ + 2 * s
  have hae : ∀ᵐ u ∂μ, ‖∫ x : V × S, ψ (u, x) ∂ν‖ₑ ≤
      C * L * (ENNReal.ofReal (bracket u ^ δ) * ‖U u‖ₑ) := by
    filter_upwards [hψ.prod_right_ae] with u hu
    change ‖∫ x : V × S, U u * D u x ∂ν‖ₑ ≤ _
    rw [integral_const_mul, enorm_mul]
    by_cases hn : U u = 0
    · simp only [hn, enorm_zero, zero_mul, mul_zero, zero_le]
    · have hD : Integrable (D u) ν :=
        (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hn) (D u)).1 hu
      exact (mul_le_mul_right (hslice t ht ε hε u hf hD) _).trans_eq (by
        dsimp only [L, δ]
        ac_rfl)
  refine (lintegral_mono_ae hae).trans ?_
  have hmU : Measurable fun u => ENNReal.ofReal (bracket u ^ δ) * ‖U u‖ₑ :=
    (continuous_bracket_rpow δ).measurable.ennreal_ofReal.mul ((hg.mul hh).enorm)
  rw [lintegral_const_mul _ hmU]
  let G (v : V) := bracket v ^ ((δ + 2 * β) / 2) * g v
  let H (v : V) := bracket v ^ ((δ - 2 * β) / 2) * h v
  have hG : Measurable G := (continuous_bracket_rpow _).measurable.mul hg
  have hH : Measurable H := (continuous_bracket_rpow _).measurable.mul hh
  have hprod (u : V) : ENNReal.ofReal (bracket u ^ δ) * ‖U u‖ₑ = ‖G u * H u‖ₑ := by
    have he' : G u * H u = bracket u ^ δ * U u := by
      dsimp only [G, H, U]
      rw [mul_mul_mul_comm, ← Real.rpow_add (bracket_pos _)]
      congr 2
      ring
    rw [he']
    simp only [enorm_mul, Real.enorm_of_nonneg (bracket_rpow_nonneg u δ)]
  simp_rw [hprod]
  have h₁ : (∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂μ)
    ≤ weightedVelocityEnergy (δ + 2 * β) g := by
    rw [weightedVelocityEnergy_eq_eLpNorm_sq, eLpNorm_two_sq]
    apply lintegral_mono fun x => ?_
    change ENNReal.ofReal (G x ^ 2) ≤ ‖G x‖ₑ ^ 2
    rw [← ofReal_norm (G x), ← ENNReal.ofReal_pow (norm_nonneg (G x)),
      Real.norm_eq_abs, sq_abs]
  have h₂ : (∫⁻ x, ENNReal.ofReal (H x ^ 2) ∂μ)
    ≤ weightedVelocityEnergy (δ - 2 * β) h := by
    rw [weightedVelocityEnergy_eq_eLpNorm_sq, eLpNorm_two_sq]
    apply lintegral_mono fun x => ?_
    change ENNReal.ofReal (H x ^ 2) ≤ ‖H x‖ₑ ^ 2
    rw [← ofReal_norm (H x), ← ENNReal.ofReal_pow (norm_nonneg (H x)),
      Real.norm_eq_abs, sq_abs]
  exact (mul_le_mul_right (lintegral_enorm_mul_le_of_sq hG hH h₁ h₂) _).trans_eq
    (by dsimp only [L, δ]; ac_rfl)

theorem exists_bracket_rpow_mul_exp_le (p : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : V,
      bracket v ^ p * Real.exp (-(a * ‖v‖ ^ 2)) ≤ C * Real.exp (-(a / 2 * ‖v‖ ^ 2)) := by
  obtain ⟨D, hD, hbound⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le 3 p ha
  let c := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ a
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨D / c, div_nonneg hD hc.le, fun v => ?_⟩
  have hb := hbound 0 v
  have hM : stdMaxwellian 3 v ^ a = c * Real.exp (-(a / 2 * ‖v‖ ^ 2)) := by
    rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
    simp only [c, Nat.cast_ofNat]
    congr 2
    ring
  rw [zero_sub, bracket_neg, bracket_zero, Real.one_rpow, mul_one, hM] at hb
  have he : bracket v ^ p * Real.exp (-(a / 2 * ‖v‖ ^ 2)) ≤ D / c := by
    rw [le_div_iff₀ hc]
    exact hb.trans_eq' (by ring)
  calc
    _ = (bracket v ^ p * Real.exp (-(a / 2 * ‖v‖ ^ 2))) *
        Real.exp (-(a / 2 * ‖v‖ ^ 2)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)

/-- The product of Gaussian and polynomial increments has a full clipped
square of displacement, with the Gaussian at either partner. -/
theorem exists_abs_muKappa_bracket_increment_mul_le {ρ κ T : ℝ}
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ (v u : V) (σ : S),
      0 ≤ ⟪v - u, (σ : V)⟫ →
      let w := postVel v u σ
      let u' := postVelStar v u σ
      |(muKappa ρ κ t u' - muKappa ρ κ t u) * (bracket w ^ β - bracket v ^ β)| ≤
        C * min (‖w - v‖ ^ 2) 1 * bracket v ^ β *
          (Real.exp (-((ρ - κ * T) / 4 * ‖u‖ ^ 2)) +
           Real.exp (-((ρ - κ * T) / 4 * ‖u'‖ ^ 2))) := by
  obtain ⟨A, hA, hG⟩ := exists_muKappa_sub_sq_le_clipped hκ hT₀ hT
  obtain ⟨B, hB, hW⟩ := exists_abs_bracket_increment_clipped β
  let p := max |β - 1| |β|
  let a := (ρ - κ * T) / 2
  obtain ⟨D, hD, hb⟩ := exists_bracket_rpow_mul_exp_le p (a := a) (by positivity)
  refine ⟨Real.sqrt A * B * D, by positivity, fun t ht v u σ hfwd => ?_⟩
  intro w u'
  let d := min ‖w - v‖ 1
  let G (v : V) := Real.exp (-(a * ‖v‖ ^ 2))
  let m := muKappa ρ κ t
  let m₀ := muKappa ρ κ T
  let W (v : V) := bracket v ^ β
  have hd : 0 ≤ d := le_min (norm_nonneg _) zero_le_one
  have hd₂ : d ^ 2 = min (‖w - v‖ ^ 2) 1 := by
    unfold d
    by_cases h : ‖w - v‖ ≤ 1
    · rw [min_eq_left h, min_eq_left (by nlinarith [norm_nonneg (w - v)])]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge h)),
        min_eq_right (by nlinarith [norm_nonneg (w - v), lt_of_not_ge h]), one_pow]
  have hdis : ‖u' - u‖ = ‖w - v‖ := by
    dsimp only [u', w]
    rw [postVelStar_sub_self, norm_neg]
  have hm (z : V) : Real.sqrt (m₀ z) ≤ G z := by
    rw [show m₀ z = Real.exp (-((ρ - κ * T) * (1 + ‖z‖ ^ 2))) from rfl,
      Real.sqrt_eq_rpow, ← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    dsimp only [G, a]
    linarith only [hT]
  have hgauss : |m u' - m u| ≤ Real.sqrt A * d * (G u + G u') := by
    have hs : (m u' - m u) ^ 2 ≤ A * d ^ 2 * (m₀ u' + m₀ u) := by
      rw [hd₂, ← hdis]
      exact hG t ht u u'
    have hsq (z : V) : m₀ z ≤ G z ^ 2 := by
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hm z) 2
      rwa [Real.sq_sqrt (muKappa_pos _ _ _ _).le] at hh
    have hGG : G u' ^ 2 + G u ^ 2 ≤ (G u + G u') ^ 2 := by
      nlinarith only [mul_nonneg (Real.exp_nonneg (-(a * ‖u‖ ^ 2)))
        (Real.exp_nonneg (-(a * ‖u'‖ ^ 2)))]
    apply le_of_pow_le_pow_left₀ two_ne_zero (by unfold G; positivity)
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hA]
    exact hs.trans (mul_le_mul_of_nonneg_left ((add_le_add (hsq u') (hsq u)).trans hGG)
      (mul_nonneg hA (sq_nonneg _)))
  have hWeight (o : Bool) : |W w - W v| ≤
      B * bracket (if o then u' else u) ^ p * W v * d :=
    hW (norm_eq_of_mem_sphere σ) hfwd o
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hgauss (abs_nonneg _)).trans ?_
  let L := |W w - W v|
  change Real.sqrt A * d * (G u + G u') * L ≤ _
  have hEach (o : Bool) : G (if o then u' else u) * L ≤
      B * D * Real.exp (-(a / 2 * ‖if o then u' else u‖ ^ 2)) * W v * d := by
    let y := if o then u' else u
    have h := mul_le_mul_of_nonneg_left (hWeight o) (Real.exp_nonneg (-(a * ‖y‖ ^ 2)))
    refine h.trans ?_
    change G y * (B * bracket y ^ p * W v * d) ≤ _
    calc
      _ = B * (bracket y ^ p * G y) * (W v * d) := by ring
      _ ≤ B * (D * Real.exp (-(a / 2 * ‖y‖ ^ 2))) * (W v * d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb y) hB)
          (mul_nonneg (bracket_rpow_nonneg _ _) hd)
      _ = _ := by ring
  have he₀ := hEach false
  have he₁ := hEach true
  simp only [Bool.false_eq_true, if_false, if_true] at he₀ he₁
  rw [mul_assoc, add_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add he₀ he₁)
    (mul_nonneg (Real.sqrt_nonneg _) hd)).trans_eq ?_
  rw [← hd₂]
  change _ = Real.sqrt A * B * D * d ^ 2 * W v *
    (Real.exp (-((ρ - κ * T) / 4 * ‖u‖ ^ 2)) + Real.exp (-((ρ - κ * T) / 4 * ‖u'‖ ^ 2)))
  have he : a / 2 = (ρ - κ * T) / 4 := by dsimp only [a]; ring
  rw [he]
  ring

/-- The clipped Gaussian moment paired with an incoming and an outgoing
test, controlled by the product of their weighted L² norms. -/
theorem exists_lintegral_clipped_gaussian_mixed_test_le
    {K : CollisionKernel 3} {s γ a : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (ha : 0 < a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (o : Bool) {f g h : V → ℝ},
      Continuous f → Measurable g → Measurable h →
      (∫⁻ x : Z, ENNReal.ofReal (min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 *
        Real.exp (-(a * ‖if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2‖ ^ 2)) *
        |f x.1.2| * |g x.1.1| * |h (postVel x.1.1 x.1.2 x.2)|) ∂K.collisionMeasure) ≤
      C * eLpNorm f 2 (volume : Measure V) *
        (weightedVelocityEnergy (γ + 2 * s) g) ^ (1 / 2 : ℝ) *
        (weightedVelocityEnergy (γ + 2 * s) h) ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA, hbound⟩ := exists_lintegral_clipped_gaussian_test_le hK hβ ha
  refine ⟨A, hA, fun o {f g h} hf hg hh => ?_⟩
  let v' (x : Z) := postVel x.1.1 x.1.2 x.2
  let u' (x : Z) := postVelStar x.1.1 x.1.2 x.2
  let M (x : Z) := min (‖v' x - x.1.1‖ ^ 2) 1 *
    Real.exp (-(a * ‖if o then u' x else x.1.2‖ ^ 2)) * |f x.1.2|
  let X (x : Z) := Real.sqrt (M x) * g x.1.1
  let Y (x : Z) := Real.sqrt (M x) * h (v' x)
  have hM (x : Z) : 0 ≤ M x := mul_nonneg
    (mul_nonneg (le_min (sq_nonneg _) zero_le_one) (Real.exp_nonneg _)) (abs_nonneg _)
  have hMm : Measurable M := by
    cases o <;> simp only [M, Bool.false_eq_true, if_false, if_true] <;>
      simp only [v', u', postVel, postVelStar] <;> fun_prop
  have hXm : Measurable X := by unfold X; fun_prop
  have hYm : Measurable Y := by unfold Y v' postVel; fun_prop
  have hX (x : Z) : X x ^ 2 = M x * g x.1.1 ^ 2 := by
    simp only [X, mul_pow, Real.sq_sqrt (hM x)]
  have hY (x : Z) : Y x ^ 2 = M x * h (v' x) ^ 2 := by
    simp only [Y, mul_pow, Real.sq_sqrt (hM x)]
  have hXY (x : Z) : ‖X x * Y x‖ₑ =
      ENNReal.ofReal (M x * |g x.1.1| * |h (v' x)|) := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    simp only [X, Y, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    congr 1
    calc
      _ = (Real.sqrt (M x)) ^ 2 * |g x.1.1| * |h (v' x)| := by ring
      _ = _ := by rw [Real.sq_sqrt (hM x)]
  have hG := hbound o false hf hg
  have hH := hbound o true hf hh
  simp only [Bool.false_eq_true, if_false, if_true] at hG hH
  have he := lintegral_enorm_mul_le_of_sq (μ := K.collisionMeasure) hXm hYm
    (by simp_rw [hX]; exact hG) (by simp_rw [hY]; exact hH)
  simp_rw [hXY] at he
  refine he.trans_eq ?_
  let N := A * eLpNorm f 2 (volume : Measure V)
  let q : ℝ := 1 / 2
  have hq : 0 ≤ q := by norm_num [q]
  change (N * _) ^ q * (N * _) ^ q = _
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq]
  calc
    _ = (N ^ q * N ^ q) * (weightedVelocityEnergy (γ + 2 * s) g) ^ q *
        (weightedVelocityEnergy (γ + 2 * s) h) ^ q := by ac_rfl
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg q q hq hq, show q + q = 1 by norm_num [q],
        ENNReal.rpow_one]

/-- Conjugating the two tests by opposite polynomial powers changes the
modified comparison by a term controlled by two weighted L² norms. -/
theorem exists_lintegral_muKappa_bracket_increment_mul_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) (β : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ {f g h : V → ℝ},
      Continuous f → Measurable g → Measurable h →
      (∫⁻ x : Z, ‖(muKappa ρ κ t (postVelStar x.1.1 x.1.2 x.2) - muKappa ρ κ t x.1.2) *
        (bracket (postVel x.1.1 x.1.2 x.2) ^ β - bracket x.1.1 ^ β) * f x.1.2 *
        g x.1.1 * h (postVel x.1.1 x.1.2 x.2)‖ₑ ∂K.collisionMeasure) ≤
      C * eLpNorm f 2 (volume : Measure V) *
        (weightedVelocityEnergy (γ + 2 * s + 2 * β) g) ^ (1 / 2 : ℝ) *
        (weightedVelocityEnergy (γ + 2 * s) h) ^ (1 / 2 : ℝ) := by
  obtain ⟨R, hR, hk, _, hμ, _⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨A, hA, hpt⟩ := exists_abs_muKappa_bracket_increment_mul_le hκ hT₀ hT β
  let a := (ρ - κ * T) / 4
  obtain ⟨B, hB, hbound⟩ := exists_lintegral_clipped_gaussian_mixed_test_le hR hβ
    (show 0 < a by dsimp only [a]; positivity)
  refine ⟨ENNReal.ofReal A * (B + B), by finiteness, fun t ht {f g h} hf hg hh => ?_⟩
  rw [hμ]
  let G (v : V) := bracket v ^ β * g v
  have hG : Measurable G := (continuous_bracket_rpow β).measurable.mul hg
  let v' (x : Z) := postVel x.1.1 x.1.2 x.2
  let u' (x : Z) := postVelStar x.1.1 x.1.2 x.2
  let Q (x : Z) := min (‖v' x - x.1.1‖ ^ 2) 1
  let M (o : Bool) (x : Z) := Real.exp (-(a * ‖if o then u' x else x.1.2‖ ^ 2))
  let F (o : Bool) (x : Z) := ENNReal.ofReal
    (Q x * M o x * |f x.1.2| * |G x.1.1| * |h (v' x)|)
  have hF (o : Bool) : Measurable (F o) := by
    cases o <;> simp only [F, Q, M, Bool.false_eq_true, if_false, if_true] <;>
      simp only [v', u', postVel, postVelStar] <;> fun_prop
  have hForward := JFA.collisionMeasure_ae_forward R hk hR.measurable_angular
    hR.forward_supported
  have hae : ∀ᵐ x : Z ∂ R.collisionMeasure,
      ‖(muKappa ρ κ t (u' x) - muKappa ρ κ t x.1.2) *
        (bracket (v' x) ^ β - bracket x.1.1 ^ β) * f x.1.2 * g x.1.1 * h (v' x)‖ₑ ≤
      ENNReal.ofReal A * (F false x + F true x) := by
    filter_upwards [hForward] with x hx
    have hpt' := hpt t ht x.1.1 x.1.2 x.2 hx
    simp only [abs_mul] at hpt'
    have hQ (x : Z) : 0 ≤ Q x := le_min (sq_nonneg _) zero_le_one
    have hM (o : Bool) (x : Z) : 0 ≤ M o x := Real.exp_nonneg _
    have hn (o : Bool) : 0 ≤ Q x * M o x * |f x.1.2| * |G x.1.1| * |h (v' x)| := by
      positivity
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_add (hn false) (hn true),
      ← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    simp only [abs_mul, G, abs_of_nonneg (bracket_rpow_nonneg _ _)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpt' (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)).trans_eq ?_
    simp only [Q, M, v', u', Bool.false_eq_true, if_false, if_true, a]
    ring
  change (∫⁻ x : Z, ‖(muKappa ρ κ t (u' x) - muKappa ρ κ t x.1.2) *
    (bracket (v' x) ^ β - bracket x.1.1 ^ β) * f x.1.2 * g x.1.1 * h (v' x)‖ₑ
    ∂ R.collisionMeasure) ≤ _
  refine (lintegral_mono_ae hae).trans ?_
  change (∫⁻ x, ENNReal.ofReal A * (F false + F true) x ∂ R.collisionMeasure) ≤ _
  rw [lintegral_const_mul _ ((hF false).add (hF true))]
  simp only [Pi.add_apply]
  rw [lintegral_add_left (hF false)]
  have he : weightedVelocityEnergy (γ + 2 * s) G =
      weightedVelocityEnergy (γ + 2 * s + 2 * β) g := by
    unfold weightedVelocityEnergy
    apply lintegral_congr
    intro x
    dsimp only [G]
    rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (bracket_pos _).le,
      ← mul_assoc, ← Real.rpow_add (bracket_pos _)]
    congr 3
    ring
  have hF' (o : Bool) : (∫⁻ x, F o x ∂ R.collisionMeasure) ≤
      B * eLpNorm f 2 (volume : Measure V) *
        (weightedVelocityEnergy (γ + 2 * s + 2 * β) g) ^ (1 / 2 : ℝ) *
        (weightedVelocityEnergy (γ + 2 * s) h) ^ (1 / 2 : ℝ) := by
    simpa only [F, Q, M, v', u', he] using hbound o hf hG hh
  exact (mul_le_mul_right (add_le_add (hF' false) (hF' true)) _).trans_eq
    (by ring)

end KineticTheory.Boltzmann.AMUXY.ARMA
