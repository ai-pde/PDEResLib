import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorMoment
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.WeightCommutator
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.GaussianIntegration

/-! # Gaussian angular bounds for the commutator term with a multiplier difference -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × S
/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3

/-- AMUXY JFA 2012, Proposition 3.13, test factors `D₁` and `D₂`.
The clipped angular moment with either Gaussian partner gives the
`L²_{s+γ/2}` test weight. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_gaussian_clippedTestEnergy_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (outgoing : Bool) {h : V → ℝ}, Measurable h →
      (∫⁻ x : Z, ENNReal.ofReal (M (if outgoing then postVelStar x.1.1 x.1.2 x.2 else x.1.2) ^ ρ *
        min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 * h x.1.1 ^ 2)
        ∂K.collisionMeasure) ≤ A * weightedVelocityEnergy (γ + 2 * s) h := by
  obtain ⟨R, hR, hk, hp, he, _⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨C, hC⟩ := hR.exists_angular_tail_bound
  have hγ : -(3 : ℝ) < γ + 2 * s := by linarith [hR.neg_three_lt_gamma, hR.s_pos]
  obtain ⟨A, hA, hIn⟩ := hC.exists_lintegral_min_mul_gaussian_le (by decide)
    hR.s_lt_one (by simpa only [Nat.cast_ofNat] using hγ) hp
    (ρ := ρ / 2) (by positivity)
  obtain ⟨B, hB, hOut⟩ := hC.exists_lintegral_min_mul_postGaussian_le hR.forward_supported
    (by decide) hR.s_pos.le hR.s_lt_one (by simpa only [Nat.cast_ofNat] using hγ) hp
    (ρ := ρ / 2) (by positivity)
  let c : ℝ := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ ρ
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hM (w : V) : M w ^ ρ = c * Real.exp (-((ρ / 2) * ‖w‖ ^ 2)) := by
    rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
    dsimp only [c]
    congr 2
    ring
  refine ⟨ENNReal.ofReal c * (A + B), by finiteness, fun o {h} hh => ?_⟩
  rw [he]
  let Y (v u : V) (σ : S) := if o then postVel v u σ else v
  let F (x : Z) := ENNReal.ofReal (Real.exp (-((ρ / 2) * ‖Y x.1.1 x.1.2 x.2‖ ^ 2)) *
      min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 * h x.1.2 ^ 2)
  let G (p : (V × V) × (V × V)) := ENNReal.ofReal (M (if o then p.2.2 else p.1.2) ^ ρ *
      min (‖p.2.1 - p.1.1‖ ^ 2) 1 * h p.1.1 ^ 2)
  have hG : Measurable G := by
    cases o <;> simp only [G, Bool.false_eq_true, if_false, if_true] <;>
      simp only [stdMaxwellian_def] <;> fun_prop
  change (∫⁻ x : Z, G (collisionPair x) ∂(R.collisionMeasure)) ≤ _
  rw [lintegral_collisionPair_swap_labels R hk hR.measurable_angular hG]
  have hEq (x : Z) : G ((collisionPair x).1.swap, (collisionPair x).2.swap)
    = ENNReal.ofReal c * F x := by
    dsimp only [G, F, Y, collisionPair, Prod.fst_swap, Prod.snd_swap]
    rw [hM, postVelStar_sub_self, norm_neg, ← ENNReal.ofReal_mul hc]
    congr 1
    ring
  simp_rw [hEq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hbound (u : V) : (∫⁻ v : V, ∫⁻ σ : S,
      ENNReal.ofReal (R.B (v - u) σ * min (‖postVel v u σ - v‖ ^ 2) 1 *
        Real.exp (-((ρ / 2) * ‖Y v u σ‖ ^ 2))) ∂sphereMeasure 3) ≤
        (A + B) * ENNReal.ofReal (bracket u ^ (γ + 2 * s)) := by
    cases o
    · let P (v : V) := ∫⁻ σ : S, ENNReal.ofReal (R.B (v - u) σ *
        min (‖postVel v u σ - v‖ ^ 2) 1 * Real.exp (-((ρ / 2) * ‖v‖ ^ 2))) ∂sphereMeasure 3
      change (∫⁻ v, P v) ≤ _
      rw [← lintegral_add_right_eq_self P u]
      simp only [P, add_sub_cancel_right, postVel_sub_self_eq_neg, norm_neg]
      exact (hIn u).trans (mul_le_mul_left le_self_add _)
    · exact (hOut u).trans (mul_le_mul_left le_add_self _)
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  -- Apply the existing incoming-partner slice integration to the test squared.
  let U (x : Z) := min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 *
    Real.exp (-((ρ / 2) * ‖Y x.1.1 x.1.2 x.2‖ ^ 2))
  have hm : Measurable U := by
    cases o <;> simp only [U, Y, Bool.false_eq_true, if_false, if_true]
      <;> unfold postVel <;> fun_prop
  have hu (x : Z) : 0 ≤ U x := mul_nonneg (le_min (sq_nonneg _) zero_le_one) (Real.exp_nonneg _)
  have hs (u : V) : (∫⁻ v : V, ∫⁻ σ : S, ENNReal.ofReal (R.B (v - u) σ * U ((v, u), σ))
      ∂sphereMeasure 3) ≤ (A + B) * ENNReal.ofReal (bracket u ^ (γ + 2 * s)) := by
    simp only [U, ← mul_assoc]
    exact hbound u
  have hF : ∀ x, F x = ENNReal.ofReal (U x * h x.1.2 ^ 2) := by intro x; unfold F U; congr 1; ring
  simp_rw [hF]
  exact lintegral_mul_partner_sq_le_of_slice_le R hk hR.measurable_angular hm hu hs hh

/-- AMUXY JFA 2012, §3.4. Away from local relative speeds the pure
kinetic power is bounded by a multiple of the regularized power. -/
theorem NonCutoff.IsPowerLawNonCutoff.lintegral_far_le_regularized
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {F : Z → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : Z in {x | 1 < ‖x.1.1 - x.1.2‖}, F x ∂K.collisionMeasure) ≤
      ENNReal.ofReal ((2 : ℝ) ^ |γ|) * ∫⁻ x, F x ∂(K.regularizedPower γ).collisionMeasure := by
  obtain ⟨J, hJ, hj, hkin, he, hang⟩ := hK.exists_kinetic_representative_eq_ang
  rw [he]
  let R := K.regularizedPower γ
  let μ : Measure Z := (volume.prod volume).prod (sphereMeasure 3)
  let P (T : CollisionKernel 3) (x : Z) := ENNReal.ofReal (T.B (x.1.1 - x.1.2) x.2)
  let A : Set Z := {x | 1 < ‖x.1.1 - x.1.2‖}
  let D := ENNReal.ofReal ((2 : ℝ) ^ |γ|)
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have hkr : Measurable R.kin := by
    change Measurable (fun r : ℝ => (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  have hm (T : CollisionKernel 3) (hk : Measurable T.kin) (hb : Measurable T.ang)
    : Measurable (P T) :=
    (T.measurable_B_comp hk hb (by fun_prop)
      (measurable_subtype_coe.comp measurable_snd)).ennreal_ofReal
  have hJm := hm J hj hJ.measurable_angular
  have hRm := hm R hkr hK.measurable_angular
  change (∫⁻ x in A, F x ∂μ.withDensity (P J)) ≤ D * ∫⁻ x, F x ∂μ.withDensity (P R)
  rw [← lintegral_indicator hA, lintegral_withDensity_eq_lintegral_mul _ hJm (hF.indicator hA),
    lintegral_withDensity_eq_lintegral_mul _ hRm hF, ← lintegral_const_mul _ (hRm.mul hF)]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ A
  · simp only [Pi.mul_apply, indicator_of_mem hx]
    refine (mul_le_mul_left ?_ _).trans_eq (mul_assoc _ _ _)
    have hr : 1 < ‖x.1.1 - x.1.2‖ := hx
    let z := x.1.1 - x.1.2
    have hz : 0 < ‖z‖ := zero_lt_one.trans hr
    have hpow := norm_rpow_le_mul_bracket_of_one_le hr.le γ
    have hkR : R.kin ‖z‖ = bracket z ^ γ := by
      simp only [R, CollisionKernel.regularizedPower, bracket_rpow_eq]
    change ENNReal.ofReal (J.B z x.2) ≤ ENNReal.ofReal ((2 : ℝ) ^ |γ|) * ENNReal.ofReal (R.B z x.2)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), CollisionKernel.B,
      CollisionKernel.B, hkin _ hz.le, hkR]
    exact ENNReal.ofReal_le_ofReal (by
      simp only [R, CollisionKernel.regularizedPower, hang, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hpow (K.ang_nonneg _))
  · simp only [Pi.mul_apply, indicator_of_notMem hx, mul_zero]
    exact bot_le

private theorem AMUXY.JFA.enorm_gaussian_partnerDifference_le (m₀ : V → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hDiff : ∀ a b : V, (m₀ a - m₀ b) ^ 2 ≤
      E * min (‖a - b‖ ^ 2) 1 * (M a ^ (1 / 2 : ℝ) + M b ^ (1 / 2 : ℝ)))
    (ℓ : ℝ) (f g h : V → ℝ) (x : Z) :
    let w := postVel x.1.1 x.1.2 x.2
    let y (o : Bool) := if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2
    let q (b : ℝ) (o : Bool) := M (y o) ^ b
    let m := min (‖w - x.1.1‖ ^ 2) 1
    let d := bracket w ^ ℓ - bracket x.1.1 ^ ℓ
    let X (o : Bool) := q (1 / 8) o * d * f x.1.2 * g x.1.1
    let Y (o : Bool) := q (1 / 8) o * Real.sqrt m * h x.1.1
    ‖(m₀ (y true) - m₀ (y false)) * d * f x.1.2 * g x.1.1 * h x.1.1‖ₑ ≤
      ENNReal.ofReal (Real.sqrt E) * (‖X false‖ₑ * ‖Y false‖ₑ + ‖X true‖ₑ * ‖Y true‖ₑ) := by
  intro w y q m d X Y
  have hm : 0 ≤ m := le_min (sq_nonneg _) zero_le_one
  have hq (b : ℝ) (o : Bool) : 0 ≤ q b o := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  have hsq (b : ℝ) (o : Bool) : q b o ^ 2 = q (2 * b) o := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos _).le, Nat.cast_ofNat, mul_comm]
  have hδ : ‖y true - y false‖ = ‖w - x.1.1‖ := by
    change ‖postVelStar x.1.1 x.1.2 x.2 - x.1.2‖ = ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖
    rw [postVelStar_sub_self, norm_neg]
  have hsq' := hDiff (y true) (y false)
  rw [hδ] at hsq'
  have hB : |m₀ (y true) - m₀ (y false)| ≤
      Real.sqrt E * Real.sqrt (m) * (q (1 / 4) false + q (1 / 4) true) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (add_nonneg (hq _ _) (hq _ _)))
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hE, Real.sq_sqrt (hm)]
    have hfq : q (1 / 4) false ^ 2 = q (1 / 2) false := by
      rw [hsq]; norm_num
    have htq : q (1 / 4) true ^ 2 = q (1 / 2) true := by
      rw [hsq]; norm_num
    have hprod := mul_nonneg (hq (1 / 4) false) (hq (1 / 4) true)
    have hsum : q (1 / 2) true + q (1 / 2) false ≤
        (q (1 / 4) false + q (1 / 4) true) ^ 2 := by
      rw [add_sq, hfq, htq]
      linarith
    exact hsq'.trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg hE (hm)))
  let Q := ‖d‖ₑ * ‖f x.1.2‖ₑ * ‖g x.1.1‖ₑ * ‖h x.1.1‖ₑ
  let T := ENNReal.ofReal (Real.sqrt (m)) * Q
  have hXY (o : Bool) : ‖X o‖ₑ * ‖Y o‖ₑ = ENNReal.ofReal (q (1 / 4) o) * T := by
    simp only [X, Y, enorm_mul, Real.enorm_of_nonneg (hq _ _),
      Real.enorm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ = (ENNReal.ofReal (q (1 / 8) o) * ENNReal.ofReal (q (1 / 8) o)) * T := by
        unfold T Q
        ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (hq _ _), ← pow_two, hsq]
        norm_num
  rw [hXY, hXY]
  simp only [enorm_mul]
  have he := ENNReal.ofReal_le_ofReal hB
  rw [← ofReal_norm (m₀ (y true) - m₀ (y false)), Real.norm_eq_abs]
  calc
    _ = ENNReal.ofReal |m₀ (y true) - m₀ (y false)| * Q := by unfold Q; ac_rfl
    _ ≤ ENNReal.ofReal (Real.sqrt E * Real.sqrt (m) *
          (q (1 / 4) false + q (1 / 4) true)) * Q := mul_le_mul_left he _
    _ = _ := by
      rw [ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
        ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_add (hq _ _) (hq _ _)]
      unfold T
      simp only [add_mul, mul_add]
      ac_rfl

private theorem AMUXY.JFA.lintegral_pairSum_le {μ : Measure Z} {U V' : Z → ℝ≥0∞}
    (hU : Measurable U) (hV : Measurable V') {D A B : ℝ≥0∞}
    (h₁ : (∫⁻ x, U x ∂μ) ≤ A * B) (h₂ : (∫⁻ x, V' x ∂μ) ≤ A * B) :
    (∫⁻ x, D * (U x + V' x) ∂μ) ≤ D * (A + A) * B := by
  have hm : Measurable (fun x => U x + V' x) := hU.add hV
  rw [lintegral_const_mul _ hm, lintegral_add_left hU, mul_assoc, add_mul]
  exact mul_le_mul_right (add_le_add h₁ h₂) D

private theorem AMUXY.JFA.measurable_far_gaussian_factors (ℓ : ℝ) {f g h : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    let w (x : Z) := postVel x.1.1 x.1.2 x.2
    let y (o : Bool) (x : Z) := if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2
    let q (b : ℝ) (o : Bool) (x : Z) := M (y o x) ^ b
    let m (x : Z) := min (‖w x - x.1.1‖ ^ 2) 1
    let d (x : Z) := bracket (w x) ^ ℓ - bracket x.1.1 ^ ℓ
    let X (o : Bool) (x : Z) := q (1 / 8) o x * d x * f x.1.2 * g x.1.1
    let Y (o : Bool) (x : Z) := q (1 / 8) o x * Real.sqrt (m x) * h x.1.1
    (∀ o, Measurable (X o)) ∧ (∀ o, Measurable (Y o)) := by
  intro w y q m d X Y
  have hw : Continuous w := by unfold w postVel; fun_prop
  have hd : Measurable d := ((continuous_bracket_rpow _).comp hw).measurable.sub
    ((continuous_bracket_rpow _).measurable.comp (measurable_fst.comp measurable_fst))
  have hqM (b : ℝ) (o : Bool) : Measurable (q b o) := by
    have hy : Continuous (y o) := by
      cases o
      · exact continuous_snd.comp continuous_fst
      · change Continuous (fun x : Z => postVelStar x.1.1 x.1.2 x.2)
        unfold postVelStar
        fun_prop
    exact ((continuous_maxwellian.comp hy).rpow_const
      (fun x => Or.inl (stdMaxwellian_pos _).ne')).measurable
  have hX (o : Bool) : Measurable (X o) := by
    exact (((hqM _ _).mul hd).mul (hf.comp (measurable_snd.comp measurable_fst))).mul
      (hg.comp (measurable_fst.comp measurable_fst))
  have hY (o : Bool) : Measurable (Y o) := by
    have hm' : Measurable m := by unfold m; fun_prop
    exact (((hqM _ _).mul (Real.continuous_sqrt.measurable.comp hm')).mul
      (hh.comp (measurable_fst.comp measurable_fst)))
  exact ⟨hX, hY⟩

/-- AMUXY JFA 2012, Proposition 3.13, the large-relative-speed term with
a Gaussian multiplier difference. Its test factor needs only weighted `L²`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_far_background_commutatorDifference_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (m₀ : V → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hDiff : ∀ a b : V, (m₀ a - m₀ b) ^ 2 ≤
      E * min (‖a - b‖ ^ 2) 1 * (M a ^ (1 / 2 : ℝ) + M b ^ (1 / 2 : ℝ))) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : V → ℝ) := (weightedVelocityEnergy b f) ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ x : Z in {x | 1 < ‖x.1.1 - x.1.2‖},
        ‖(m₀ (postVelStar x.1.1 x.1.2 x.2) - m₀ x.1.2) *
        (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
        f x.1.2 * g x.1.1 * h x.1.1‖ₑ ∂K.collisionMeasure) ≤
        D * (if 0 ≤ β then L β f * L (a + β) g
          else min (L 0 f * L (a + β) g) (L β f * L a g)) * L β h := by
  intro β a L
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  obtain ⟨A, hA, hInput⟩ := exists_lintegral_regularized_gaussian_weightIncrement_sq_mul_le
    hC hK.forward_supported hK.s_pos.le hK.s_lt_one γ ℓ hℓ (ρ := 1 / 4) (by norm_num)
  obtain ⟨B, hB, hTest⟩ := hK.exists_lintegral_gaussian_clippedTestEnergy_le
    (ρ := 1 / 4) (by norm_num)
  let p : ℝ := 1 / 2
  have hp : 0 ≤ p := by norm_num [p]
  let U := ENNReal.ofReal ((2 : ℝ) ^ |γ|) * A
  let V₀ := U ^ p * B ^ p
  let D := ENNReal.ofReal (Real.sqrt E) * (V₀ + V₀)
  have hU : U ≠ ⊤ := by unfold U; finiteness
  have hV₀ : V₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp hU)
    (ENNReal.rpow_ne_top_of_nonneg hp hB)
  refine ⟨D, by unfold D; finiteness, fun {f g h} hf hg hh => ?_⟩
  let μ := K.collisionMeasure.restrict {x : Z | 1 < ‖x.1.1 - x.1.2‖}
  let w (x : Z) := postVel x.1.1 x.1.2 x.2
  let y (o : Bool) (x : Z) := if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2
  let q (b : ℝ) (o : Bool) (x : Z) := M (y o x) ^ b
  let m (x : Z) := min (‖w x - x.1.1‖ ^ 2) 1
  let d (x : Z) := bracket (w x) ^ ℓ - bracket x.1.1 ^ ℓ
  let X (o : Bool) (x : Z) := q (1 / 8) o x * d x * f x.1.2 * g x.1.1
  let Y (o : Bool) (x : Z) := q (1 / 8) o x * Real.sqrt (m x) * h x.1.1
  have hm (x : Z) : 0 ≤ m x := le_min (sq_nonneg _) zero_le_one
  have hq (b : ℝ) (o : Bool) (x : Z) : 0 ≤ q b o x := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  have hsq (b : ℝ) (o : Bool) (x : Z) : q b o x ^ 2 = q (2 * b) o x := by
    unfold q
    rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos _).le, Nat.cast_ofNat, mul_comm]
  obtain ⟨hX, hY⟩ := measurable_far_gaussian_factors ℓ hf hg hh
  let I := if 0 ≤ β then weightedVelocityEnergy β f * weightedVelocityEnergy (a + β) g
    else min (weightedVelocityEnergy 0 f * weightedVelocityEnergy (a + β) g)
      (weightedVelocityEnergy β f * weightedVelocityEnergy a g)
  have hXX (o : Bool) : (∫⁻ x, ‖X o x‖ₑ ^ (2 : ℝ) ∂μ) ≤ U * I := by
    refine (hK.lintegral_far_le_regularized (F := fun x => ‖X o x‖ₑ ^ (2 : ℝ))
      ((hX o).enorm.pow_const _)).trans ?_
    have he (x : Z) : ‖X o x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (q (1 / 4) o x * d x ^ 2 *
        (f x.1.2 ^ 2 * g x.1.1 ^ 2)) := by
      rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.norm_eq_abs, sq_abs]
      congr 1
      simp only [X, mul_pow, hsq]
      norm_num
      ring
    simp_rw [he]
    exact (mul_le_mul_right (hInput o hf hg) _).trans_eq (mul_assoc _ _ _).symm
  have hYY (o : Bool) : (∫⁻ x, ‖Y o x‖ₑ ^ (2 : ℝ) ∂μ) ≤ B * weightedVelocityEnergy β h := by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    have he (x : Z) : ‖Y o x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (q (1 / 4) o x * m x * h x.1.1 ^ 2) := by
      rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.norm_eq_abs, sq_abs]
      congr 1
      simp only [Y, mul_pow, hsq, Real.sq_sqrt (hm x)]
      norm_num
    simp_rw [he]
    exact hTest o hh
  have hI : I ^ p = if 0 ≤ β then L β f * L (a + β) g
      else min (L 0 f * L (a + β) g) (L β f * L a g) := by
    have hm {x y : ℝ≥0∞} : (min x y) ^ p = min (x ^ p) (y ^ p) :=
      Monotone.map_min (fun _ _ h => ENNReal.rpow_le_rpow h hp)
    unfold I L
    split_ifs <;> simp only [hm, ENNReal.mul_rpow_of_nonneg _ _ hp, p]
  have hs (o : Bool) : (∫⁻ x, ‖X o x‖ₑ * ‖Y o x‖ₑ ∂μ) ≤ V₀ * I ^ p * L β h := by
    have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hX o).enorm.aemeasurable (hY o).enorm.aemeasurable
    refine hc.trans ((mul_le_mul' (ENNReal.rpow_le_rpow (hXX o) hp)
      (ENNReal.rpow_le_rpow (hYY o) hp)).trans_eq ?_)
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hp, V₀, L, p]
    ac_rfl
  have hpnt (x : Z) : ‖(m₀ (y true x) - m₀ (y false x)) * d x *
        f x.1.2 * g x.1.1 * h x.1.1‖ₑ ≤ ENNReal.ofReal (Real.sqrt E) *
        (‖X false x‖ₑ * ‖Y false x‖ₑ + ‖X true x‖ₑ * ‖Y true x‖ₑ) :=
    enorm_gaussian_partnerDifference_le m₀ hE hDiff ℓ f g h x
  rw [← hI]
  have hmeas (o : Bool) : Measurable (fun x => ‖X o x‖ₑ * ‖Y o x‖ₑ) :=
    (hX o).enorm.mul (hY o).enorm
  refine (lintegral_mono hpnt).trans ((lintegral_pairSum_le
    (hmeas false) (hmeas true) ((hs false).trans_eq (mul_assoc _ _ _))
    ((hs true).trans_eq (mul_assoc _ _ _))).trans_eq ?_)
  unfold D
  simp only [add_mul, mul_add, mul_assoc]

/-- The Gaussian multiplier difference in Proposition 3.13. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_far_gaussian_commutatorDifference_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : V → ℝ) := (weightedVelocityEnergy b f) ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ x : Z in {x | 1 < ‖x.1.1 - x.1.2‖},
        ‖(M (postVelStar x.1.1 x.1.2 x.2) ^ (1 / 2 : ℝ) - M x.1.2 ^ (1 / 2 : ℝ)) *
        (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
        f x.1.2 * g x.1.1 * h x.1.1‖ₑ ∂K.collisionMeasure) ≤
        D * (if 0 ≤ β then L β f * L (a + β) g
          else min (L 0 f * L (a + β) g) (L β f * L a g)) * L β h := by
  obtain ⟨E, hE, hDiff⟩ := exists_stdMaxwellian_rpow_sub_sq_le_min (d := 3)
    (a := 1 / 2) (by norm_num)
  exact hK.exists_lintegral_far_background_commutatorDifference_le ℓ hℓ
    (fun v : V => M v ^ (1 / 2 : ℝ)) hE (fun a b => hDiff b a)

end KineticTheory.Boltzmann
