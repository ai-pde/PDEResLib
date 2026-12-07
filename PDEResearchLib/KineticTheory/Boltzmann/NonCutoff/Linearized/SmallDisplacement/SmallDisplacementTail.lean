import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.SmallDisplacement.SmallDisplacementFrequency

/-! # The outgoing diagonal on an annular displacement window -/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal Classical

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1
/-- An ordered pair of velocities. -/
local notation "P" => Vel d × Vel d

/-- On a displacement window with minimum jump R, the outgoing squared test with incoming
partner in the unit ball is dominated by the incoming squared test with partner radius at
least R − 1. This swaps in the Gaussian tail of the partner without estimating a gain kernel. -/
theorem lintegral_displacementWindow_outgoing_sq_le (q θ₀ R hi : ℝ)
    {g : Vel d → ℝ} (hg : Measurable g) :
    (∫⁻ x : Z, (if ‖x.1.2‖ ≤ 1 then
        ENNReal.ofReal (perturbationTest g (collisionPair x).2 ^ 2) else 0)
      ∂displacementWindowMeasure q θ₀ R hi) ≤
    ∫⁻ x : Z, (if R - 1 ≤ ‖x.1.2‖ then
        ENNReal.ofReal (perturbationTest g (collisionPair x).1 ^ 2) else 0)
      ∂displacementWindowMeasure q θ₀ R hi := by
  let F (p : P × P) : ℝ≥0∞ :=
    if ‖p.2.2‖ ≤ 1 then ENNReal.ofReal (perturbationTest g p.1 ^ 2) else 0
  let G (p : P × P) : ℝ≥0∞ :=
    if R - 1 ≤ ‖p.1.2‖ then ENNReal.ofReal (perturbationTest g p.1 ^ 2) else 0
  have htest : Measurable (fun p : P => ENNReal.ofReal (perturbationTest g p ^ 2)) := by
    have ha : Measurable (fun v : Vel d => Real.sqrt (stdMaxwellian d v)) :=
      continuous_maxwellian.sqrt.measurable
    exact (((ha.comp measurable_snd).mul (hg.comp measurable_fst)).pow_const 2).ennreal_ofReal
  have hF : Measurable F := Measurable.ite (measurableSet_le
    (continuous_snd.snd.norm.measurable) measurable_const)
    (htest.comp measurable_fst) measurable_const
  have hG : Measurable G := Measurable.ite (measurableSet_le measurable_const
    (continuous_fst.snd.norm.measurable)) (htest.comp measurable_fst) measurable_const
  change (∫⁻ x : Z, F ((collisionPair x).swap) ∂displacementWindowMeasure q θ₀ R hi) ≤
    ∫⁻ x : Z, G (collisionPair x) ∂displacementWindowMeasure q θ₀ R hi
  rw [← lintegral_displacementWindow_swap q θ₀ R hi hF]
  let W := displacementWindowDensity (d := d) q θ₀ R hi
  let μ : Measure Z := (volume.prod volume).prod (sphereMeasure d)
  change (∫⁻ x : Z, F (collisionPair x) ∂μ.withDensity W) ≤
    ∫⁻ x : Z, G (collisionPair x) ∂μ.withDensity W
  have hw : Measurable W := measurable_displacementWindowDensity q θ₀ R hi
  have heF : (∫⁻ x : Z, F (collisionPair x) ∂μ.withDensity W) =
      ∫⁻ x : Z, W x * F (collisionPair x) ∂μ :=
    lintegral_withDensity_eq_lintegral_mul _ hw (hF.comp continuous_collisionPair.measurable)
  have heG : (∫⁻ x : Z, G (collisionPair x) ∂μ.withDensity W) =
      ∫⁻ x : Z, W x * G (collisionPair x) ∂μ :=
    lintegral_withDensity_eq_lintegral_mul _ hw (hG.comp continuous_collisionPair.measurable)
  rw [heF, heG]
  apply lintegral_mono
  rintro ⟨⟨v, vs⟩, σ⟩
  change W ((v, vs), σ) * F (collisionPair ((v, vs), σ)) ≤
    W ((v, vs), σ) * G (collisionPair ((v, vs), σ))
  by_cases hR : R ≤ ‖postVel v vs σ - v‖
  · by_cases hvs : ‖postVelStar v vs σ‖ ≤ 1
    · have htail : R - 1 ≤ ‖vs‖ := by
        linarith [sub_norm_le_norm_postVelStar_of_displacement hR]
      simp only [F, G, collisionPair, hvs, htail, if_true, le_refl]
    · simp [F, collisionPair, hvs]
  · have hz : W ((v, vs), σ) = 0 := by
      unfold W displacementWindowDensity
      exact if_neg fun h => hR h.2.2.1
    rw [hz, zero_mul, zero_mul]

/-- The displacement-window frequency restricted to partners in the Maxwellian tail
has a uniform bound with a Gaussian factor in the lower partner radius. -/
theorem exists_displacementWindow_tail_frequency_le (hd : 2 ≤ d) {p : ℝ}
    (hp : -(d : ℝ) < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (θ₀ lo hi a : ℝ), 0 < hi → 0 ≤ a → ∀ v : Vel d,
      (∫⁻ vs : Vel d, if a ≤ ‖vs‖ then
        (∫⁻ σ : sphere (0 : Vel d) 1,
          displacementWindowDensity (p + (d - 1 : ℕ)) θ₀ lo hi ((v, vs), σ)
            ∂sphereMeasure d) * ENNReal.ofReal (stdMaxwellian d vs) else 0) ≤
      C * ENNReal.ofReal (hi ^ (d - 1) * Real.exp (-(1 / 4 * a ^ 2))) *
        ENNReal.ofReal (bracket v ^ p) := by
  haveI : NeZero d := ⟨by omega⟩
  let m : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let S : ℝ := UnitSphereArea.unitSphereArea (d - 1) * Real.pi ^ (d - 1)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hS : 0 ≤ S := mul_nonneg (UnitSphereArea.unitSphereArea_nonneg _) (by positivity)
  obtain ⟨K, hK, hb⟩ :=
    exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le (E := Vel d) p 0 0
      (by simpa using hp) (by norm_num : 0 < (1 / 4 : ℝ))
  refine ⟨ENNReal.ofReal (S * m) * K, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK,
    fun θ₀ lo hi a hhi ha v => ?_⟩
  let E := Real.exp (-(1 / 4 * a ^ 2))
  let F (z : Vel d) := ENNReal.ofReal (‖z‖ ^ p * Real.exp (-(1 / 4 * ‖z + v‖ ^ 2)))
  have hF : Measurable F := by unfold F; fun_prop
  have hconv : (∫⁻ z, F z) ≤ K * ENNReal.ofReal (bracket v ^ p) := by
    simpa only [F, Real.rpow_zero, mul_one, add_zero] using hb v
  let A := ENNReal.ofReal (S * m) * ENNReal.ofReal (hi ^ (d - 1) * E)
  have hmain : (∫⁻ vs : Vel d, if a ≤ ‖vs‖ then
        (∫⁻ σ : sphere (0 : Vel d) 1,
          displacementWindowDensity (p + (d - 1 : ℕ)) θ₀ lo hi ((v, vs), σ)
            ∂sphereMeasure d) * ENNReal.ofReal (stdMaxwellian d vs) else 0) ≤
        A * (∫⁻ z, F z) := by
    have hshift : Measurable (fun vs : Vel d => F (vs - v)) :=
      hF.comp (measurable_id.sub measurable_const)
    rw [← lintegral_sub_right_eq_self F v, ← lintegral_const_mul _ hshift]
    apply lintegral_mono
    intro vs
    dsimp only []
    by_cases ht : a ≤ ‖vs‖
    · rw [if_pos ht]
      by_cases hr : 0 < ‖v - vs‖
      · have hW := displacementWindowAngularMass_le hd (p + (d - 1 : ℕ)) θ₀ lo hhi hr
        have hexp : stdMaxwellian d vs ≤ m * E * Real.exp (-(1 / 4 * ‖vs‖ ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add, stdMaxwellian_def]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm
          nlinarith [(sq_le_sq₀ ha (norm_nonneg _)).2 ht]
        have hQ : UnitSphereArea.unitSphereArea (d - 1) *
              (Real.pi * hi / ‖v - vs‖) ^ (d - 1) * ‖v - vs‖ ^ (p + (d - 1 : ℕ)) =
              S * hi ^ (d - 1) * ‖v - vs‖ ^ p := by
          rw [Real.rpow_add hr, Real.rpow_natCast, div_pow, mul_pow]
          dsimp only [S]
          field_simp [hr.ne']
        rw [hQ] at hW
        refine (mul_le_mul' hW (ENNReal.ofReal_le_ofReal hexp)).trans_eq ?_
        dsimp only [A, F]
        rw [sub_add_cancel, norm_sub_rev vs v,
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hS (pow_nonneg hhi.le _))
            (Real.rpow_nonneg hr.le _)),
          ← ENNReal.ofReal_mul (mul_nonneg hS hm),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hS hm)
            (mul_nonneg (pow_nonneg hhi.le _) (Real.exp_nonneg _)))]
        congr 1
        ring
      · have hz : v = vs := sub_eq_zero.mp (norm_eq_zero.mp
            (le_antisymm (le_of_not_gt hr) (norm_nonneg _)))
        subst vs
        simp [displacementWindowDensity]
    · simp only [if_neg ht, zero_le]
  refine hmain.trans ((mul_le_mul_right hconv A).trans_eq ?_)
  unfold A E
  ac_rfl

set_option maxHeartbeats 500000 in
/-- An incoming squared test restricted to a measurable set of partners, written as a
velocity integral with the corresponding displacement-window loss frequency. -/
theorem lintegral_displacementWindow_incoming_sq_partner (q θ₀ R hi : ℝ)
    {g : Vel d → ℝ} (hg : Measurable g) {S : Set (Vel d)} (hS : MeasurableSet S) :
    (∫⁻ x : Z, (if x.1.2 ∈ S then
        ENNReal.ofReal (perturbationTest g (collisionPair x).1 ^ 2) else 0)
      ∂displacementWindowMeasure q θ₀ R hi) =
    ∫⁻ v : Vel d, (∫⁻ vs : Vel d, if vs ∈ S then
        (∫⁻ σ : sphere (0 : Vel d) 1, displacementWindowDensity q θ₀ R hi ((v, vs), σ)
          ∂sphereMeasure d) * ENNReal.ofReal (stdMaxwellian d vs) else 0) *
      ENNReal.ofReal (g v ^ 2) := by
  let W := displacementWindowDensity (d := d) q θ₀ R hi
  let μ : Measure Z := (volume.prod volume).prod (sphereMeasure d)
  let M (v : Vel d) := ENNReal.ofReal (stdMaxwellian d v)
  let G (v : Vel d) := ENNReal.ofReal (g v ^ 2)
  let F (x : Z) := if x.1.2 ∈ S then M x.1.2 * G x.1.1 else 0
  have hm : Measurable M := continuous_maxwellian.measurable.ennreal_ofReal
  have hG : Measurable G := (hg.pow_const 2).ennreal_ofReal
  have hF : Measurable F :=
    Measurable.ite (hS.preimage measurable_fst.snd)
      ((hm.comp measurable_fst.snd).mul (hG.comp measurable_fst.fst)) measurable_const
  have hW : Measurable W := measurable_displacementWindowDensity _ _ _ _
  have he (x : Z) : (if x.1.2 ∈ S then
      ENNReal.ofReal (perturbationTest g (collisionPair x).1 ^ 2) else 0) = F x := by
    unfold F M G
    congr 1
    change ENNReal.ofReal ((Real.sqrt (stdMaxwellian d x.1.2) * g x.1.1) ^ 2) = _
    rw [mul_pow, Real.sq_sqrt (stdMaxwellian_pos _).le, ENNReal.ofReal_mul (stdMaxwellian_pos _).le]
  rw [lintegral_congr he]
  change (∫⁻ x : Z, F x ∂μ.withDensity W) = _
  let ν : Measure (Vel d) := volume
  let ρ : Measure (sphere (0 : Vel d) 1) := sphereMeasure d
  let Q : Z → ℝ≥0∞ := W * F
  have hQ : Measurable Q := hW.mul hF
  have hdensity : (∫⁻ x, F x ∂μ.withDensity W) = ∫⁻ x, Q x ∂μ :=
    lintegral_withDensity_eq_lintegral_mul _ hW hF
  rw [hdensity]
  have hprod : (∫⁻ x, Q x ∂μ) = ∫⁻ p, ∫⁻ σ, Q (p, σ) ∂ρ ∂(ν.prod ν) :=
    lintegral_prod (μ := ν.prod ν) (ν := ρ) Q hQ.aemeasurable
  rw [hprod]
  let T (p : Vel d × Vel d) := ∫⁻ σ, Q (p, σ) ∂ρ
  have hT : Measurable T := hQ.lintegral_prod_right'
  have hvel : (∫⁻ p, T p ∂ν.prod ν) = ∫⁻ v, ∫⁻ vs, T (v, vs) ∂ν ∂ν :=
    lintegral_prod T hT.aemeasurable
  change (∫⁻ p, T p ∂ν.prod ν) = _
  rw [hvel]
  apply lintegral_congr
  intro v
  let H (vs : Vel d) := if vs ∈ S then
    (∫⁻ σ : sphere (0 : Vel d) 1, W ((v, vs), σ) ∂sphereMeasure d) * M vs else 0
  have hWv : Measurable (fun p : Vel d × sphere (0 : Vel d) 1 => W ((v, p.1), p.2)) :=
    hW.comp (by fun_prop)
  have hH : Measurable H :=
    Measurable.ite hS ((hWv.lintegral_prod_right' (ν := sphereMeasure d)).mul hm) measurable_const
  change (∫⁻ vs, T (v, vs) ∂ν) = (∫⁻ vs, H vs ∂ν) * G v
  have hfactor : (∫⁻ vs, H vs * G v ∂ν) = (∫⁻ vs, H vs ∂ν) * G v :=
    lintegral_mul_const (G v) hH
  rw [← hfactor]
  apply lintegral_congr
  intro vs
  let J (σ : sphere (0 : Vel d) 1) := W ((v, vs), σ)
  have hp : Measurable (fun σ : sphere (0 : Vel d) 1 => ((v, vs), σ)) :=
    measurable_const.prodMk measurable_id
  have hJ : Measurable J := Measurable.comp (g := W)
    (f := fun σ : sphere (0 : Vel d) 1 => ((v, vs), σ)) hW hp
  change (∫⁻ σ, J σ * F ((v, vs), σ) ∂sphereMeasure d) = H vs * G v
  by_cases hvs : vs ∈ S
  · simp only [F, H, hvs, if_true]
    rw [lintegral_mul_const (M vs * G v) hJ, mul_assoc]
  · simp [F, H, hvs]

/-- On the conjugated velocity space, the outgoing square with an incoming partner
in the unit ball is bounded by an exponentially small multiple of the L² square
after factoring out the angular scale of the window. -/
theorem exists_displacementWindow_outgoing_sq_gaussian_le (hd : 2 ≤ d)
    {p : ℝ} (hp : -(d : ℝ) < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (θ₀ R hi : ℝ), 1 ≤ R → 0 < hi →
      ∀ {u : Vel d → ℝ}, Measurable u →
      (∫⁻ x : Z, (if ‖x.1.2‖ ≤ 1 then
          ENNReal.ofReal
            (perturbationTest (removeVelocityWeight p u) (collisionPair x).2 ^ 2) else 0)
        ∂displacementWindowMeasure (p + (d - 1 : ℕ)) θ₀ R hi) ≤
      C * ENNReal.ofReal (hi ^ (d - 1) * Real.exp (-(1 / 4 * (R - 1) ^ 2))) *
        (∫⁻ v, ENNReal.ofReal (u v ^ 2)) := by
  obtain ⟨C, hC, hfreq⟩ := exists_displacementWindow_tail_frequency_le hd hp
  refine ⟨C, hC, fun θ₀ R hi hR hhi u hu => ?_⟩
  let g := removeVelocityWeight p u
  let q := p + ((d - 1 : ℕ) : ℝ)
  let S : Set (Vel d) := {vs | R - 1 ≤ ‖vs‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  have hg : Measurable g := measurable_removeVelocityWeight p hu
  refine (lintegral_displacementWindow_outgoing_sq_le q θ₀ R hi hg).trans ?_
  change (∫⁻ x : Z, (if x.1.2 ∈ S then
      ENNReal.ofReal (perturbationTest g (collisionPair x).1 ^ 2) else 0)
    ∂displacementWindowMeasure q θ₀ R hi) ≤ _
  rw [lintegral_displacementWindow_incoming_sq_partner q θ₀ R hi hg hS,
    ← lintegral_const_mul _ ((hu.pow_const 2).ennreal_ofReal)]
  apply lintegral_mono
  intro v
  have h := mul_le_mul_left (hfreq θ₀ R hi (R - 1) hhi (by linarith) v)
    (ENNReal.ofReal (g v ^ 2))
  rw [mul_assoc, ofReal_sq_removeVelocityWeight] at h
  exact h

end KineticTheory.Boltzmann
