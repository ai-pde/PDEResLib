import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestComparison
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestRadial
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.RadialDensity
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestCutoff

/-! # Absolute estimates for the local test difference in Proposition 3.13 -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Ω" => sphere (0 : V) 1
local notation "Y" => V × (V × Ω)
local notation "μ" => Measure.prod (volume : Measure V) (volume.prod (sphereMeasure 3))
local notation "Z" => (V × V) × Ω
local notation "μ₀" => Measure.prod (Measure.prod (volume : Measure V) volume) (sphereMeasure 3)
local notation "Hnorm(" s ", " h ")" =>
  ‖(BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM h) :
    BesselPotentialSpace V ℂ s 2)‖ₑ

/-- The second angular moment of the restricted kinetic kernel. -/
theorem lintegral_localDensity_displacement_sq_le
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound K s C)
    (hs : s < 1) (γ : ℝ) (v u : V) :
    (∫⁻ σ : Ω, localDensity K γ (u, v, σ) * ‖postVel v u σ - v‖ₑ ^ 2 ∂sphereMeasure 3) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s) *
        supportedRelativePower (γ + 2) (v, u) := by
  let z := v - u
  by_cases hr : ‖z‖ ∈ Ioc 0 1
  · have hr' : 0 < ‖z‖ := hr.1
    unfold supportedRelativePower
    rw [if_pos hr]
    have h (σ : Ω) : localDensity K γ (u, v, σ) * ‖postVel v u σ - v‖ₑ ^ 2 =
        ENNReal.ofReal (‖z‖ ^ γ) *
          ENNReal.ofReal (K.ang (⟪z, (σ : V)⟫ / ‖z‖) * ‖postVelStar z 0 σ‖ ^ 2) := by
      rw [localDensity, if_pos hr, postVel_sub_self_eq_neg, enorm_neg, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul
          (mul_nonneg (K.ang_nonneg _) (Real.rpow_nonneg hr'.le _)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr'.le _)]
      congr 1
      ring
    simp_rw [h]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (ht.lintegral_sphere_postVelStar_sq_le
      (by decide) hs z) (ENNReal.ofReal (‖z‖ ^ γ))).trans_eq ?_
    change ENNReal.ofReal (‖z‖ ^ γ) * ((C : ℝ≥0∞) *
      ENNReal.ofReal (angularMomentConst 3 s * ‖z‖ ^ 2)) =
        (C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s) * ‖z‖ₑ ^ (γ + 2)
    have hp : ‖z‖ₑ ^ (γ + 2) = ENNReal.ofReal (‖z‖ ^ γ) * ENNReal.ofReal (‖z‖ ^ 2) := by
      rw [← ofReal_norm z, ENNReal.ofReal_rpow_of_pos hr', Real.rpow_add hr', Real.rpow_two,
        ENNReal.ofReal_mul (Real.rpow_nonneg hr'.le _)]
    rw [hp, ENNReal.ofReal_mul (angularMomentConst_nonneg hs)]
    ac_rfl
  · simp [localDensity, supportedRelativePower, z, hr]

/-- The squared displacement in the absolute local term, with the
tested factor evaluated at the incoming velocity. -/
theorem exists_lintegral_localIncoming_displacement_sq_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound K s C)
    (hs : s < 1) (hγ : -3 < γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g : S,
      (∫⁻ x : Y, localDensity K γ x * ‖postVel x.2.1 x.1 x.2.2 - x.2.1‖ₑ ^ 2 *
        ‖f x.1‖ₑ * ‖g x.2.1‖ₑ ^ 2 ∂μ) ≤ D * eLpNorm f 2 volume * (eLpNorm g 2 volume) ^ 2 := by
  obtain ⟨D, hD, hB⟩ := exists_lintegral_supportedRelativePower_mul_sq_le
    (a := γ + 2) (by linarith)
  let J := (C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)
  refine ⟨J * D, by unfold J; finiteness, fun f g => ?_⟩
  let F (x : Y) := localDensity K γ x * ‖postVel x.2.1 x.1 x.2.2 - x.2.1‖ₑ ^ 2
  have hF : Measurable F := (measurable_localDensity ht.measurable_ang γ).mul
    ((show Measurable (fun x : Y => postVel x.2.1 x.1 x.2.2 - x.2.1) by
      unfold postVel; fun_prop).enorm.pow_const 2)
  have hf := f.continuous.measurable.enorm
  have hg := g.continuous.measurable.enorm.pow_const 2
  let B (p : V × V) := supportedRelativePower (γ + 2) p * ‖f p.2‖ₑ * ‖g p.1‖ₑ ^ 2
  have hBₘ : Measurable B := (((measurable_supportedRelativePower _).mul
    (hf.comp measurable_snd))).mul (hg.comp measurable_fst)
  have hInt (u : V) :
      (∫⁻ x : V × Ω, F (u, x) * ‖f u‖ₑ * ‖g x.1‖ₑ ^ 2
        ∂(volume.prod (sphereMeasure 3))) ≤ ∫⁻ v, J * B (v, u) := by
    have hm : Measurable (fun x : V × Ω => F (u, x) * ‖f u‖ₑ * ‖g x.1‖ₑ ^ 2) :=
      ((hF.comp (measurable_const.prodMk measurable_id)).mul measurable_const).mul
        (hg.comp measurable_fst)
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_mono fun v => ?_
    simp_rw [mul_assoc]
    have hm' : Measurable (fun σ : Ω => F (u, v, σ)) := hF.comp (by fun_prop)
    rw [lintegral_mul_const _ hm']
    exact (mul_le_mul_left (lintegral_localDensity_displacement_sq_le ht hs γ v u) _).trans_eq
      (by dsimp only [B, J]; ac_rfl)
  change (∫⁻ x : Y, F x * ‖f x.1‖ₑ * ‖g x.2.1‖ₑ ^ 2 ∂μ) ≤ _
  have hm : Measurable (fun x : Y => F x * ‖f x.1‖ₑ * ‖g x.2.1‖ₑ ^ 2) :=
    (hF.mul (hf.comp measurable_fst)).mul (hg.comp (measurable_fst.comp measurable_snd))
  rw [lintegral_prod _ hm.aemeasurable]
  refine (lintegral_mono hInt).trans ?_
  have hJm : Measurable (fun p : V × V => J * B p) := measurable_const.mul hBₘ
  rw [← lintegral_prod_symm _ hJm.aemeasurable,
    lintegral_const_mul _ hBₘ]
  exact (mul_le_mul_right (hB f g) J).trans_eq (by ac_rfl)

private theorem localDensity_testDifference_eq_restrict {J : CollisionKernel 3} {γ : ℝ}
    (hk : Measurable J.kin) (hb : Measurable J.ang) (hkin : ∀ r > 0, J.kin r = r ^ γ)
    (f h : S) :
    (∫⁻ x : Y, localDensity J γ x * ‖f x.1‖ₑ *
        ‖h (postVel x.2.1 x.1 x.2.2) - h x.2.1‖ₑ ^ 2 ∂μ) =
      ∫⁻ x : Z in {x | ‖x.1.1 - x.1.2‖ ≤ 1}, ENNReal.ofReal
        (|f x.1.2| * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2) ∂J.collisionMeasure := by
  let B (x : Z) := ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)
  let A (x : Z) := ENNReal.ofReal
    (|f x.1.2| * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2)
  let T (x : Y) := localDensity J γ x * ‖f x.1‖ₑ *
    ‖h (postVel x.2.1 x.1 x.2.2) - h x.2.1‖ₑ ^ 2
  let N : Set Z := {x | ‖x.1.1 - x.1.2‖ ≤ 1}
  have hN : MeasurableSet N := measurableSet_le (by fun_prop) measurable_const
  have hB : Measurable B := (J.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hA : Measurable A := by
    have hf := f.continuous.measurable
    have hh := h.continuous.measurable
    unfold A postVel
    fun_prop
  change (∫⁻ x, T x ∂μ) = ∫⁻ x in N, A x ∂(μ₀).withDensity B
  rw [restrict_withDensity hN, lintegral_withDensity_eq_lintegral_mul _ hB hA,
    ← lintegral_indicator hN, ← measurePreserving_collisionPartnerFirst.lintegral_comp_emb
      collisionPartnerFirst.measurableEmbedding T]
  refine lintegral_congr fun x => ?_
  rcases x with ⟨⟨v, u⟩, σ⟩
  change T (u, v, σ) = _
  by_cases hr : ‖v - u‖ ≤ 1
  · rw [indicator_of_mem (show ((v, u), σ) ∈ N from hr)]
    rcases (norm_nonneg (v - u)).eq_or_lt with hz | hz
    · have hv : v = u := sub_eq_zero.mp (norm_eq_zero.mp hz.symm)
      have hw : postVel u u σ = u := by
        simp only [postVel, sub_self, norm_zero, zero_div, zero_smul, add_zero]
        module
      simp [T, localDensity, B, A, hv, hw]
    · simp only [T, localDensity, if_pos (show ‖v - u‖ ∈ Ioc 0 1 from ⟨hz, hr⟩),
        Pi.mul_apply, A, B, CollisionKernel.B, hkin _ hz]
      rw [← ofReal_norm (f u), Real.norm_eq_abs, ← ofReal_norm (h _ - h v),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul
          (mul_nonneg (J.ang_nonneg _) (Real.rpow_nonneg hz.le _)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (J.ang_nonneg _)
          (Real.rpow_nonneg hz.le _)) (abs_nonneg _)),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hz.le _) (J.ang_nonneg _)),
        Real.norm_eq_abs, sq_abs]
      congr 1
      ring
  · rw [indicator_of_notMem (show ((v, u), σ) ∉ N from hr)]
    simp only [T, localDensity, if_neg (show ‖v - u‖ ∉ Ioc (0 : ℝ) 1 from fun ht => hr ht.2),
      zero_mul]

/-- Cauchy–Schwarz with a common nonnegative density. -/
theorem lintegral_weighted_product_le {X : Type*} [MeasurableSpace X]
    {m : Measure X} {w f g : X → ℝ≥0∞}
    (hw : Measurable w) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, w x * f x * g x ∂m) ≤
      (∫⁻ x, w x * f x ^ (2 : ℕ) ∂m) ^ (1 / 2 : ℝ) *
        (∫⁻ x, w x * g x ^ (2 : ℕ) ∂m) ^ (1 / 2 : ℝ) := by
  let q : ℝ := 1 / 2
  let A (x : X) := w x ^ q * f x
  let B (x : X) := w x ^ q * g x
  have hq : 0 ≤ q := by norm_num [q]
  have hq' : q + q = 1 := by norm_num [q]
  have hhalf (x : ℝ≥0∞) : x ^ q * x ^ q = x := by
    rw [← ENNReal.rpow_add_of_nonneg q q hq hq, hq', ENNReal.rpow_one]
  have hAB (x : X) : w x * f x * g x = A x * B x := by
    unfold A B
    rw [mul_mul_mul_comm, hhalf, mul_assoc]
  have hsq (x : ℝ≥0∞) : (x ^ q) ^ (2 : ℕ) = x := by rw [pow_two, hhalf]
  simp_rw [hAB]
  have hA : Measurable A := (hw.pow_const q).mul hf
  have hB : Measurable B := (hw.pow_const q).mul hg
  simpa only [A, B, Pi.mul_apply, ENNReal.rpow_ofNat, mul_pow, hsq] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two
      hA.aemeasurable hB.aemeasurable

/-- The near term with one displacement and one difference of the test,
as in AMUXY JFA 2012, Proposition 3.13. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_lintegral_local_test_gain_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hβ : -(3 / 2 : ℝ) < γ + 2 * s) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ε : ℝ, ∀ f g h : S,
      (∫⁻ x : Y, localDensity (K.angularTruncation ε) γ x * ‖f x.1‖ₑ *
        ‖h (postVel x.2.1 x.1 x.2.2) - h x.2.1‖ₑ *
        (‖postVel x.2.1 x.1 x.2.2 - x.2.1‖ₑ * ‖g x.2.1‖ₑ) ∂μ) ≤
          D * (eLpNorm f 1 volume + eLpNorm f 2 volume) * eLpNorm g 2 volume * Hnorm(s, h) := by
  obtain ⟨A, hA, htest⟩ := hK.exists_lintegral_near_testDifference_le hβ
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  -- The same second-moment bound applies to every cutoff because its tail bound is unchanged.
  obtain ⟨B, hB, hsecond⟩ := exists_lintegral_localIncoming_displacement_sq_le
    hC hK.s_lt_one hK.neg_three_lt_gamma
  let q : ℝ := 1 / 2
  have hq : 0 ≤ q := by norm_num [q]
  refine ⟨A ^ q * B ^ q, by
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq hA)
      (ENNReal.rpow_ne_top_of_nonneg hq hB), fun ε f g h => ?_⟩
  let J := K.angularTruncation ε
  let w (x : Y) := localDensity J γ x * ‖f x.1‖ₑ
  let σ' (x : Y) := postVel x.2.1 x.1 x.2.2
  let T (x : Y) := ‖h (σ' x) - h x.2.1‖ₑ
  let G (x : Y) := ‖σ' x - x.2.1‖ₑ * ‖g x.2.1‖ₑ
  have hb : Measurable J.ang := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have hw : Measurable w := (measurable_localDensity hb γ).mul
    (f.continuous.measurable.enorm.comp measurable_fst)
  have hv : Measurable σ' := by unfold σ' postVel; fun_prop
  have hproj : Measurable (fun x : Y => x.2.1) := measurable_fst.comp measurable_snd
  have hTm : Measurable T := ((h.continuous.measurable.comp hv).sub
    (h.continuous.measurable.comp hproj)).enorm
  have hGm : Measurable G := (hv.sub hproj).enorm.mul (g.continuous.measurable.comp hproj).enorm
  let L := eLpNorm f 1 volume + eLpNorm f 2 volume
  have hT₂ : (∫⁻ x, w x * T x ^ (2 : ℕ) ∂μ) ≤ A * L * Hnorm(s, h) ^ 2 := by
    rw [show (∫⁻ x, w x * T x ^ (2 : ℕ) ∂μ) = _ from
      localDensity_testDifference_eq_restrict (J := J) hk hb hK.kinetic_power f h]
    exact htest ε f h
  have hG₂ : (∫⁻ x, w x * G x ^ (2 : ℕ) ∂μ) ≤ B * L * (eLpNorm g 2 volume) ^ 2 := by
    refine (lintegral_mono (g := fun x => localDensity K γ x * ‖σ' x - x.2.1‖ₑ ^ 2 *
      ‖f x.1‖ₑ * ‖g x.2.1‖ₑ ^ 2) fun x => ?_).trans ((hsecond f g).trans ?_)
    · have hle : localDensity J γ x ≤ localDensity K γ x := by
        unfold localDensity
        split_ifs
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (K.angularTruncation_ang_le ε _) (Real.rpow_nonneg (norm_nonneg _) _))
        · exact le_rfl
      simp only [w, G, mul_pow]
      calc
        _ ≤ localDensity K γ x * ‖f x.1‖ₑ * (‖σ' x - x.2.1‖ₑ ^ 2 * ‖g x.2.1‖ₑ ^ 2) :=
          mul_le_mul_left (mul_le_mul_left hle _) _
        _ = _ := by ac_rfl
    · exact mul_le_mul_left (mul_le_mul_right (le_add_left le_rfl) _) _
  change (∫⁻ x, w x * T x * G x ∂μ) ≤ _
  refine (lintegral_weighted_product_le hw hTm hGm).trans
    ((mul_le_mul' (ENNReal.rpow_le_rpow hT₂ hq) (ENNReal.rpow_le_rpow hG₂ hq)).trans_eq ?_)
  have hs (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ q = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [q]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq, hs]
  calc
    _ = A ^ q * B ^ q * (L ^ q * L ^ q) * eLpNorm g 2 volume * Hnorm(s, h) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg q q hq hq, show q + q = 1 by norm_num [q], ENNReal.rpow_one]

end KineticTheory.Boltzmann.AMUXY.JFA
