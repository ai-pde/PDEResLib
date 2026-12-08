import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.CompactSignApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GraphTest
import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection

/-! # Compact sign approximations at the weighted velocity Sobolev orders -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

private theorem toDistribution_of_weighted_limit {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w)
    {u : L²} {U : Hᵣ s w} {F : ℕ → S}
    (hF : Tendsto (fun n => jH s w (F n)) atTop (𝓝 U))
    (hF₂ : Tendsto (fun n => (F n).toLp 2 volume) atTop (𝓝 u)) :
    U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) := by
  let L := velocitySobolevInclusion (a := s) (b := s) le_rfl hw
  let J := weightedSobolevToL2 (ℓ := 0) hs
  let U₀ := L U
  have hJU : Tendsto (fun n => J (jH s 0 (F n)).1) atTop (𝓝 (J U₀.1)) :=
    (((J.continuous.comp continuous_subtype_val).comp L.continuous).tendsto U |>.comp hF).congr
      fun n => congrArg (fun y : Hᵣ s 0 => J y.1)
        (velocitySobolevInclusion_ofRealSchwartz le_rfl hw (F n))
  have hJF (n : ℕ) : J (jH s 0 (F n)).1 = LpComplexification.ofRealLp ((F n).toLp 2 volume) := by
    apply Lp.ext
    filter_upwards [weightedSobolevToL2_ofSchwartz_ae (ℓ := 0) hs (F n),
      LpComplexification.coeFn_ofRealLp ((F n).toLp 2 volume),
      (F n).coeFn_toLp 2 volume] with v hJ hL hF
    change (J (jH s 0 (F n)).1 : V → ℂ) v = _ at hJ
    simp only [hJ, hL, hF, Real.rpow_zero, one_mul]
  have hJ := tendsto_nhds_unique (hJU.congr hJF)
    (LpComplexification.ofRealLp.continuous.continuousAt.tendsto.comp hF₂)
  rw [← toDistribution_velocitySobolevInclusion le_rfl hw U]
  change U₀.1.toDistribution = _
  rw [← WeightedBesselPotentialSpace.toDistribution_toBessel_of_zero U₀.1,
    ← BesselPotentialSpace.coe_toL2 hs]
  exact congrArg (fun y : Lp ℂ 2 volume => (y : 𝓢'(V, ℂ))) hJ

private theorem exists_weighted_approximation_of_collision_limit
    {K : CollisionKernel 3} {s γ r : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hr : 0 ≤ r) (hw : 0 ≤ γ / 2 - -r) {h : V → ℝ} {F : ℕ → S}
    (hh : Measurable h) (hh₂ : MemLp h 2 volume) (hhC : nonIsotropicEnergy K h ≠ ⊤)
    (hF₂ : Tendsto (fun n => eLpNorm ((F n : V → ℝ) - h) 2 volume) atTop (𝓝 0))
    (hFC : Tendsto (fun n => nonIsotropicEnergy K ((F n : V → ℝ) - h)) atTop (𝓝 0)) :
    ∃ (u : L²) (U : Hᵣ s (γ / 2 - -r)),
      (u : V → ℝ) =ᵐ[volume] (fun v => bracket v ^ (-r) * h v) ∧
      U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      Tendsto (fun n => jH s (γ / 2 - -r) (weightedSchwartzCLM (-r) (F n))) atTop (𝓝 U) := by
  let w := γ / 2 - -r
  let χ (v : V) := bracket v ^ (-r)
  let G (n : ℕ) := weightedSchwartzCLM (-r) (F n)
  have hχ : ∀ v, ‖χ v‖ ≤ 1 := fun v => by
    rw [Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) (neg_nonpos.mpr hr)
  have hχm : Measurable χ := (contDiff_bracket_rpow (-r)).continuous.measurable
  have hm : MemLp (fun v => χ v * h v) 2 volume :=
    hh₂.of_le (hχm.mul hh).aestronglyMeasurable (ae_of_all _ fun v => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ v))
  let u := hm.toLp _
  have h₂ : Tendsto (fun n => (G n).toLp 2 volume) atTop (𝓝 u) := by
    apply tendsto_iff_enorm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF₂
      (fun n => bot_le) fun n => ?_
    rw [Lp.enorm_def]
    refine (eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
      (((G n).coeFn_toLp 2 volume).sub hm.coeFn_toLp))).le.trans (eLpNorm_mono_ae ?_)
    exact ae_of_all _ fun v => by
      change ‖G n v - χ v * h v‖ ≤ ‖F n v - h v‖
      rw [weightedSchwartzCLM_apply, ← show χ v = bracket v ^ (-r) from rfl,
        ← mul_sub, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ v)
  obtain ⟨A, hA, hLift⟩ := exists_weightedSobolev_test_of_collisionEnergy hK 0 (-r) le_rfl
  have hW (v : V) : phaseVelocityWeight 0 (-r) (0, v) = χ v := by
    simp [phaseVelocityWeight, spatialVelocityWeight, spatialWeight, χ]
  obtain ⟨U, hU, _⟩ := hLift 0 hh hhC
  simp only [hW] at hU
  have hFin : ∀ᶠ n in atTop, nonIsotropicEnergy K ((F n : V → ℝ) - h) ≠ ⊤ := by
    filter_upwards [hFC.eventually_lt_const (show (0 : ℝ≥0∞) < 1 by exact zero_lt_one)]
      with n hn
    exact ne_top_of_lt (hn.trans ENNReal.one_lt_top)
  have hBound : ∀ᶠ n in atTop, ‖jH s w (G n) - U‖ₑ ^ 2 ≤
      A * nonIsotropicEnergy K ((F n : V → ℝ) - h) := by
    filter_upwards [hFin] with n hn
    obtain ⟨Y, hY, hYn⟩ := hLift 0 ((F n).continuous.measurable.sub hh) hn
    have he : jH s w (G n) - U = Y := by
      apply weightedSobolevToL2_real_injective hK.s_pos.le
      let J := weightedSobolevToL2 (ℓ := w) hK.s_pos.le
      change J ((jH s w (G n)).1 - U.1) = J Y.1
      rw [map_sub]
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (J (jH s w (G n)).1) (J U.1),
        weightedSobolevToL2_ofSchwartz_ae (ℓ := w) hK.s_pos.le (G n), hU, hY]
        with v hsub hG hU hY
      change (J (jH s w (G n)).1 : V → ℂ) v = _ at hG
      rw [hsub, Pi.sub_apply, hG, hU, hY, hW, Pi.sub_apply, weightedSchwartzCLM_apply,
        ← Complex.ofReal_sub]
      exact congrArg Complex.ofReal (by dsimp only [χ]; ring)
    rw [he]
    simpa only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_pow, mul_one] using hYn
  have hsmall := ENNReal.Tendsto.const_mul hFC (Or.inr hA)
  rw [mul_zero] at hsmall
  have hsq : Tendsto (fun n => ‖jH s w (G n) - U‖ₑ ^ 2) atTop (𝓝 (0 : ℝ≥0∞)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
      (Eventually.of_forall fun _ => bot_le) hBound
  have hs := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)).tendsto 0).comp hsq
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hs
  have hlim : Tendsto (fun n => jH s w (G n)) atTop (𝓝 U) := by
    apply tendsto_iff_enorm_sub_tendsto_zero.mpr
    refine hs.congr fun n => ?_
    change (‖jH s w (G n) - U‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = _
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  exact ⟨u, U, hm.coeFn_toLp, toDistribution_of_weighted_limit hK.s_pos.le hw hlim h₂, hlim⟩

/-- The same disjoint compact sign approximations converge in a prescribed
weighted Sobolev space after conjugation by a polynomial velocity weight. -/
theorem exists_weighted_compact_sign_approximation
    {K : CollisionKernel 3} {s γ b M r w : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hb : 0 ≤ b) (hγ : s + γ / 2 ≤ b) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (hrw : γ / 2 - -r = w) {g : V → ℝ} (hg : Measurable g)
    (hU : WeightedVelocitySobolevBound s b (fun v => bracket v ^ r * g v) M) :
    ∃ (P N : ℕ → S) (up un : L²) (U Z : Hᵣ s w),
      (∀ n, HasCompactSupport (N n : V → ℝ)) ∧
      (∀ n v, 0 ≤ P n v ∧ N n v ≤ 0 ∧ P n v * N n v = 0) ∧
      (up : V → ℝ) =ᵐ[volume] (fun v => max (g v) 0) ∧
      (un : V → ℝ) =ᵐ[volume] (fun v => min (g v) 0) ∧
      U.1.toDistribution = ((LpComplexification.ofRealLp up : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      Z.1.toDistribution = ((LpComplexification.ofRealLp un : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      Tendsto (fun n => jH s w (P n)) atTop (𝓝 U) ∧
      Tendsto (fun n => jH s w (N n)) atTop (𝓝 Z) := by
  subst w
  let g' (v : V) := bracket v ^ r * g v
  let p (v : V) := max (g' v) 0
  let q (v : V) := min (g' v) 0
  let χ (v : V) := bracket v ^ (-r)
  have hgm : Measurable g' := (continuous_bracket_rpow r).measurable.mul hg
  obtain ⟨P, N, _, hNc, hSign, hP₂, hN₂, hCg, hg₂, hPC, hNC⟩ :=
    exists_compact_sign_approximation hK hb hγ hgm hU
  have hC := nonIsotropicEnergy_signParts_add_le K hgm
  have hpC : nonIsotropicEnergy K p ≠ ⊤ :=
    ne_top_of_le_ne_top hCg (le_self_add.trans hC)
  have hqC : nonIsotropicEnergy K q ≠ ⊤ :=
    ne_top_of_le_ne_top hCg (le_add_self.trans hC)
  have hp₂ : MemLp p 2 volume := by
    apply hg₂.of_le (hgm.max measurable_const).aestronglyMeasurable
    exact ae_of_all _ fun v => by
      change ‖max (g' v) 0‖ ≤ ‖g' v‖
      rw [Real.norm_eq_abs (max (g' v) 0), abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (norm_nonneg _)
  have hq₂ : MemLp q 2 volume := by
    apply hg₂.of_le (hgm.min measurable_const).aestronglyMeasurable
    exact ae_of_all _ fun v => by
      change ‖min (g' v) 0‖ ≤ ‖g' v‖
      rcases le_total (g' v) 0 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, norm_zero]
        exact norm_nonneg _
  obtain ⟨up, U, hu, hU, hP⟩ := exists_weighted_approximation_of_collision_limit hK hr hw
    (hgm.max measurable_const) hp₂ hpC hP₂ hPC
  obtain ⟨un, Z, hz, hZ, hN⟩ := exists_weighted_approximation_of_collision_limit hK hr hw
    (hgm.min measurable_const) hq₂ hqC hN₂ hNC
  let P' (n : ℕ) := weightedSchwartzCLM (-r) (P n)
  let N' (n : ℕ) := weightedSchwartzCLM (-r) (N n)
  have hInv (v : V) : χ v * bracket v ^ r = 1 := by
    rw [show χ v = bracket v ^ (-r) from rfl, ← Real.rpow_add (bracket_pos v),
      neg_add_cancel, Real.rpow_zero]
  refine ⟨P', N', up, un, U, Z, ?_, ?_, ?_, ?_, hU, hZ, hP, hN⟩
  · intro n
    have he : (N' n : V → ℝ) = fun v => χ v * N n v := by
      funext v
      exact weightedSchwartzCLM_apply _ _ _
    rw [he]
    exact (hNc n).mul_left
  · intro n v
    change 0 ≤ P' n v ∧ N' n v ≤ 0 ∧ P' n v * N' n v = 0
    simp only [P', N', weightedSchwartzCLM_apply]
    obtain ⟨hp, hn, h0⟩ := hSign n v
    exact ⟨mul_nonneg (bracket_rpow_nonneg _ _) hp,
      mul_nonpos_of_nonneg_of_nonpos (bracket_rpow_nonneg _ _) hn, by
        rw [mul_mul_mul_comm, h0, mul_zero]⟩
  · refine hu.trans (ae_of_all _ fun v => ?_)
    change χ v * max (bracket v ^ r * g v) 0 = _
    rw [mul_max_of_nonneg _ _ (bracket_rpow_nonneg _ _), ← mul_assoc, hInv, one_mul, mul_zero]
  · refine hz.trans (ae_of_all _ fun v => ?_)
    change χ v * min (bracket v ^ r * g v) 0 = _
    rw [mul_min_of_nonneg _ _ (bracket_rpow_nonneg _ _), ← mul_assoc, hInv, one_mul, mul_zero]

end KineticTheory.Boltzmann.AMUXY.ARMA
