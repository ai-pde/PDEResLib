import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.EnergyPivot
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.ShortTime

/-! # The invariant short-time radius of (7.19)–(7.20) -/

open MeasureTheory Set
open scoped NNReal ENNReal Interval

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

section

variable {s γ k : ℝ} {m₀ : ℝ≥0}

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A single small radius and time work for every frozen background
with the uniform energy and two dissipation bounds. -/
theorem exists_uniform_frozen_radius {δ C D α β R₀ T₀ : ℝ}
    (hs : 0 ≤ s) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hα : 0 < α) (hβ : 0 < β) (hR₀ : 0 < R₀) (hT₀ : 0 < T₀) :
    let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs le_rfl
    ∃ R ∈ Ioc 0 R₀, ∃ T ∈ Ioc 0 T₀,
      ∀ (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
        (f₀ : WeightedJet 0 m₀ k),
      let ν := volume.restrict (Ioo 0 T)
      MemLp g 2 ν → MemLp G 2 ν →
      (∀ᵐ t ∂ν, ‖g t‖ ≤ δ ∧ (g t).energy / 2 ≤ R) →
      (∫ t, α / 2 * (E (G t)).energy + β * (G t).energy ∂ν) ≤ R →
      f₀.energy / 2 ≤ R / 8 →
      Real.exp (∫ t in 0..T, 2 * C * (1 + ‖g t‖ + (1 + ‖G t‖) ^ 2)) *
        (f₀.energy / 2 + ∫ t in 0..T, α / 256 * (E (G t)).energy + D * (g t).energy) ≤ R / 2 := by
  intro E
  obtain ⟨C₁, hC₁, hE₁⟩ := exists_norm_sq_le_energy (s := s) (m₀ := m₀) (k := k + γ / 2)
  let A := 2 * C * (3 + δ)
  let B := 4 * C * C₁ / β
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨R, hR, hRR, T, hT, hTT, hsmall⟩ :=
    exists_frozen_iteration_radius_time_le hA hB (show 0 ≤ 2 * D by positivity) hR₀ hT₀
  refine ⟨R, ⟨hR, hRR⟩, T, ⟨hT, hTT⟩, ?_⟩
  intro g G f₀ ν hg hG hgR hGd h₀
  let r (t : ℝ) := 2 * C * (1 + ‖g t‖ + (1 + ‖G t‖) ^ 2)
  let b (t : ℝ) := α / 256 * (E (G t)).energy + D * (g t).energy
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have he (s k : ℝ) (f : WeightedJet s m₀ k) : 0 ≤ f.energy := by
    rw [← norm_sq_weightedEnergyEmbedding]
    positivity
  have h0 : 0 ≤ f₀.energy / 2 := div_nonneg (he _ _ _) (by norm_num)
  have hE : Integrable (fun t => (E (G t)).energy) ν :=
    WeightedJet.integrable_energy (E.comp_memLp' hG)
  have hH := WeightedJet.integrable_energy hG
  have hY := WeightedJet.integrable_energy hg
  have hi₁ : Integrable (fun t => (1 + ‖G t‖) ^ 2) ν := by
    have hm : MemLp (fun t => 1 + ‖G t‖) 2 ν := (memLp_const (1 : ℝ)).add hG.norm
    simpa only [Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hm.integrable_norm_rpow (by norm_num) (by norm_num)
  have hr : Integrable r ν :=
    (((integrable_const 1).add (hg.norm.integrable (by norm_num))).add hi₁).const_mul _
  have hb : Integrable b ν := (hE.const_mul _).add (hY.const_mul _)
  have hν : ν.real univ = T := by
    simp [ν, measureReal_def, Real.volume_Ioo, hT.le]
  have hGd' := hGd
  rw [integral_add (hE.const_mul _) (hH.const_mul _),
    integral_const_mul, integral_const_mul] at hGd'
  have hG₁ : ∫ t, (G t).energy ∂ν ≤ R / β := by
    apply (le_div_iff₀ hβ).mpr
    have h := integral_nonneg (μ := ν) (f := fun t => (E (G t)).energy) (fun t => he _ _ _)
    nlinarith only [hGd', mul_nonneg (by positivity : 0 ≤ α / 2) h]
  have hG₀ : α / 256 * (∫ t, (E (G t)).energy ∂ν) ≤ R / 128 := by
    have h := integral_nonneg (μ := ν) (f := fun t => (G t).energy) (fun t => he _ _ _)
    linarith only [hGd', mul_nonneg hβ.le h]
  have hg₀ : ∫ t, (g t).energy ∂ν ≤ 2 * R * T := by
    have h := integral_mono_ae hY (integrable_const (2 * R))
      (hgR.mono fun _ ht => by linarith only [ht.2])
    simpa only [integral_const, hν, smul_eq_mul, mul_comm T] using h
  have hbr : ∫ t, b t ∂ν ≤ R / 128 + (2 * D) * T * R := by
    unfold b
    rw [integral_add (hE.const_mul _) (hY.const_mul _), integral_const_mul, integral_const_mul]
    have h := mul_le_mul_of_nonneg_left hg₀ hD
    linarith only [hG₀, h]
  have hrr : ∫ t, r t ∂ν ≤ A * T + B * R := by
    calc
      _ ≤ ∫ t, A + (4 * C * C₁) * (G t).energy ∂ν := by
        refine integral_mono_ae hr ((integrable_const A).add (hH.const_mul _)) ?_
        filter_upwards [hgR] with t ht
        have hN := (hE₁ (G t)).2
        have hGq : (1 + ‖G t‖) ^ 2 ≤ 2 + 2 * C₁ * (G t).energy := by
          nlinarith only [hN, sq_nonneg (‖G t‖ - 1)]
        exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ht.1) hGq)
          (show 0 ≤ 2 * C by positivity)).trans_eq (by unfold A; ring)
      _ ≤ _ := by
        rw [integral_add (integrable_const A) (hH.const_mul _), integral_const, integral_const_mul,
          hν, smul_eq_mul]
        have h := mul_le_mul_of_nonneg_left hG₁ (show 0 ≤ 4 * C * C₁ by positivity)
        rw [mul_comm T A, add_comm (A * T), add_comm (A * T)]
        exact add_le_add_left (h.trans_eq (by unfold B; ring)) _
  have hbn : 0 ≤ ∫ t, b t ∂ν := integral_nonneg fun t =>
    add_nonneg (mul_nonneg (by positivity) (he _ _ _)) (mul_nonneg hD (he _ _ _))
  have h := hsmall _ _ _ h0 hbn h₀ hrr hbr
  simpa only [r, b, ν, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] using h

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The forward energy radius gives the needed small (1.6) norms in
both the frozen background and the initial datum. -/
theorem exists_uniform_frozen_radius_of_energy {δ C D α β R₀ T₀ : ℝ}
    (hs : 0 ≤ s) (hδ : 0 < δ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hα : 0 < α) (hβ : 0 < β) (hR₀ : 0 < R₀) (hT₀ : 0 < T₀) :
    let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs le_rfl
    ∃ R ∈ Ioc 0 R₀, ∃ T ∈ Ioc 0 T₀, ∃ δ₀ > (0 : ℝ),
      ∀ (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
        (f₀ : WeightedJet 0 m₀ k),
      let ν := volume.restrict (Ioo 0 T)
      MemLp g 2 ν → MemLp G 2 ν →
      (∀ᵐ t ∂ν, (g t).energy / 2 ≤ R) →
      (∫ t, α / 2 * (E (G t)).energy + β * (G t).energy ∂ν) ≤ R →
      ‖f₀‖ ≤ δ₀ →
      (∀ᵐ t ∂ν, ‖g t‖ ≤ δ) ∧
      Real.exp (∫ t in 0..T, 2 * C * (1 + ‖g t‖ + (1 + ‖G t‖) ^ 2)) *
        (f₀.energy / 2 + ∫ t in 0..T, α / 256 * (E (G t)).energy + D * (g t).energy) ≤ R / 2 := by
  intro E
  obtain ⟨A, hA, hE⟩ := exists_norm_sq_le_energy (s := 0) (m₀ := m₀) (k := k)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  let S := min R₀ (δ ^ 2 / (2 * A))
  have hS : 0 < S := lt_min hR₀ (by positivity)
  obtain ⟨R, hR, T, hT, ht⟩ :=
    exists_uniform_frozen_radius (m₀ := m₀) (k := k) (γ := γ) hs hδ.le hC hD hα hβ hS hT₀
  have hR₁ : 0 < R := hR.1
  let δ₀ := Real.sqrt (R / 4)
  have hδ₀ : 0 < δ₀ := Real.sqrt_pos.2 (by positivity : 0 < R / 4)
  refine ⟨R, ⟨hR.1, hR.2.trans (min_le_left _ _)⟩, T, hT, δ₀, hδ₀, ?_⟩
  intro g G f₀ ν hg hG hgR hDiss hf₀
  have hgn : ∀ᵐ t ∂ν, ‖g t‖ ≤ δ := by
    filter_upwards [hgR] with t ht'
    apply le_of_sq_le_sq ?_ hδ.le
    have hδR := (le_div_iff₀ (show 0 < 2 * A by positivity)).mp
      (hR.2.trans (min_le_right _ _))
    nlinarith only [(hE (g t)).2, hδR, mul_le_mul_of_nonneg_left ht' hA₀.le]
  have h₀ : f₀.energy / 2 ≤ R / 8 := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg f₀) hf₀ 2
    have hδsq : δ₀ ^ 2 = R / 4 := Real.sq_sqrt (by positivity)
    linarith only [(hE f₀).1, h₁, hδsq]
  exact ⟨hgn, ht g G f₀ hg hG (hgn.and hgR) hDiss h₀⟩

end

end KineticTheory.Boltzmann.AMSY
