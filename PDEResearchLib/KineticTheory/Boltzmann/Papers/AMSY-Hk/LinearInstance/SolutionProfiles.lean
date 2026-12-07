import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalSplittingDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.EnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalStatement

/-! # The physical norms of a forward framework solution -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped ProjectedSpace

/-- The real weighted jet space `WeightedJet.realSubmodule s m (k + γ / 2)`. -/
local notation "W[" s "," γ "," m "," k "]" => WeightedJet.realSubmodule s m (k + γ / 2)

set_option maxHeartbeats 875000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Convert the framework's pivot bound to the phase norm in the splitting estimate. -/
theorem exists_forward_solution_pivot_comparison {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) :
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let I := forwardRealInclusion (m₀ := m₀) hs
      (show k ≤ k + γ / 2 by linarith)
    ∃ C ≥ (1 : ℝ), ∀ (p : W[s, γ, m₀, k]) (b : ℝ),
      (b * ‖(I p).val‖) ^ 2 ≤ C * (b * ‖L p‖) ^ 2 := by
  intro L I
  obtain ⟨C, hC, hE⟩ := @exists_norm_sq_le_energy 0 m₀ k
  refine ⟨C, hC, fun p b => ?_⟩
  have h := (hE (I p).val).2
  have hL : ‖L p‖ ^ 2 = (I p).val.energy := norm_sq_realForwardEnergyEquiv (I p)
  have h' := mul_le_mul_of_nonneg_left (h.trans_eq (congrArg (C * ·) hL.symm)) (sq_nonneg b)
  simpa only [mul_pow, mul_left_comm C] using h'

set_option maxHeartbeats 925000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Forget the exponential time weight to recover the dissipation budget
required by the local solution class. -/
theorem forward_solution_hasVelocityDissipation {s γ k T rate A : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hRate : 0 ≤ rate) (p : ℝ → W[s, γ, m₀, k]) :
    let I := forwardRealInclusion (m₀ := m₀) hs
      (show k ≤ k + γ / 2 by linarith)
    let ν := volume.restrict (Ioo 0 T)
    MemLp p 2 ν →
    MemLp (fun t => (Real.exp (rate * t) : ℂ) • (p t).val) 2 ν →
    (∫ t, (Real.exp (rate * t) * ‖p t‖) ^ 2 ∂ν) < A →
    HasVelocityDissipation s γ T (fun t => (I (p t)).val) A := by
  intro I ν hp hpRate hA
  let J := ((WeightedJet.realSubmodule s m₀ (k + γ / 2)).subtypeL)
  have hJ : MemLp (fun t => J (p t)) 2 ν := J.comp_memLp' hp
  refine ⟨fun t => (p t).val, hJ, ?_, ?_⟩
  · exact ae_of_all _ (fun t a => ((p t).val.toDistribution_component_inclusion hs
      (show k ≤ k + γ / 2 by linarith) a).mono (fun _ h => h.symm))
  · have h₁ := (memLp_two_iff_integrable_sq_norm hJ.aestronglyMeasurable).1 hJ
    have h₂ := (memLp_two_iff_integrable_sq_norm hpRate.aestronglyMeasurable).1 hpRate
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h₂
    refine (integral_mono_ae h₁ h₂ ?_).trans_lt hA
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with t ht
    have he : 1 ≤ Real.exp (rate * t) := Real.one_le_exp (mul_nonneg hRate ht.1.le)
    have hNorm := mul_le_mul_of_nonneg_right he (norm_nonneg (p t))
    rw [one_mul] at hNorm
    exact pow_le_pow_left₀ (norm_nonneg (p t)) hNorm 2

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The local solution's dissipation lift is a real trajectory of the forward space. -/
theorem HasVelocityDissipation.exists_forwardRealLift {s γ k T A : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) {f : ℝ → WeightedJet 0 m₀ k}
    (hf : HasVelocityDissipation s γ T f A)
    (hreal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal) :
    let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let ν := volume.restrict (Ioo 0 T)
    ∃ G : ℝ → W[s, γ, m₀, k], MemLp G 2 ν ∧ (fun t => (I (G t)).val) =ᵐ[ν] f ∧
      (∫ t, ‖G t‖ ^ 2 ∂ν) < A := by
  intro I ν
  obtain ⟨u, hu, he, hA⟩ := hf
  let P (v : WeightedJet s m₀ (k + γ / 2)) : W[s, γ, m₀, k] :=
    ⟨realPhasePart v, realPhasePart_isReal v⟩
  have hP : Continuous P := (continuous_realPhasePart s m₀ (k + γ / 2)).subtype_mk _
  let G (t : ℝ) := P (u t)
  have hGu : (fun t => (G t).val) =ᵐ[ν] u := by
    filter_upwards [he, hreal] with t ht htR
    apply realPhasePart_eq_self
    intro a
    filter_upwards [ht a, htR a] with x hx hR
    exact hx.symm ▸ hR
  have hG : MemLp G 2 ν := hu.norm.mono' (hP.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (hGu.mono fun t ht => (congrArg norm ht).le)
  have hEq : (fun t => (I (G t)).val) =ᵐ[ν] f := by
    filter_upwards [he, hGu] with t ht htG
    apply WeightedJet.component_none_injective 0 m₀ k
    apply Lp.ext
    have hIncl := (G t).val.toDistribution_component_inclusion hs
      (show k ≤ k + γ / 2 by linarith) none
    filter_upwards [hIncl, ht none] with x hx hy
    apply WeightedBesselPotentialSpace.toDistribution_injective
    exact hx.trans ((congrArg
      (fun z : WeightedJet s m₀ (k + γ / 2) => (z.component none x).toDistribution) htG).trans hy)
  refine ⟨G, hG, hEq, ?_⟩
  change (∫ t, ‖(G t).val‖ ^ 2 ∂ν) < A
  refine (integral_congr_ae ?_).trans_lt hA
  filter_upwards [hGu] with t ht
  rw [ht]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The lifted local background retains positivity, smallness, and the unweighted
time integral required by the forward Gårding estimate. -/
theorem IsLocalSolution.exists_forwardBackground {K : CollisionKernel 3}
    {s γ k T δ ρ : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hδρ : δ ≤ ρ)
    {f : ℝ → WeightedJet 0 m₀ k} {f₀ : WeightedJet 0 m₀ k}
    (h : IsLocalSolution K s γ T δ f₀ f) :
    let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let ν := volume.restrict (Ioo 0 T)
    ∃ G : ℝ → W[s, γ, m₀, k], MemLp G 2 ν ∧ (fun t => (I (G t)).val) =ᵐ[ν] f ∧
      (∀ᵐ t ∂ν, (I (G t)).val.HasNonnegativeDensity ∧ ‖(I (G t)).val‖ ≤ ρ) ∧
      (∫ t, ‖G t‖ ^ 2 ∂ν) < ρ ^ 2 := by
  intro I ν
  obtain ⟨G, hG, he, hD⟩ := h.dissipative.exists_forwardRealLift hs hγ h.weak.2.1
  have hR : ∀ᵐ t ∂ν, ‖f t‖ ≤ δ := by
    have hEss : ∀ᵐ t ∂ν, ‖f t‖ₑ ≤ eLpNormEssSup f ν := ae_le_eLpNormEssSup
    filter_upwards [hEss] with t ht
    have hb : eLpNormEssSup f ν ≤ ENNReal.ofReal δ := h.bounded
    simpa only [toReal_enorm, ENNReal.toReal_ofReal hδ] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht.trans hb)
  refine ⟨G, hG, he, ?_, hD.trans_le (pow_le_pow_left₀ hδ hδρ 2)⟩
  filter_upwards [he, h.nonnegative, hR] with t ht hp hn
  rw [ht]
  exact ⟨hp, hn.trans hδρ⟩

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The higher Gaussian profile of (E2) yields the dissipation at the solution weight. -/
theorem exists_dissipation_of_stronger_gaussian_lift {s γ k l rate : ℝ} {m₀ : ℝ≥0}
    (hl : k + γ / 2 ≤ l) (hrate : 0 ≤ rate) :
    ∃ C ≥ (0 : ℝ), ∀ {T A G : ℝ} (q : ℝ → WeightedJet 0 m₀ k)
      (z : ℝ → WeightedJet s m₀ l),
      let ν := volume.restrict (Ioo 0 T)
      MemLp z 2 ν →
      (∀ᵐ t ∂ν, ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
        ((z t).component a x).toDistribution =
          (((Real.exp (rate * t) : ℂ) • q t).component a x).toDistribution) →
      (∫ t, ‖z t‖ ^ 2 ∂ν) ≤ G → C * G < A → HasVelocityDissipation s γ T q A := by
  let L := WeightedJet.inclusion (s := s) (t := s) (m₀ := m₀) le_rfl hl
  obtain ⟨C, hC, hL⟩ := L.bound
  refine ⟨C ^ 2, sq_nonneg C, ?_⟩
  intro T A G q z ν hz he hG hA
  let u (t : ℝ) := L (z t)
  have hu : MemLp u 2 ν := L.comp_memLp' hz
  apply hasVelocityDissipation_of_time_weighted_lift hrate q u hu
  · filter_upwards [he] with t ht a
    have hIncl : (fun x => ((u t).component a x).toDistribution) =ᵐ[volume]
        (fun x => ((z t).component a x).toDistribution) :=
      (z t).toDistribution_component_inclusion le_rfl hl a
    exact hIncl.trans (ht a)
  · have hI := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
    have hJ := (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
    have hbound : (∫ t, ‖u t‖ ^ 2 ∂ν) ≤ C ^ 2 * ∫ t, ‖z t‖ ^ 2 ∂ν := by
      rw [← integral_const_mul]
      refine integral_mono_ae hI (hJ.const_mul _) (ae_of_all _ fun t => ?_)
      change ‖u t‖ ^ 2 ≤ C ^ 2 * ‖z t‖ ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hL (z t)) 2
    exact (hbound.trans (mul_le_mul_of_nonneg_left hG (sq_nonneg C))).trans_lt hA

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A nonpositive allowed local radius gives the zero perturbation almost everywhere. -/
theorem IsLocalSolution.ae_zero_of_nonpositive_radius {K : CollisionKernel 3}
    {s γ k T δ : ℝ} {m₀ : ℝ≥0} {f : ℝ → WeightedJet 0 m₀ k} {f₀ : WeightedJet 0 m₀ k}
    (h : IsLocalSolution K s γ T δ f₀ f) (hδ : δ ≤ 0) :
    f =ᵐ[volume.restrict (Ioo 0 T)] (fun _ => 0) := by
  have hNorm : eLpNorm f ⊤ (volume.restrict (Ioo 0 T)) = 0 :=
    le_antisymm (h.bounded.trans_eq (ENNReal.ofReal_eq_zero.mpr hδ)) bot_le
  exact (eLpNorm_eq_zero_iff h.weak.1.aestronglyMeasurable (by norm_num : (⊤ : ℝ≥0∞) ≠ 0)).mp hNorm

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The polynomial difference has a real dissipation lift whenever both summands do. -/
theorem exists_forwardRealDifferenceLift {s γ k T A B : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s)
    (hγ : 0 ≤ γ) {f q : ℝ → WeightedJet 0 m₀ k}
    (hf : HasVelocityDissipation s γ T f A)
    (hq : HasVelocityDissipation s γ T q B)
    (hfReal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal)
    (hqReal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (q t).IsReal) :
    let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let ν := volume.restrict (Ioo 0 T)
    ∃ u : ℝ → WeightedJet.realSubmodule s m₀ (k + γ / 2),
      MemLp u 2 ν ∧ (fun t => (I (u t)).val) =ᵐ[ν] (fun t => f t - q t) := by
  intro I ν
  let liftF := @HasVelocityDissipation.exists_forwardRealLift s γ k T A m₀ hs hγ f hf
  let liftQ := @HasVelocityDissipation.exists_forwardRealLift s γ k T B m₀ hs hγ q hq
  obtain ⟨u, hu, he, _⟩ := liftF hfReal
  obtain ⟨v, hv, hvEq, _⟩ := liftQ hqReal
  refine ⟨fun t => u t - v t, hu.sub hv, ?_⟩
  filter_upwards [he, hvEq] with t ht ht'
  change (I (u t - v t)).val = f t - q t
  rw [map_sub]
  change (I (u t)).val - (I (v t)).val = _
  rw [ht, ht']

end KineticTheory.Boltzmann.AMSY
