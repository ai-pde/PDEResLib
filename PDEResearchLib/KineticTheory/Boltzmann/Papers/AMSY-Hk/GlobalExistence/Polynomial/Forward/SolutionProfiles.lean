import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Bootstrap.SplittingDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.EnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Main.LocalStatement

/-! # The physical norms of a forward framework solution -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "W[" s "," γ "," m "," k "]" => RealPhaseSobolev s m (k + γ / 2)

/-- Convert the framework's pivot bound to the phase norm in the splitting estimate. -/
theorem exists_forward_solution_pivot_comparison {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) :
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let I := forwardRealInclusion (m₀ := m₀) hs
      (show k ≤ k + γ / 2 by linarith)
    ∃ C ≥ (1 : ℝ), ∀ (p : W[s, γ, m₀, k]) (b : ℝ),
      (b * ‖(I p).toComplex‖) ^ 2 ≤ C * (b * ‖L p‖) ^ 2 := by
  intro L I
  obtain ⟨C, hC, hE⟩ := @exists_norm_sq_le_energy 0 m₀ k
  refine ⟨C, hC, fun p b => ?_⟩
  have h := (hE (I p).toComplex).2
  have hL : ‖L p‖ ^ 2 = (I p).toComplex.energy := norm_sq_realForwardEnergyEquiv (I p)
  have h' := mul_le_mul_of_nonneg_left (h.trans_eq (congrArg (C * ·) hL.symm)) (sq_nonneg b)
  simpa only [mul_pow, mul_left_comm C] using h'

/-- Forget the exponential time weight to recover the dissipation budget
required by the local solution class. -/
theorem forward_solution_hasVelocityDissipation {s γ k T rate A : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hRate : 0 ≤ rate) (p : ℝ → W[s, γ, m₀, k]) :
    let I := forwardRealInclusion (m₀ := m₀) hs
      (show k ≤ k + γ / 2 by linarith)
    let ν := volume.restrict (Ioo 0 T)
    MemLp p 2 ν →
    MemLp (fun t => (Real.exp (rate * t) : ℂ) • (p t).toComplex) 2 ν →
    (∫ t, (Real.exp (rate * t) * ‖p t‖) ^ 2 ∂ν) < A →
    HasVelocityDissipation s γ T (fun t => (I (p t)).toComplex) A := by
  intro I ν hp hpRate hA
  let J := ((RealPhaseSobolev.toComplexL s m₀ (k + γ / 2)))
  have hJ : MemLp (fun t => J (p t)) 2 ν := J.comp_memLp' hp
  refine ⟨fun t => (p t).toComplex, hJ, ?_, ?_⟩
  · exact ae_of_all _ (fun t a => ((p t).toComplex.toDistribution_derivative_inclusion hs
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

/-- The local solution's dissipation lift is a real trajectory of the forward space. -/
theorem HasVelocityDissipation.exists_forwardRealLift {s γ k T A : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) {f : ℝ → PhaseSobolev 0 m₀ k}
    (hf : HasVelocityDissipation s γ T f A)
    (hreal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal) :
    let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let ν := volume.restrict (Ioo 0 T)
    ∃ G : ℝ → W[s, γ, m₀, k], MemLp G 2 ν ∧ (fun t => (I (G t)).toComplex) =ᵐ[ν] f ∧
      (∫ t, ‖G t‖ ^ 2 ∂ν) < A := by
  intro I ν
  obtain ⟨u, hu, he, hA⟩ := hf
  let P (v : PhaseSobolev s m₀ (k + γ / 2)) : W[s, γ, m₀, k] :=
    RealPhaseSobolev.ofReal (realPhasePart v) (realPhasePart_isReal v)
  have hP : Continuous P :=
    RealPhaseSobolev.continuous_iff.mpr (continuous_realPhasePart s m₀ (k + γ / 2))
  let G (t : ℝ) := P (u t)
  have hGu : (fun t => (G t).toComplex) =ᵐ[ν] u := by
    filter_upwards [he, hreal] with t ht htR
    apply realPhasePart_eq_self
    intro a
    filter_upwards [ht a, htR a] with x hx hR
    exact hx.symm ▸ hR
  have hG : MemLp G 2 ν := hu.norm.mono' (hP.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (hGu.mono fun t ht => (congrArg norm ht).le)
  have hEq : (fun t => (I (G t)).toComplex) =ᵐ[ν] f := by
    filter_upwards [he, hGu] with t ht htG
    apply PhaseSobolev.derivative_none_injective 0 m₀ k
    apply Lp.ext
    have hIncl := (G t).toComplex.toDistribution_derivative_inclusion hs
      (show k ≤ k + γ / 2 by linarith) none
    filter_upwards [hIncl, ht none] with x hx hy
    apply WeightedBesselPotentialSpace.toDistribution_injective
    exact hx.trans ((congrArg
      (fun z : PhaseSobolev s m₀ (k + γ / 2) => (z.derivative none x).toDistribution) htG).trans hy)
  refine ⟨G, hG, hEq, ?_⟩
  change (∫ t, ‖(G t).toComplex‖ ^ 2 ∂ν) < A
  refine (integral_congr_ae ?_).trans_lt hA
  filter_upwards [hGu] with t ht
  rw [ht]

/-- The lifted local background retains positivity, smallness, and the unweighted
time integral required by the forward Gårding estimate. -/
theorem IsLocalSolution.exists_forwardBackground {K : CollisionKernel 3}
    {s γ k T δ ρ : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hδρ : δ ≤ ρ)
    {f : ℝ → PhaseSobolev 0 m₀ k} {f₀ : PhaseSobolev 0 m₀ k}
    (h : IsLocalSolution K s γ T δ f₀ f) :
    let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let ν := volume.restrict (Ioo 0 T)
    ∃ G : ℝ → W[s, γ, m₀, k], MemLp G 2 ν ∧ (fun t => (I (G t)).toComplex) =ᵐ[ν] f ∧
      (∀ᵐ t ∂ν, (I (G t)).toComplex.HasNonnegativeDensity ∧ ‖(I (G t)).toComplex‖ ≤ ρ) ∧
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

/-- The higher Gaussian profile of (E2) yields the dissipation at the solution weight. -/
theorem exists_dissipation_of_stronger_gaussian_lift {s γ k l rate : ℝ} {m₀ : ℝ≥0}
    (hl : k + γ / 2 ≤ l) (hrate : 0 ≤ rate) :
    ∃ C ≥ (0 : ℝ), ∀ {T A G : ℝ} (q : ℝ → PhaseSobolev 0 m₀ k)
      (z : ℝ → PhaseSobolev s m₀ l),
      let ν := volume.restrict (Ioo 0 T)
      MemLp z 2 ν →
      (∀ᵐ t ∂ν, ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
        ((z t).derivative a x).toDistribution =
          (((Real.exp (rate * t) : ℂ) • q t).derivative a x).toDistribution) →
      (∫ t, ‖z t‖ ^ 2 ∂ν) ≤ G → C * G < A → HasVelocityDissipation s γ T q A := by
  let L := PhaseSobolev.inclusion (s := s) (t := s) (m₀ := m₀) le_rfl hl
  obtain ⟨C, hC, hL⟩ := L.bound
  refine ⟨C ^ 2, sq_nonneg C, ?_⟩
  intro T A G q z ν hz he hG hA
  let u (t : ℝ) := L (z t)
  have hu : MemLp u 2 ν := L.comp_memLp' hz
  apply hasVelocityDissipation_of_time_weighted_lift hrate q u hu
  · filter_upwards [he] with t ht a
    have hIncl : (fun x => ((u t).derivative a x).toDistribution) =ᵐ[volume]
        (fun x => ((z t).derivative a x).toDistribution) :=
      (z t).toDistribution_derivative_inclusion le_rfl hl a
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

/-- A nonpositive allowed local radius gives the zero perturbation almost everywhere. -/
theorem IsLocalSolution.ae_zero_of_nonpositive_radius {K : CollisionKernel 3}
    {s γ k T δ : ℝ} {m₀ : ℝ≥0} {f : ℝ → PhaseSobolev 0 m₀ k} {f₀ : PhaseSobolev 0 m₀ k}
    (h : IsLocalSolution K s γ T δ f₀ f) (hδ : δ ≤ 0) :
    f =ᵐ[volume.restrict (Ioo 0 T)] (fun _ => 0) := by
  have hNorm : eLpNorm f ⊤ (volume.restrict (Ioo 0 T)) = 0 :=
    le_antisymm (h.bounded.trans_eq (ENNReal.ofReal_eq_zero.mpr hδ)) bot_le
  exact (eLpNorm_eq_zero_iff h.weak.1.aestronglyMeasurable (by norm_num : (⊤ : ℝ≥0∞) ≠ 0)).mp hNorm

/-- The polynomial difference has a real dissipation lift whenever both summands do. -/
theorem exists_forwardRealDifferenceLift {s γ k T A B : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s)
    (hγ : 0 ≤ γ) {f q : ℝ → PhaseSobolev 0 m₀ k}
    (hf : HasVelocityDissipation s γ T f A)
    (hq : HasVelocityDissipation s γ T q B)
    (hfReal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal)
    (hqReal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (q t).IsReal) :
    let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let ν := volume.restrict (Ioo 0 T)
    ∃ u : ℝ → RealPhaseSobolev s m₀ (k + γ / 2),
      MemLp u 2 ν ∧ (fun t => (I (u t)).toComplex) =ᵐ[ν] (fun t => f t - q t) := by
  intro I ν
  let liftF := @HasVelocityDissipation.exists_forwardRealLift s γ k T A m₀ hs hγ f hf
  let liftQ := @HasVelocityDissipation.exists_forwardRealLift s γ k T B m₀ hs hγ q hq
  obtain ⟨u, hu, he, _⟩ := liftF hfReal
  obtain ⟨v, hv, hvEq, _⟩ := liftQ hqReal
  refine ⟨fun t => u t - v t, hu.sub hv, ?_⟩
  filter_upwards [he, hvEq] with t ht ht'
  rw [map_sub]
  change (I (u t)).toComplex - (I (v t)).toComplex = _
  rw [ht, ht']

end KineticTheory.Boltzmann.AMSY
