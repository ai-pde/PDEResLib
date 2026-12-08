import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.SliceApproximation

/-! # The test-side diagonal bound on Gaussian slices -/

open Filter MeasureTheory PDEResLib TemperedDistribution Set
open scoped ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- A compact-test realization of the test-side Gaussian diagonal estimate. -/
def SliceDiagonalEstimate (K : CollisionKernel 3) (s γ ρ κ t s' C : ℝ)
    (f₀ h₀ : V → ℝ) : Prop :=
  ∃ Q : Hᵣ s 0 →L[ℝ] ℝ,
    (∀ k : S, HasCompactSupport (k : V → ℝ) →
      Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε)
        ρ κ t f₀ h₀ k)
        (𝓝[>] 0) (𝓝 (Q (jH s 0 k)))) ∧
    ∃ (u v : L²) (U : Hᵣ s 0) (U₁ : Hᵣ s' (γ / 2)),
      (u : V → ℝ) =ᵐ[volume] f₀ ∧ (v : V → ℝ) =ᵐ[volume] h₀ ∧
      U.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      U₁.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      let a := ‖U₁‖ ^ 2
      let D := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f₀ v|) h₀
      let N := (eLpNorm f₀ 2 volume).toReal
      let W := (weightedVelocityEnergy (γ + 2 * s) h₀).toReal
      Q U ≤ -(1 / 4 : ℝ) * D.toReal +
        C * N * (if -(3 / 2 : ℝ) < γ then W else a + W)

/-- The test-side diagonal estimate on Gaussian slices with an L² background. -/
theorem exists_modified_diagonal_le_gaussianSlices_testSobolev
    {K : CollisionKernel 3} {s γ ρ κ T s' ρ₀ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hr : ρ < ρ₀) (hs' : 0 < s') (hss' : s' < s) (hs'₃ : s' < 3 / 4)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x : V, ∀ {f h : PhaseSpace 3 3 → ℝ} {A B : ℝ},
      Measurable f → Measurable h →
      VelocitySobolevBound 0 (gaussianWeightedSlice ρ₀ f x) A →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ h x) B →
      let f₀ := gaussianWeightedSlice (ρ - κ * t) f x
      let h₀ := gaussianWeightedSlice (ρ - κ * t) h x
      (0 ≤ᵐ[volume] f₀) →
      SliceDiagonalEstimate K s γ ρ κ t s' C f₀ h₀ := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith
  obtain ⟨C, hC, hb⟩ := exists_modified_diagonal_le_of_strong_approximation_testSobolev
    hK hκ hT₀ hT hs' hss' hs'₃ hβ'
  refine ⟨C, hC, ?_⟩
  intro t ht x f h A B hf hh hfS hhS f₀ h₀ hf₀
  unfold SliceDiagonalEstimate
  have hr' := (sub_le_self ρ (mul_nonneg hκ ht.1)).trans_lt hr
  have hfm : Measurable f₀ := by unfold f₀ gaussianWeightedSlice bracket; fun_prop
  have hhm : Measurable h₀ := by unfold h₀ gaussianWeightedSlice bracket; fun_prop
  obtain ⟨F, _, _, hF, _⟩ := exists_gaussianSlice_schwartz_approximation hr' hfS 0 0
  obtain ⟨H, _, _, hH, _⟩ := exists_gaussianSlice_schwartz_approximation hr' hhS 0 0
  obtain ⟨u, U, hu, hU, hFu⟩ := hF 0 le_rfl 0
  obtain ⟨v, V₀, hv, hV, hHv⟩ := hH s le_rfl 0
  obtain ⟨v₁, V₁, hv₁, hV₁, hH₁⟩ := hH s' hss'.le (γ / 2)
  obtain ⟨v₂, V₂, hv₂, hV₂, hH₂⟩ := hH s le_rfl (s + γ / 2)
  obtain ⟨_, V₃, _, _, hH₃⟩ := hH s le_rfl (max (γ + 2 * s) 0)
  obtain ⟨vW, VW, hvW, hVW, hHW⟩ := hH s le_rfl ((γ + 2 * s) / 2)
  obtain ⟨Γ, hΓ⟩ := exists_diagonal_extension hK hγ hκ hT₀ hT ht
    (add_zero s) (sub_zero s) (zero_add _) neg_zero
  have hFu' := tendsto_toLp_of_schwartz hu hU hFu
  have hHv' := tendsto_eLpNorm_weighted_schwartz_sub hK.s_pos.le hv hV hHv
  have hF' := tendsto_eLpNorm_weighted_schwartz_sub le_rfl hu hU hFu
  simp only [Real.rpow_zero, one_mul] at hHv' hF'
  have hflp : MemLp f₀ 2 volume := (Lp.memLp u).ae_eq hu
  have hhlp : MemLp h₀ 2 volume := (Lp.memLp v).ae_eq hv
  have hu' : hflp.toLp f₀ = u := Lp.ext (hflp.coeFn_toLp.trans hu.symm)
  have hlim : Tendsto (fun n => modifiedWeakCollision K ρ κ t (F n) (H n) (H n)) atTop
      (𝓝 (Γ u V₃ V₀)) := by
    have hc : Continuous (fun z : L² × Hᵣ s (max (γ + 2 * s) 0) × Hᵣ s 0 =>
        Γ z.1 z.2.1 z.2.2) :=
      ((Γ.continuous.comp continuous_fst).clm_apply
        (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)
    exact (hc.continuousAt.tendsto.comp (hFu'.prodMk_nhds (hH₃.prodMk_nhds hHv))).congr
      (fun n => hΓ (F n) (H n) (H n))
  obtain ⟨P, hP, hPF⟩ := hK.exists_nonIsotropicEnergy_le_weightedSobolev
  have hE : nonIsotropicEnergy K h₀ ≠ ⊤ := ne_top_of_le_ne_top (by finiteness)
    (hPF hhm V₂ ((weightedSobolevToL2_ae_of_real_repr hK.s_pos.le hV₂).trans
      (hv₂.mono fun v hv => by simp only [hv, h₀])))
  have hW := tendsto_weightedVelocityEnergy_schwartz_toReal hK.s_pos.le hvW hVW hHW
  rw [show v₁ = v from Lp.ext (hv₁.trans hv.symm)] at hV₁
  have hHF := tendsto_nonIsotropicEnergy_schwartz_sub hK hhm hv₂ hV₂ hH₂
  have hdiag := hb t ht hfm hhm hflp hf₀ hE F H _ _ _ hF' hHF hlim hW (hH₁.norm.pow 2)
  refine ⟨Γ u V₃, ?_, u, v, V₀, V₁, hu, hv, hV, hV₁, hdiag⟩
  intro k hk
  rw [← hu']
  exact tendsto_modifiedCutoffWeakCollision_eq_extension hK hβ hκ hT₀ hT ht
    Γ hΓ hfm hhm hflp hhlp V₃ k hk F H (hu' ▸ hFu') hH₃ hHv'

end KineticTheory.Boltzmann.AMUXY.ARMA
