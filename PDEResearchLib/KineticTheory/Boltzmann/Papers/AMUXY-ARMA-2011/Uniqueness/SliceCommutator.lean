import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.SliceApproximation

/-! # The weight commutator on Gaussian velocity slices -/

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

private theorem energy_tendsto_and_ne_top {a p : ℝ} (ha : 0 ≤ a)
    {u : L²} {U : Hᵣ a (p / 2)} {g : V → ℝ} (hu : (u : V → ℝ) =ᵐ[volume] g)
    (hU : U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    {G : ℕ → S} (hG : Tendsto (fun n => jH a (p / 2) (G n)) atTop (𝓝 U)) :
    weightedVelocityEnergy p g ≠ ⊤ ∧
      Tendsto (fun n => weightedVelocityEnergy p (G n)) atTop (𝓝 (weightedVelocityEnergy p g)) := by
  let M := JFA.weightedSobolevToL2 (ℓ := p / 2) ha
  have h (y : Lp ℂ 2 (volume : Measure V)) (k : V → ℝ)
      (hy : (y : V → ℂ) =ᵐ[volume] fun v => ((bracket v ^ (p / 2) * k v : ℝ) : ℂ)) :
      ‖y‖ₑ ^ 2 = weightedVelocityEnergy p k := by
    rw [weightedVelocityEnergy_eq_eLpNorm_sq, Lp.enorm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (hy.mono fun v hv => by rw [hv, Complex.norm_real])
  have he := h (M U.1) g ((weightedSobolevToL2_ae_of_real_repr ha hU).trans
    (hu.mono fun v hv => by simp only [hv]))
  have hc : Continuous (fun y : Hᵣ a (p / 2) => M y.1) :=
    M.continuous.comp continuous_subtype_val
  have hlim := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
    (hc.continuousAt.tendsto.comp hG).enorm
  rw [he] at hlim
  exact ⟨he ▸ (by finiteness), hlim.congr
    (fun n => h _ _ (JFA.weightedSobolevToL2_ofSchwartz_ae ha (G n)))⟩

private theorem tendsto_uncurried_collision {s w : ℝ}
    (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s 0 →L[ℝ] ℝ)
    {F : ℕ → L²} {G : ℕ → Hᵣ s w} {H : ℕ → Hᵣ s 0}
    {f : L²} {g : Hᵣ s w} {h : Hᵣ s 0}
    (hF : Tendsto F atTop (𝓝 f)) (hG : Tendsto G atTop (𝓝 g))
    (hH : Tendsto H atTop (𝓝 h)) :
    Tendsto (fun n => Γ (F n) (G n) (H n)) atTop (𝓝 (Γ f g h)) := by
  have hc : Continuous (fun z : L² × Hᵣ s w × Hᵣ s 0 => Γ z.1 z.2.1 z.2.2) :=
    ((Γ.continuous.comp continuous_fst).clm_apply
      (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)
  exact hc.continuousAt.tendsto.comp (hF.prodMk_nhds (hG.prodMk_nhds hH))

private theorem tendsto_enorm_bessel_of_weight_zero {a : ℝ} {F : ℕ → S} {U : Hᵣ a 0}
    (hF : Tendsto (fun n => jH a 0 (F n)) atTop (𝓝 U)) :
    Tendsto (fun n => ‖(BesselPotentialSpace.ofSchwartz
      ((F n).postcompCLM Complex.ofRealCLM) : BesselPotentialSpace V ℂ a 2)‖ₑ)
      atTop (𝓝 ‖U‖ₑ) := by
  refine hF.enorm.congr fun n => ?_
  rw [← ofReal_norm, ← ofReal_norm, WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ,
    WeightedBesselPotentialSpace.norm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  congr 3
  ext v
  simp [bracketWeight_zero]

private theorem exists_commutator_background_approximation
    {s a ρ ρ₀ : ℝ} (ha : a ≤ s) (hs : 0 ≤ s) (hρ : ρ < ρ₀)
    {f : PhaseSpace 3 3 → ℝ} {x : V} {A : ℝ}
    (hf : VelocitySobolevBound s (gaussianWeightedSlice ρ₀ f x) A) :
    let f₀ := gaussianWeightedSlice ρ f x
    ∃ (F : ℕ → S) (u : L²) (U : Hᵣ a 0),
      (u : V → ℝ) =ᵐ[volume] f₀ ∧
      U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      Tendsto (fun n => (F n).toLp 2) atTop (𝓝 u) ∧
      Tendsto (fun n => eLpNorm ((F n : V → ℝ) - f₀) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖(BesselPotentialSpace.ofSchwartz
        ((F n).postcompCLM Complex.ofRealCLM) : BesselPotentialSpace V ℂ a 2)‖ₑ)
        atTop (𝓝 ‖U‖ₑ) := by
  intro f₀
  obtain ⟨F, _, _, hF, _⟩ := exists_gaussianSlice_schwartz_approximation hρ hf 0 0
  obtain ⟨u, U, hu, hU, hFu⟩ := hF 0 hs 0
  obtain ⟨u', U', hu', hU', hFu'⟩ := hF a ha 0
  rw [show u' = u from Lp.ext (hu'.trans hu.symm)] at hU'
  refine ⟨F, u, U', hu, hU', tendsto_toLp_of_schwartz hu hU hFu, ?_,
    tendsto_enorm_bessel_of_weight_zero hFu'⟩
  change Tendsto (fun n => eLpNorm (fun v => F n v - f₀ v) 2 volume) atTop (𝓝 0)
  simpa only [Real.rpow_zero, one_mul] using tendsto_eLpNorm_weighted_schwartz_sub le_rfl hu hU hFu

private theorem exists_commutator_test_approximation
    {K : CollisionKernel 3} {s γ ρ ρ₀ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hρ : ρ < ρ₀) (α ℓ : ℝ) {f : PhaseSpace 3 3 → ℝ} {x : V} {A : ℝ}
    (hf : Measurable f) (hfs : VelocitySobolevBound s (gaussianWeightedSlice ρ₀ f x) A) :
    let f₀ := gaussianWeightedSlice ρ f x
    let fW (v : V) := spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * f₀ v
    ∃ (F FW : ℕ → S) (u uW : L²) (U UW : Hᵣ s 0),
      (∀ n v, FW n v = spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * F n v) ∧
      (u : V → ℝ) =ᵐ[volume] f₀ ∧ (uW : V → ℝ) =ᵐ[volume] fW ∧
      U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      UW.1.toDistribution = ((LpComplexification.ofRealLp uW : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      Tendsto (fun n => jH s 0 (F n)) atTop (𝓝 U) ∧
      Tendsto (fun n => jH s 0 (FW n)) atTop (𝓝 UW) ∧
      nonIsotropicEnergy K f₀ ≠ ⊤ ∧
      Tendsto (fun n => nonIsotropicEnergy K ((F n : V → ℝ) - f₀)) atTop (𝓝 0) ∧
      weightedVelocityEnergy (γ + 2 * s) f₀ ≠ ⊤ ∧
      Tendsto (fun n => weightedVelocityEnergy (γ + 2 * s) (F n)) atTop
        (𝓝 (weightedVelocityEnergy (γ + 2 * s) f₀)) := by
  intro f₀ fW
  have hfm : Measurable f₀ := by unfold f₀ gaussianWeightedSlice bracket; fun_prop
  obtain ⟨F, FW, hFW, hF, hF'⟩ := exists_gaussianSlice_schwartz_approximation hρ hfs α ℓ
  obtain ⟨u, U, hu, hU, hFu⟩ := hF s le_rfl 0
  obtain ⟨uW, UW, huW, hUW, hFuW⟩ := hF' s le_rfl 0
  obtain ⟨u₂, U₂, hu₂, hU₂, hFu₂⟩ := hF s le_rfl (s + γ / 2)
  obtain ⟨_, Y, hY, hY', hl⟩ := hF s le_rfl ((γ + 2 * s) / 2)
  obtain ⟨P, hP, hPb⟩ := hK.exists_nonIsotropicEnergy_le_weightedSobolev
  have hE := ne_top_of_le_ne_top (by finiteness : P * ‖U₂‖ₑ ^ 2 ≠ ⊤)
    (hPb hfm U₂ ((weightedSobolevToL2_ae_of_real_repr hK.s_pos.le hU₂).trans
      (hu₂.mono fun v hv => by simp only [hv, f₀])))
  exact ⟨F, FW, u, uW, U, UW, hFW, hu, huW, hU, hUW, hFu, hFuW, hE,
    tendsto_nonIsotropicEnergy_schwartz_sub hK hfm hu₂ hU₂ hFu₂,
    energy_tendsto_and_ne_top hK.s_pos.le hY hY' hl⟩

private theorem exists_commutator_weighted_approximation
    {s γ ρ ρ₀ s' w : ℝ} (hs : 0 ≤ s) (hρ : ρ < ρ₀) (α ℓ : ℝ)
    {f : PhaseSpace 3 3 → ℝ} {x : V} {A : ℝ}
    (hf : VelocitySobolevBound s (gaussianWeightedSlice ρ₀ f x) A) :
    let f₀ := gaussianWeightedSlice ρ f x
    let fW (v : V) := spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * f₀ v
    ∃ (F FW : ℕ → S) (u uW : L²) (U UW : Hᵣ s w),
      (∀ n v, FW n v = spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * F n v) ∧
      (u : V → ℝ) =ᵐ[volume] f₀ ∧ (uW : V → ℝ) =ᵐ[volume] fW ∧
      U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      UW.1.toDistribution = ((LpComplexification.ofRealLp uW : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      Tendsto (fun n => jH s w (F n)) atTop (𝓝 U) ∧
      Tendsto (fun n => jH s w (FW n)) atTop (𝓝 UW) ∧
      weightedVelocityEnergy γ fW ≠ ⊤ ∧
      Tendsto (fun n => weightedVelocityEnergy γ (FW n)) atTop (𝓝 (weightedVelocityEnergy γ fW)) ∧
      weightedVelocityEnergy (γ + 2 * s') fW ≠ ⊤ ∧
      Tendsto (fun n => weightedVelocityEnergy (γ + 2 * s') (FW n)) atTop
        (𝓝 (weightedVelocityEnergy (γ + 2 * s') fW)) := by
  intro f₀ fW
  obtain ⟨F, FW, hFW, hF, hF'⟩ := exists_gaussianSlice_schwartz_approximation hρ hf α ℓ
  obtain ⟨u, U, hu, hU, hFu⟩ := hF s le_rfl w
  obtain ⟨uW, UW, huW, hUW, hFuW⟩ := hF' s le_rfl w
  obtain ⟨_, Y, hY, hY', hl⟩ := hF' s le_rfl (γ / 2)
  obtain ⟨_, Y', hY₁, hY₁', hl'⟩ := hF' s le_rfl ((γ + 2 * s') / 2)
  obtain ⟨h₀, h₀'⟩ := energy_tendsto_and_ne_top hs hY hY' hl
  exact ⟨F, FW, u, uW, U, UW, hFW, hu, huW, hU, hUW, hFu, hFuW, h₀, h₀',
    energy_tendsto_and_ne_top hs hY₁ hY₁' hl'⟩

/-- The mixed velocity representatives and the evaluated weight commutator. -/
def SliceCommutatorEstimate (K : CollisionKernel 3) (s γ ρ κ t s' : ℝ) (C : ℝ≥0∞)
    (f₀ g₀ h₀ gW hW : V → ℝ) : Prop :=
  let w := max (γ + 2 * s) 0
  let a := max (2 * s' - 1) 0
  let R := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f₀ v|) h₀
  ∃ (u v y : L²) (U : Hᵣ a 0) (G GW : Hᵣ s w) (H HW : Hᵣ s 0)
    (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s 0 →L[ℝ] ℝ),
    (u : V → ℝ) =ᵐ[volume] f₀ ∧ (v : V → ℝ) =ᵐ[volume] g₀ ∧
    (y : V → ℝ) =ᵐ[volume] h₀ ∧
    U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
    G.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
    H.1.toDistribution = ((LpComplexification.ofRealLp y : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
    (∃ vw yw : L², (vw : V → ℝ) =ᵐ[volume] gW ∧ (yw : V → ℝ) =ᵐ[volume] hW ∧
      GW.1.toDistribution = ((LpComplexification.ofRealLp vw : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      HW.1.toDistribution = ((LpComplexification.ofRealLp yw : Lp ℂ 2 volume) : 𝓢'(V, ℂ))) ∧
    (∀ i j k : S, Γ (i.toLp 2) (jH s w j) (jH s 0 k) = modifiedWeakCollision K ρ κ t i j k) ∧
    ‖Γ u G HW - Γ u GW H‖ₑ ≤
      C * R ^ (1 / 2 : ℝ) * eLpNorm f₀ 2 volume ^ (1 / 2 : ℝ) *
        weightedVelocityEnergy γ gW ^ (1 / 2 : ℝ) +
      C * ‖U‖ₑ * weightedVelocityEnergy (γ + 2 * s') gW ^ (1 / 2 : ℝ) *
        weightedVelocityEnergy (γ + 2 * s) h₀ ^ (1 / 2 : ℝ)

/-- Lemma 4.9 for the weighted and unweighted pairings of Gaussian velocity slices. -/
theorem exists_modified_commutator_le_gaussianSlices
    {K : CollisionKernel 3} {s γ ρ κ T s' ρ₀ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hr : ρ < ρ₀) (hs' : max (2 * s - 1) 0 < s') (hss' : s' < s)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') (α ℓ : ℝ) (hα : 3 / 2 < α) (hℓ : 0 ≤ ℓ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ x : V, ∀ {f g h : PhaseSpace 3 3 → ℝ}
      {A B D : ℝ}, Measurable f → Measurable h →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ f x) A →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ g x) B →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ h x) D →
      let f₀ := gaussianWeightedSlice (ρ - κ * t) f x
      let g₀ := gaussianWeightedSlice (ρ - κ * t) g x
      let h₀ := gaussianWeightedSlice (ρ - κ * t) h x
      let W (v : V) := spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))
      let gW (v : V) := W v * g₀ v
      let hW (v : V) := W v * h₀ v
      SliceCommutatorEstimate K s γ ρ κ t s' C f₀ g₀ h₀ gW hW := by
  have hb := @exists_modified_commutator_le_of_strong_approximation K s γ ρ κ T s'
    hK hκ hT₀ hT hs' hss' hβ' α ℓ hα hℓ
  rcases hb with ⟨C, hC, hc⟩
  refine Exists.intro C ?_
  constructor
  · exact hC
  intro t ht x f g h A B D hf hh hfS hgS hhS f₀ g₀ h₀ W gW hW
  unfold SliceCommutatorEstimate
  intro w a R
  have hr' := (sub_le_self ρ (mul_nonneg hκ ht.1)).trans_lt hr
  have hfm : Measurable f₀ := by unfold f₀ gaussianWeightedSlice bracket; fun_prop
  have hhm : Measurable h₀ := by unfold h₀ gaussianWeightedSlice bracket; fun_prop
  obtain ⟨G, GW, v, vW, G₀, G₁, hGW, hv, hvW, hG₀, hG₁, hGlim, hGWlim,
    hw₀, hW₀, hw₁, hW₁⟩ :=
    exists_commutator_weighted_approximation (γ := γ) (s' := s') (w := w) hK.s_pos.le hr' α ℓ hgS
  obtain ⟨H, HW, y, yW, H₀, H₁, hHW, hy, hyW, hH₀, hH₁, hHlim, hHWlim, hE,
    hHdiff, hw₂, hW₂⟩ := exists_commutator_test_approximation hK hr' α ℓ hh hhS
  have ha : a ≤ s := max_le (by linarith [hK.s_lt_one]) hK.s_pos.le
  obtain ⟨F, u, U', hu, hU', hFlp, hFerr, hB⟩ :=
    exists_commutator_background_approximation ha hK.s_pos.le hr' hfS
  rcases exists_diagonal_extension hK hγ hκ hT₀ hT ht
    (add_zero s) (sub_zero s) (zero_add w) neg_zero with ⟨Γ, hΓ⟩
  have hq₁ := (tendsto_uncurried_collision Γ hFlp hGlim hHWlim).congr
    (fun n => hΓ (F n) (G n) (HW n))
  have hq₂ := (tendsto_uncurried_collision Γ hFlp hGWlim hHlim).congr
    (fun n => hΓ (F n) (GW n) (H n))
  refine ⟨u, v, y, U', G₀, G₁, H₀, H₁, Γ, hu, hv, hy, hU', hG₀, hH₀,
    ⟨vW, yW, hvW, hyW, hG₁, hH₁⟩, hΓ, ?_⟩
  exact hc t ht x hfm hhm ((Lp.memLp u).ae_eq hu) hE F G H GW HW _ _ _ _ _ _
    (by finiteness) hw₀ hw₁ hw₂ hGW hHW hFerr
    hHdiff hq₁ hq₂ hB hW₀ hW₁ hW₂

end KineticTheory.Boltzmann.AMUXY.ARMA
