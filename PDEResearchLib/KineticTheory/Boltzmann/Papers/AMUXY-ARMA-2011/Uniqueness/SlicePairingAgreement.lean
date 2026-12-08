import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.SourceSlices

/-! # Agreement of collision extensions at different velocity orders and weights -/

open Filter MeasureTheory PDEResLib
open scoped SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

private theorem tendsto_realSchwartz_of_weightedRepresentation {a w : ℝ} (ha : 0 ≤ a)
    {G : ℕ → S} {g : V → ℝ} {U : Hᵣ a w}
    (hU : (weightedSobolevToL2 ha U.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ w * g v : ℝ) : ℂ)))
    (hG : ∃ (u : L²) (Y : Hᵣ a w), (u : V → ℝ) =ᵐ[volume] g ∧
      Y.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) :
        TemperedDistribution V ℂ) ∧ Tendsto (fun n => jH a w (G n)) atTop (𝓝 Y)) :
    Tendsto (fun n => jH a w (G n)) atTop (𝓝 U) := by
  obtain ⟨u, Y, hu, hY, hlim⟩ := hG
  have hy : (weightedSobolevToL2 ha Y.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ w * g v : ℝ) : ℂ)) :=
    (weightedSobolevToL2_ae_of_real_repr ha hY).trans (hu.mono fun v hv => by simp [hv])
  have he : Y = U := by
    apply Subtype.ext
    apply (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ a w 2).injective
    apply BesselPotentialSpace.toL2_injective ha
    exact Lp.ext (hy.trans hU.symm)
  rwa [he] at hlim

private theorem tendsto_collision_eval {a b w z : ℝ}
    (Γ : L² →L[ℝ] Hᵣ a w →L[ℝ] Hᵣ b z →L[ℝ] ℝ)
    {u : L²} {g : Hᵣ a w} {h : Hᵣ b z} {F : ℕ → L²} {G : ℕ → Hᵣ a w} {H : ℕ → Hᵣ b z}
    (hF : Tendsto F atTop (𝓝 u)) (hG : Tendsto G atTop (𝓝 g)) (hH : Tendsto H atTop (𝓝 h)) :
    Tendsto (fun n => Γ (F n) (G n) (H n)) atTop (𝓝 (Γ u g h)) := by
  have hc : Continuous (fun q : L² × Hᵣ a w × Hᵣ b z => Γ q.1 q.2.1 q.2.2) :=
    ((Γ.continuous.comp continuous_fst).clm_apply
      (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)
  exact hc.continuousAt.tendsto.comp (hF.prodMk_nhds (hG.prodMk_nhds hH))

private theorem exists_common_gaussian_approximation {a r ρ₀ N : ℝ}
    {f : Phase → ℝ} {x : V} (hr : r < ρ₀)
    (hf : VelocitySobolevBound a (gaussianWeightedSlice ρ₀ f x) N) :
    ∃ F : ℕ → S, ∀ b ≤ a, ∀ w : ℝ, ∃ u : L², ∃ U : Hᵣ b w,
      (u : V → ℝ) =ᵐ[volume] gaussianWeightedSlice r f x ∧
      U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) :
        TemperedDistribution V ℂ) ∧
      Tendsto (fun n => jH b w (F n)) atTop (𝓝 U) := by
  obtain ⟨F, _, _, hF, _⟩ := @exists_gaussianSlice_schwartz_approximation
    a r ρ₀ N hr f x hf 0 0
  exact ⟨F, hF⟩

private theorem exists_gaussian_realLp_approximation {r ρ₀ N : ℝ}
    {f : Phase → ℝ} {x : V} (hr : r < ρ₀)
    (hf : VelocitySobolevBound 0 (gaussianWeightedSlice ρ₀ f x) N)
    {u : L²} (hu : (u : V → ℝ) =ᵐ[volume] gaussianWeightedSlice r f x) :
    ∃ F : ℕ → S, Tendsto (fun n => (F n).toLp 2 volume) atTop (𝓝 u) := by
  obtain ⟨F, hF⟩ := @exists_common_gaussian_approximation 0 r ρ₀ N f x hr hf
  obtain ⟨v, Y, hv, hY, hlim⟩ := hF 0 le_rfl 0
  have he : v = u := Lp.ext (hv.trans hu.symm)
  exact ⟨F, he ▸ tendsto_toLp_of_schwartz hv hY hlim⟩

private theorem exists_paired_gaussian_weighted_approximation {a b c w z r ρ₀ N : ℝ}
    {f : Phase → ℝ} {x : V} (hr : r < ρ₀) (hb : 0 ≤ b) (hc : 0 ≤ c) (hb' : b ≤ a) (hc' : c ≤ a)
    (hf : VelocitySobolevBound a (gaussianWeightedSlice ρ₀ f x) N)
    {U : Hᵣ b w} {V₁ : Hᵣ c z}
    (hU : (weightedSobolevToL2 hb U.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ w * gaussianWeightedSlice r f x v : ℝ) : ℂ)))
    (hV : (weightedSobolevToL2 hc V₁.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ z * gaussianWeightedSlice r f x v : ℝ) : ℂ))) :
    ∃ F : ℕ → S, Tendsto (fun n => jH b w (F n)) atTop (𝓝 U) ∧
      Tendsto (fun n => jH c z (F n)) atTop (𝓝 V₁) := by
  obtain ⟨F, hF⟩ := @exists_common_gaussian_approximation a r ρ₀ N f x hr hf
  exact ⟨F, tendsto_realSchwartz_of_weightedRepresentation hb hU (hF b hb' w),
    tendsto_realSchwartz_of_weightedRepresentation hc hV (hF c hc' z)⟩

set_option maxHeartbeats 400000 in
/-- Compatible Gaussian slices have a common Schwartz sequence. Consequently
continuous realizations of the modified pairing with different placements agree. -/
theorem eq_modifiedCollision_of_compatible_gaussianSlices
    {K : CollisionKernel 3} {ρ κ t ρ₀ a b a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂ : ℝ}
    (hρ : ρ - κ * t < ρ₀)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (h₁ : a₁ ≤ a) (h₂ : a₂ ≤ a) (h₃ : b₁ ≤ b) (h₄ : b₂ ≤ b)
    {F G H : Phase → ℝ} {x : V} {M N P : ℝ}
    (hF : VelocitySobolevBound 0 (gaussianWeightedSlice ρ₀ F x) M)
    (hG : VelocitySobolevBound a (gaussianWeightedSlice ρ₀ G x) N)
    (hH : VelocitySobolevBound b (gaussianWeightedSlice ρ₀ H x) P)
    (Γ₁ : L² →L[ℝ] Hᵣ a₁ w₁ →L[ℝ] Hᵣ b₁ z₁ →L[ℝ] ℝ)
    (Γ₂ : L² →L[ℝ] Hᵣ a₂ w₂ →L[ℝ] Hᵣ b₂ z₂ →L[ℝ] ℝ)
    (hΓ₁ : ∀ f g h : S, Γ₁ (f.toLp 2) (jH a₁ w₁ g) (jH b₁ z₁ h) =
      modifiedWeakCollision K ρ κ t f g h)
    (hΓ₂ : ∀ f g h : S, Γ₂ (f.toLp 2) (jH a₂ w₂ g) (jH b₂ z₂ h) =
      modifiedWeakCollision K ρ κ t f g h)
    {u : L²} {G₁ : Hᵣ a₁ w₁} {G₂ : Hᵣ a₂ w₂} {H₁ : Hᵣ b₁ z₁} {H₂ : Hᵣ b₂ z₂}
    (hu : (u : V → ℝ) =ᵐ[volume] gaussianWeightedSlice (ρ - κ * t) F x)
    (hG₁ : (weightedSobolevToL2 ha₁ G₁.1 : V → ℂ) =ᵐ[volume]
      fun v => ((bracket v ^ w₁ * gaussianWeightedSlice (ρ - κ * t) G x v : ℝ) : ℂ))
    (hG₂ : (weightedSobolevToL2 ha₂ G₂.1 : V → ℂ) =ᵐ[volume]
      fun v => ((bracket v ^ w₂ * gaussianWeightedSlice (ρ - κ * t) G x v : ℝ) : ℂ))
    (hH₁ : (weightedSobolevToL2 hb₁ H₁.1 : V → ℂ) =ᵐ[volume]
      fun v => ((bracket v ^ z₁ * gaussianWeightedSlice (ρ - κ * t) H x v : ℝ) : ℂ))
    (hH₂ : (weightedSobolevToL2 hb₂ H₂.1 : V → ℂ) =ᵐ[volume]
      fun v => ((bracket v ^ z₂ * gaussianWeightedSlice (ρ - κ * t) H x v : ℝ) : ℂ)) :
    Γ₁ u G₁ H₁ = Γ₂ u G₂ H₂ := by
  obtain ⟨Fₙ, hF'⟩ := @exists_gaussian_realLp_approximation (ρ - κ * t) ρ₀ M F x hρ hF u hu
  obtain ⟨Gₙ, hG₁', hG₂'⟩ :=
    exists_paired_gaussian_weighted_approximation hρ ha₁ ha₂ h₁ h₂ hG hG₁ hG₂
  obtain ⟨Hₙ, hH₁', hH₂'⟩ :=
    exists_paired_gaussian_weighted_approximation hρ hb₁ hb₂ h₃ h₄ hH hH₁ hH₂
  let J (n : ℕ) := modifiedWeakCollision K ρ κ t (Fₙ n) (Gₙ n) (Hₙ n)
  have hL : Tendsto J atTop (𝓝 (Γ₁ u G₁ H₁)) :=
    (tendsto_collision_eval Γ₁ hF' hG₁' hH₁').congr (fun n => hΓ₁ (Fₙ n) (Gₙ n) (Hₙ n))
  have hR : Tendsto J atTop (𝓝 (Γ₂ u G₂ H₂)) :=
    (tendsto_collision_eval Γ₂ hF' hG₂' hH₂').congr (fun n => hΓ₂ (Fₙ n) (Gₙ n) (Hₙ n))
  exact tendsto_nhds_unique hL hR

end KineticTheory.Boltzmann.AMUXY.ARMA
