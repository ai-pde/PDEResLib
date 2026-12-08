import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianSliceUniform
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.UniquenessWeights

/-! # The sum of the nonnegative diagonal and commutator terms -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

theorem norm_le_of_same_repr {a w : ℝ} {f : V → ℝ} {C : ℝ}
    (U : Hᵣ a w) {u : L²} (hu : (u : V → ℝ) =ᵐ[volume] f)
    (hU : U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) :
      TemperedDistribution V ℂ))
    (h : ∃ v : L², ∃ Y : Hᵣ a w, (v : V → ℝ) =ᵐ[volume] f ∧
      Y.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) :
        TemperedDistribution V ℂ) ∧ ‖Y‖ ≤ C) : ‖U‖ ≤ C := by
  obtain ⟨v, Y, hv, hY, hN⟩ := h
  have he : u = v := Lp.ext (hu.trans hv.symm)
  have hUY : U = Y := Subtype.ext
    (WeightedBesselPotentialSpace.toDistribution_injective (by rw [hU, hY, he]))
  rwa [hUY]

/-- A weighted L² representative has finite quadratic velocity moment. -/
theorem weightedVelocityEnergy_ne_top_of_repr {a w : ℝ} (ha : 0 ≤ a)
    (U : Hᵣ a w) {f : V → ℝ}
    (hU : (weightedSobolevToL2 ha U.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ w * f v : ℝ) : ℂ))) :
    weightedVelocityEnergy (2 * w) f ≠ ⊤ := by
  rw [show 2 * w = w + w by ring]
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, show (w + w) / 2 = w by ring]
  have hN : eLpNorm (weightedSobolevToL2 ha U.1 : V → ℂ) 2 volume =
      eLpNorm (fun v => bracket v ^ w * f v) 2 volume :=
    eLpNorm_congr_norm_ae (hU.mono fun v hv => by rw [hv, Complex.norm_real])
  rw [← hN]
  exact ENNReal.pow_ne_top (Lp.memLp (weightedSobolevToL2 ha U.1)).eLpNorm_ne_top

private theorem exists_slice_weighted_repr {s ρ ρ₀ M : ℝ} (hs : 0 ≤ s) (hρ : ρ < ρ₀)
    {f : Phase → ℝ} {x : V} (hf : VelocitySobolevBound s (gaussianWeightedSlice ρ₀ f x) M)
    (w : ℝ) : ∃ U : Hᵣ s w, (weightedSobolevToL2 hs U.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ w * gaussianWeightedSlice ρ f x v : ℝ) : ℂ)) := by
  obtain ⟨_, _, hl⟩ := exists_weightedVelocitySobolev_of_gaussianSlice
    (ρ := ρ) (b := s) le_rfl hρ w
  obtain ⟨u, U, hu, hU, _⟩ := hl hf
  exact ⟨U, weightedRepresentation_of_distribution hs hu hU⟩

private theorem nonIsotropicEnergy_ne_top_gaussianSlice {K : CollisionKernel 3}
    {s γ ρ ρ₀ M : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hρ : ρ < ρ₀)
    {f : Phase → ℝ} {x : V} (hf : Measurable (gaussianWeightedSlice ρ f x))
    (hS : VelocitySobolevBound s (gaussianWeightedSlice ρ₀ f x) M) :
    nonIsotropicEnergy K (gaussianWeightedSlice ρ f x) ≠ ⊤ := by
  obtain ⟨U, hU⟩ := exists_slice_weighted_repr hK.s_pos.le hρ hS (s + γ / 2)
  obtain ⟨C, hC, h⟩ := hK.exists_nonIsotropicEnergy_le_weightedSobolev
  exact ne_top_of_le_ne_top (by finiteness) (h hf U hU)

private theorem eLpNorm_le_of_zero_weighted_repr {f : V → ℝ} (U : Hᵣ 0 0)
    (hU : (weightedSobolevToL2 le_rfl U.1 : V → ℂ) =ᵐ[volume] fun v => (f v : ℂ)) :
    (eLpNorm f 2 volume).toReal ≤ ‖U‖ := by
  have hN : eLpNorm (weightedSobolevToL2 le_rfl U.1 : V → ℂ) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_congr_norm_ae (hU.mono fun v hv => by rw [hv, Complex.norm_real])
  rw [← hN, ← Lp.enorm_def, toReal_enorm]
  exact BesselPotentialSpace.norm_toL2_le _ _

set_option maxHeartbeats 1200000 in
/-- The B1 and B2 estimates in the nonnegative branch of Proposition 4.10 share
the same difference form. Their sum costs only the moment of order γ + 2s. -/
theorem exists_nonnegative_energyCollision_le_of_background_order
    {K : CollisionKernel 3} {s γ ρ κ T ρ₀ α ℓ w z d c m M : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T) (hρ : ρ < ρ₀)
    (hα : 3 / 2 < α) (hℓ : 0 ≤ ℓ) (hsm : s ≤ m) (hdm : 2 * d ≤ m)
    (hd : 0 < d) (hds : d < s) (hd₃ : d < 3 / 4) (hdβ : -(3 / 2 : ℝ) < γ + 2 * d)
    (hc : max (2 * s - 1) 0 < c) (hcs : c < s) (hcβ : -(3 / 2 : ℝ) < γ + 2 * c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 T, ∀ x : V, ∀ {f g h i : Phase → ℝ} {N P Q : ℝ},
      Measurable f → Measurable h →
      VelocitySobolevBound m (gaussianWeightedSlice ρ₀ f x) M →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ g x) N →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ h x) P →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ i x) Q →
      let f₀ := gaussianWeightedSlice (ρ - κ * t) f x
      let g₀ := gaussianWeightedSlice (ρ - κ * t) g x
      let h₀ := gaussianWeightedSlice (ρ - κ * t) h x
      let i₀ := gaussianWeightedSlice (ρ - κ * t) i x
      (0 ≤ᵐ[volume] f₀) →
      (∀ v, h₀ v = phaseVelocityWeight α ℓ (x, v) * g₀ v) →
      (∀ v, i₀ v = phaseVelocityWeight α ℓ (x, v) * h₀ v) →
      ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ),
        (∀ a b k : S, Γ (a.toLp 2) (jH s w b) (jH s z k) = modifiedWeakCollision K ρ κ t a b k) →
        ∀ {u : L²} {X : Hᵣ s w} {Y : Hᵣ s z},
          (u : V → ℝ) =ᵐ[volume] f₀ →
          (weightedSobolevToL2 hK.s_pos.le X.1 : V → ℂ) =ᵐ[volume]
            (fun v => ((bracket v ^ w * g₀ v : ℝ) : ℂ)) →
          (weightedSobolevToL2 hK.s_pos.le Y.1 : V → ℂ) =ᵐ[volume]
            (fun v => ((bracket v ^ z * i₀ v : ℝ) : ℂ)) →
          Γ u X Y ≤ A * (weightedVelocityEnergy (γ + 2 * s) h₀).toReal := by
  let β := γ + 2 * s
  let j := max (2 * c - 1) 0
  have hs := hK.s_pos.le
  have hj : j ≤ m := (max_le (by linarith [hK.s_lt_one]) hs).trans hsm
  have h₀ : (0 : ℝ) ≤ m := hs.trans hsm
  have hβ : -(3 / 2 : ℝ) < β := by dsimp [β]; linarith
  obtain ⟨L, hL, hD⟩ := exists_modified_background_differenceEnergy_le_of_memLp hK hβ hκ hT
  obtain ⟨B, hB, hdg⟩ := exists_energyDiagonal_le_of_compatible_background_order
    (w := max β 0) (z := 0) hK hγ hκ hT₀ hT hρ hd hds hd₃ hdβ
  obtain ⟨E, hE, hcom⟩ := exists_modified_commutator_le_gaussianSlices hK hγ hκ hT₀ hT hρ
    hc hcs hcβ α ℓ hα hℓ
  obtain ⟨C₀, hC₀, hF₀⟩ := exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    (ρ₁ := ρ - κ * T) h₀ hρ 0
  obtain ⟨C₁, hC₁, hF₁⟩ := exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    (ρ₁ := ρ - κ * T) hdm hρ 0
  obtain ⟨C₂, hC₂, hF₂⟩ := exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    (ρ₁ := ρ - κ * T) hj hρ 0
  let A := (B * (C₀ + C₁) + E.toReal ^ 2 * C₀ + E.toReal * C₂) * max M 0
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro t ht x f g h i N P Q hf hh hfS hgS hhS hiS f₀ g₀ h₀ i₀ hpos hh₀ hi₀ Γ hΓ u X Y hu hX hY
  have ht' : ρ - κ * t ∈ Icc (ρ - κ * T) ρ :=
    ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) _, sub_le_self _ (mul_nonneg hκ ht.1)⟩
  have hρ' := ht'.2.trans_lt hρ
  obtain ⟨U, hUr⟩ := exists_slice_weighted_repr hs hρ' hhS (max β 0)
  obtain ⟨Z, hZr⟩ := exists_slice_weighted_repr hs hρ' hhS 0
  obtain ⟨Λ, hΛ⟩ := exists_diagonal_extension hK hγ hκ hT₀ hT ht
    (add_zero s) (sub_zero s) (zero_add (max β 0)) neg_zero
  obtain ⟨_, J, _, _, _, hJ, hdg'⟩ :=
    hdg t ht x hf hh (hfS.mono_order hdm) hhS hpos Λ hΛ hu hUr hZr
  have hhE : (fun v => spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * g₀ v) = h₀ :=
    funext fun v => (hh₀ v).symm
  have hiE : (fun v => spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * h₀ v) = i₀ :=
    funext fun v => (hi₀ v).symm
  have H : SliceCommutatorEstimate K s γ ρ κ t c E f₀ g₀ h₀ h₀ i₀ := by
    have hC₀ : SliceCommutatorEstimate K s γ ρ κ t c E f₀ g₀ h₀
        (fun v => spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * g₀ v)
        (fun v => spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * h₀ v) :=
      hcom t ht x hf hh (hfS.mono_order hsm) hgS hhS
    rwa [hhE, hiE] at hC₀
  obtain ⟨I, hI, hc'⟩ := enorm_energyCommutator_le_of_compatible_pairings
    hs hρ' (hfS.mono_order hsm) hgS hhS hiS Γ Λ hΓ hΛ H hu hX hY hUr hZr
  have hf₂ : MemLp f₀ 2 volume := (Lp.memLp u).ae_eq hu
  have hm : Measurable (gaussianWeightedSlice (ρ - κ * t) h x) := by
    unfold gaussianWeightedSlice bracket
    fun_prop
  have hKfin := nonIsotropicEnergy_ne_top_gaussianSlice hK hρ' hm hhS
  have hDfin : collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f₀ v|) h₀ ≠ ⊤ := by
    have := hf₂.eLpNorm_ne_top
    exact ne_top_of_le_ne_top (by finiteness) (hD t ht.2 hf₂ hm hKfin)
  have hEfin : weightedVelocityEnergy β h₀ ≠ ⊤ := by
    obtain ⟨V₁, hV₁⟩ := exists_slice_weighted_repr hs hρ' hhS (β / 2)
    simpa only [show (2 : ℝ) * (β / 2) = β by ring] using
      weightedVelocityEnergy_ne_top_of_repr hs V₁ hV₁
  obtain ⟨a, A₀, ha, hA₀, hNa⟩ := hF₀ _ ht' hfS
  have hn : (eLpNorm f₀ 2 volume).toReal ≤ C₀ * max M 0 := by
    have hLa := weightedRepresentation_of_distribution le_rfl ha hA₀
    simp only [Real.rpow_zero, one_mul] at hLa
    exact ((eLpNorm_le_of_zero_weighted_repr A₀ hLa).trans hNa).trans
      (mul_le_mul_of_nonneg_left (le_max_left M 0) hC₀)
  have hJ' := (norm_le_of_same_repr J hu hJ (hF₁ _ ht' hfS)).trans
    (mul_le_mul_of_nonneg_left (le_max_left M 0) hC₁)
  have hI' := (norm_le_of_same_repr I hu hI (hF₂ _ ht' hfS)).trans
    (mul_le_mul_of_nonneg_left (le_max_left M 0) hC₂)
  have hBg : Λ u U Z ≤ -(1 / 4 : ℝ) *
      (collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f₀ v|) h₀).toReal +
        (B * (C₀ + C₁) * max M 0) * (weightedVelocityEnergy β h₀).toReal + 0 := by
    refine hdg'.trans ?_
    rw [add_zero, mul_assoc B, mul_assoc B]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hB
    let m := max M 0
    have h₀' : C₀ * m ≤ (C₀ + C₁) * m :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) (le_max_right M 0)
    have h₁' : C₁ * m ≤ (C₀ + C₁) * m :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) (le_max_right M 0)
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hn.trans h₀') ENNReal.toReal_nonneg
    · exact (min_le_right _ _).trans
        (mul_le_mul_of_nonneg_right (hJ'.trans h₁') ENNReal.toReal_nonneg)
  have he := le_of_diagonal_commutator_moments hE hDfin hf₂.eLpNorm_ne_top
    (by finiteness) hEfin (velocityEnergy_mono (by dsimp [β]; linarith) h₀)
    (velocityEnergy_mono (by dsimp [β]; linarith) h₀) hBg hc'
  rw [add_zero, toReal_enorm] at he
  refine he.trans ?_
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  calc
    _ ≤ B * (C₀ + C₁) * max M 0 + E.toReal ^ 2 * (C₀ * max M 0) +
        E.toReal * (C₂ * max M 0) :=
      add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hn (sq_nonneg E.toReal)) _)
        (mul_le_mul_of_nonneg_left hI' ENNReal.toReal_nonneg)
    _ = A := by dsimp only [A]; ring

/-- The diagonal and commutator estimate with an order-2s background. -/
theorem exists_nonnegative_energyCollision_le_gaussianSlices
    {K : CollisionKernel 3} {s γ ρ κ T ρ₀ α ℓ w z d c M : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T) (hρ : ρ < ρ₀)
    (hα : 3 / 2 < α) (hℓ : 0 ≤ ℓ)
    (hd : 0 < d) (hds : d < s) (hd₃ : d < 3 / 4) (hdβ : -(3 / 2 : ℝ) < γ + 2 * d)
    (hc : max (2 * s - 1) 0 < c) (hcs : c < s) (hcβ : -(3 / 2 : ℝ) < γ + 2 * c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 T, ∀ x : V, ∀ {f g h i : Phase → ℝ} {N P Q : ℝ},
      Measurable f → Measurable h →
      VelocitySobolevBound (2 * s) (gaussianWeightedSlice ρ₀ f x) M →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ g x) N →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ h x) P →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ i x) Q →
      let f₀ := gaussianWeightedSlice (ρ - κ * t) f x
      let g₀ := gaussianWeightedSlice (ρ - κ * t) g x
      let h₀ := gaussianWeightedSlice (ρ - κ * t) h x
      let i₀ := gaussianWeightedSlice (ρ - κ * t) i x
      (0 ≤ᵐ[volume] f₀) →
      (∀ v, h₀ v = phaseVelocityWeight α ℓ (x, v) * g₀ v) →
      (∀ v, i₀ v = phaseVelocityWeight α ℓ (x, v) * h₀ v) →
      ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ),
        (∀ a b k : S, Γ (a.toLp 2) (jH s w b) (jH s z k) = modifiedWeakCollision K ρ κ t a b k) →
        ∀ {u : L²} {X : Hᵣ s w} {Y : Hᵣ s z},
          (u : V → ℝ) =ᵐ[volume] f₀ →
          (weightedSobolevToL2 hK.s_pos.le X.1 : V → ℂ) =ᵐ[volume]
            (fun v => ((bracket v ^ w * g₀ v : ℝ) : ℂ)) →
          (weightedSobolevToL2 hK.s_pos.le Y.1 : V → ℂ) =ᵐ[volume]
            (fun v => ((bracket v ^ z * i₀ v : ℝ) : ℂ)) →
          Γ u X Y ≤ A * (weightedVelocityEnergy (γ + 2 * s) h₀).toReal :=
  exists_nonnegative_energyCollision_le_of_background_order (w := w) (z := z) (M := M)
    hK hγ hκ hT₀ hT hρ hα hℓ (show s ≤ 2 * s by linarith [hK.s_pos])
    (show 2 * d ≤ 2 * s by linarith) hd hds hd₃ hdβ hc hcs hcβ

end KineticTheory.Boltzmann.AMUXY.ARMA
